module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas

/-!
# QBE-IR-Level Trusted Interface for WP-Guarded Native Execution (`CollatzQbeDemo`)

Trio 3 (QBE-IR trust boundary): zero ISA imports, zero compiler/assembler proofs. Only the
QBE-IR `Func.wp` / `ModuleOk` soundness proof is verified in Lean; compilation, assembly, and
native execution stay outside the proof and are bridged by non-unique `QbeObservedReturn`.

## Critical Nondeterminism Principle
Observing a single execution returning `y` does **not** imply every execution returns `y`.
Under demonic `wp` (`QbeSpec`), `QbeObservedReturn M fn args y := ∀ Q, QbeSpec M fn args Q → Q y`
records only that `y` is a *possible* outcome, so `post_of_observed` learns `Q y` without claiming
uniqueness (`∀ y', ... → y' = y`).
-/

set_option autoImplicit false
@[expose] public section
namespace LeanQbe.T.Examples.CollatzQbeDemo
open LeanQbe.T

/-- Single Collatz step on natural numbers. -/
def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Bounded-fuel Collatz reachability to `1` (false on `0`). -/
def collatzReachesOne : Nat → Nat → Prop
  | _, 1 => True
  | 0, _ => False
  | fuel + 1, n => n ≠ 0 ∧ collatzReachesOne fuel (collatzStep n)

/-- Pure-register QBE-IR Collatz checker with explicit `u64` `3*n+1` overflow guard
(`(2^64 - 2) / 3 = 6148914691236517204`). -/
def collatzCheckFn : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
  loop @lp(%x:l = %n, %f:l = %fuel) {
    %is1 =b ceql %x, 1
    jnz %is1, { ret 1 }, {
      %is0 =b ceql %x, 0
      jnz %is0, { ret 0 }, {
        %nofuel =b ceql %f, 0
        jnz %nofuel, { ret 0 }, {
          %f1 =l sub %f, 1
          %lsb =l and %x, 1
          %odd =b cnel %lsb, 0
          jnz %odd, {
            %ov =b cugtl %x, 6148914691236517204
            jnz %ov, { ret 0 }, {
              %t =l mul %x, 3
              %nx =l add %t, 1
              continue @lp(%nx, %f1)
            }
          }, {
            %nx =l lshr %x, 1
            continue @lp(%nx, %f1)
          } } } } } }
def collatzMod : Module := ⟨[collatzCheckFn], [], []⟩

/-- Lift `List (BitVec 64)` arguments to typed `Tup Val ts` of `i64` parameters. -/
def argsOfList : (ts : List Ty) → List (BitVec 64) → Option (Tup Val ts)
  | [], [] => some ()
  | .bits 64 :: ts, v :: vs => (argsOfList ts vs).map (v, ·)
  | _, _ => none

/-- Single-`i64` return postcondition adapter. -/
def Post1 (rs : List Ty) (Q : BitVec 64 → Prop) : Post rs :=
  match rs with | [.bits 64] => fun (rc, ()) _ => Q rc | _ => fun _ _ => False

/-- Empty external environment for closed QBE-IR modules. -/
def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Demonic QBE-IR specification under external contract `extΓ`: `M` satisfies `ModuleOk Γ M`
with `Γ` matching `extΓ` on `M.externs`, and `fn(args)` safely returns `rc` with `Q rc`. -/
def QbeSpecIn (extΓ : Env) (M : Module) (fn : Sym) (args : List (BitVec 64))
    (Q : BitVec 64 → Prop) : Prop :=
  ∃ (Γ : Env) (f : Fn) (xs : Tup Val f.as), ModuleOk Γ M ∧
    (∀ ex ∈ M.externs, Γ ex.name ex.as ex.rs = extΓ ex.name ex.as ex.rs) ∧
    f ∈ M.fns ∧ f.name = fn ∧ argsOfList f.as args = some xs ∧ f.rs = [i64] ∧
    Func.wp Γ f.body xs (∅ : Mem 64) (Post1 f.rs Q) (fun _ _ _ _ => False)

def QbeSpec (M : Module) (fn : Sym) (args : List (BitVec 64)) (Q : BitVec 64 → Prop) : Prop :=
  QbeSpecIn emptyEnv M fn args Q
/-- Non-unique QBE-IR observation predicate: `rc` is a *possible* return value satisfying
every `QbeSpecIn`-proved `Q` (does not assert uniqueness). -/
def QbeObservedReturnIn (extΓ : Env) (M : Module) (fn : Sym) (args : List (BitVec 64))
    (rc : BitVec 64) : Prop :=
  ∀ Q, QbeSpecIn extΓ M fn args Q → Q rc
/-- Closed QBE-IR observation predicate (`extΓ = emptyEnv`). -/
def QbeObservedReturn (M : Module) (fn : Sym) (args : List (BitVec 64)) (rc : BitVec 64) : Prop :=
  QbeObservedReturnIn emptyEnv M fn args rc
/-- Soundly transfer any `QbeSpecIn`-proved postcondition `Q` to an observed outcome `rc`. -/
theorem post_of_observed {extΓ : Env} {M : Module} {fn : Sym} {args : List (BitVec 64)}
    {Q : BitVec 64 → Prop} {rc : BitVec 64}
    (hspec : QbeSpecIn extΓ M fn args Q) (hobs : QbeObservedReturnIn extΓ M fn args rc) : Q rc :=
  hobs Q hspec

private def collatzEnv : Env
  | "collatz_check", [.bits 64, .bits 64], [.bits 64] => fun (n, fuel, ()) m Q _ =>
      ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) → Q (rc, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem collatzCheck_wf : Fn.Wf collatzCheckFn := by t_wf_reify
private theorem collatzMod_acyclic : collatzMod.checkAcyclic = true := by t_kernel_rfl

private theorem collatzReachesOne_succ {f n : Nat} (h1 : n ≠ 1) :
    collatzReachesOne (f + 1) n = (n ≠ 0 ∧ collatzReachesOne f (collatzStep n)) := by
  match n with | 0 => rfl | 1 => exact absurd rfl h1 | _ + 2 => rfl

private theorem collatzCheck_wp (Γ : Env) (n fuel : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) →
      Q (rc, ()) m) :
    Func.wp Γ collatzCheckFn.body (n, fuel, ()) m Q X := by
  dsimp only [Func.wp, collatzCheckFn]
  refine wp_loop_group (fun k xs m' => m' = m ∧ xs.2.1.toNat = k ∧
    ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne xs.2.1.toNat xs.1.toNat) →
      Q (rc, ()) m) ?_ (fun J hJ => by
    t_wp_unfold; exact hJ fuel.toNat (n, fuel, ()) m ⟨rfl, rfl, hQ⟩)
  intro J k ⟨x, f, ⟨⟩⟩ m' hlt ⟨hm, hfk, hxQ⟩
  subst hm; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hx1 => hxQ 1#64 (fun _ => by simp [hx1, collatzReachesOne]), fun hx1 => ?_⟩
  refine ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hx0 => ?_⟩
  refine ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hf0 => ?_⟩
  have hfpos : 0 < f.toNat := Nat.pos_of_ne_zero (fun h => hf0 (BitVec.eq_of_toNat_eq h))
  have hf1 : (f - 1).toNat = f.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by exact hfpos)]; simp
  have hx0' : x.toNat ≠ 0 := fun h => hx0 (BitVec.eq_of_toNat_eq h)
  have hx1' : x.toNat ≠ 1 := fun h => hx1 (BitVec.eq_of_toNat_eq h)
  obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfpos)
  refine ⟨fun hodd => ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hov => ?_⟩,
    fun heven => ?_⟩
  · have hle : x.toNat ≤ 6148914691236517204 := by simp [BitVec.ult] at hov; omega
    have h1 : (x * 3 : BitVec 64).toNat = x.toNat * 3 := by
      rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hmul : (x * 3 + 1 : BitVec 64).toNat = 3 * x.toNat + 1 := by
      rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (show x.toNat * 3 + 1 < 2 ^ 64 by omega), Nat.mul_comm]
    refine hlt (f - 1).toNat _ _ (by omega) ⟨rfl, rfl, fun rc hrc => hxQ rc (fun h => ?_)⟩
    have hmod : x.toNat % 2 ≠ 0 := fun hz => hodd <| BitVec.eq_of_toNat_eq <| by
      simp [BitVec.toNat_and, Nat.and_one_is_mod, hz]
    dsimp only at hrc; rw [hf1, hf', hmul] at hrc; rw [hf', collatzReachesOne_succ hx1']
    exact ⟨hx0', by simpa [collatzStep, hmod] using hrc h⟩
  · have hdiv : (x >>> 1).toNat = x.toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine hlt (f - 1).toNat _ _ (by omega) ⟨rfl, rfl, fun rc hrc => hxQ rc (fun h => ?_)⟩
    have hmod : x.toNat % 2 = 0 := by
      simpa [BitVec.toNat_and, Nat.and_one_is_mod] using congrArg BitVec.toNat heven
    dsimp only at hrc; rw [hf1, hf', hdiv] at hrc; rw [hf', collatzReachesOne_succ hx1']
    exact ⟨hx0', by simpa [collatzStep, hmod] using hrc h⟩

/-- Kernel-checked QBE-IR-level soundness theorem for `collatz_check`. -/
theorem collatzQbe_spec (n fuel : BitVec 64) :
    QbeSpec collatzMod "collatz_check" [n, fuel]
      (fun rc => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) := by
  have hM : ModuleOk collatzEnv collatzMod :=
    Module.moduleOk_of_checkAcyclic collatzMod_acyclic
      (fun _ h => by simp [collatzMod] at h; subst h; exact collatzCheck_wf)
      (fun _ h xs m Q X hc => by
        simp [collatzMod] at h; subst h; rcases xs with ⟨a, b, ⟨⟩⟩
        exact collatzCheck_wp _ a b m Q X hc)
  exact ⟨collatzEnv, collatzCheckFn, (n, fuel, ()), hM, fun _ h => by simp [collatzMod] at h,
    by simp [collatzMod], rfl, rfl, rfl, collatzCheck_wp _ n fuel (∅ : Mem 64) _ _ (fun _ h => h)⟩

/-- Non-vacuity witness: `collatzQbe_spec` holds and `collatzReachesOne 8 6` is inhabited. -/
theorem collatzQbe_nonvacuous :
    QbeSpec collatzMod "collatz_check" [6#64, 8#64]
      (fun rc => rc = 1#64 → collatzReachesOne 8 6) ∧ collatzReachesOne 8 6 :=
  ⟨collatzQbe_spec 6#64 8#64, by simp [collatzReachesOne, collatzStep]⟩

/-! ## Nondeterminism Compatibility (`0` and `1` Both Valid `QbeObservedReturn`s) -/

def nondetFn : Fn := tqbe $pick() -> l {
  %r =l call $nondet_bit()
  ret %r
}
def nondetMod : Module := ⟨[nondetFn], [{ name := "nondet_bit", as := [], rs := [i64] }], []⟩
def nondetExtEnv : Env
  | "nondet_bit", [], [.bits 64] => fun () m Q _ => Q (0#64, ()) m ∧ Q (1#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

/-- In a 2-outcome nondeterministic QBE-IR semantics, BOTH `0#64` and `1#64` are valid
`QbeObservedReturnIn`s simultaneously, and `post_of_observed` transfers every `wp`-proved `Q`. -/
theorem nondet_observed_compat :
    (QbeObservedReturnIn nondetExtEnv nondetMod "pick" [] 0#64 ∧
     QbeObservedReturnIn nondetExtEnv nondetMod "pick" [] 1#64) ∧
    ∀ Q, QbeSpecIn nondetExtEnv nondetMod "pick" [] Q → Q 0#64 ∧ Q 1#64 := by
  have hmem : ∀ Q, QbeSpecIn nondetExtEnv nondetMod "pick" [] Q → Q 0#64 ∧ Q 1#64 := by
    rintro Q ⟨Γ, f, xs, _, hext, hf, _, hxs, _, hwp⟩
    simp [nondetMod] at hf; subst hf; cases xs; dsimp only [Func.wp, nondetFn, Post1] at hwp
    obtain ⟨P, E, hcall, hP, _⟩ := hwp
    have hex := hext ⟨"nondet_bit", [], [i64]⟩ (by simp [nondetMod])
    dsimp only at hex; rw [hex] at hcall
    exact ⟨hP _ _ hcall.1, hP _ _ hcall.2⟩
  exact ⟨⟨fun Q h => (hmem Q h).1, fun Q h => (hmem Q h).2⟩, hmem⟩

end LeanQbe.T.Examples.CollatzQbeDemo
