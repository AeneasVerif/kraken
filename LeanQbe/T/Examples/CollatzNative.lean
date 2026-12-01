module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.ProofKit

/-!
# Fuel-Based Single-Input Collatz Checker (`LeanQbe.T.Examples.CollatzNative`)

Minimal, architecture-free showcase of a verified `LeanQbe.T` IR checker:
- Pure Lean Collatz specification: `collatzStep`, `collatzIter`, `collatzReachesOne`.
- Single-function, zero-memory `tqbe` IR `collatzFn` (`collatz_check(n, fuel) -> i64`).
- Direct total-correctness WP proof `collatzFn_wp` (`<= std3`, zero `FrameCalc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.CollatzNative

open LeanQbe.T LeanQbe.T.Notation

/-! ## 1. Pure Collatz Specification -/

/-- One step of the Collatz map on `Nat`. -/
@[expose] public def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate `collatzStep` up to `fuel` times, stopping once `n = 1`. -/
@[expose] public def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n = 1 then 1 else collatzIter fuel (collatzStep n)

/-- `n` reaches `1` within at most `fuel` Collatz steps. -/
@[expose] public def collatzReachesOne (fuel n : Nat) : Prop :=
  collatzIter fuel n = 1

/-! ## 2. Pure-Register `LeanQbe.T` IR Checker (`0` Memory Accesses) -/

/-- `collatz_check(n, fuel) -> i64`: returns `1` iff `n` reaches `1` within `fuel` steps
without hitting `0` or overflowing `3 * cur + 1` in `u64` (`cur > (2^64 - 2) / 3`). -/
@[expose] public def collatzFn : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
  loop @loop(%cur:l = %n, %rem:l = %fuel) {
    %is1 =b ceql %cur, 1
    jnz %is1, { ret 1 }, {
      %has_fuel =b cnel %rem, 0
      jnz %has_fuel, {
        %is0 =b ceql %cur, 0
        jnz %is0, { ret 0 }, {
          %rem' =l sub %rem, 1
          %bit =l and %cur, 1
          %odd =b cnel %bit, 0
          jnz %odd, {
            %ovf =b cugtl %cur, 6148914691236517204
            jnz %ovf, { ret 0 }, {
              %t =l mul %cur, 3
              %nxt =l add %t, 1
              continue @loop(%nxt, %rem')
            }
          }, {
            %nxt =l lshr %cur, 1
            continue @loop(%nxt, %rem')
          }
        }
      }, { ret 0 }
    }
  }
}

@[expose] public def collatzMod : Module := ⟨[collatzFn], [], []⟩

/-- Soundness contract for `collatz_check`: pure, terminating, non-exiting, returns `0` or `1`,
and `ret = 1` implies `collatzReachesOne fuel.toNat n.toNat`. -/
@[expose] public def collatzContract : Spec [i64, i64] [i64] :=
  fun (n, fuel, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) → (r = 1#64 → collatzReachesOne fuel.toNat n.toNat) → Q (r, ()) m

@[expose] public def collatzEnv : Env
  | "collatz_check", [.bits 64, .bits 64], [.bits 64] => collatzContract
  | _, _, _ => fun _ _ _ _ => False

/-! ## 3. Well-Formedness & Direct WP Soundness Proof -/

public section

theorem collatzFn_wf : collatzFn.Wf := by t_wf_reify
theorem collatzMod_acyclic : collatzMod.checkAcyclic = true := by t_kernel_rfl

private theorem bv_and_one_toNat (x : BitVec 64) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]; exact Nat.and_one_is_mod x.toNat

private theorem collatz_odd_step (cur : BitVec 64)
    (hodd : (cur &&& 1) ≠ 0) (hovf : BitVec.ult 6148914691236517204 cur = false) :
    (cur * 3 + 1).toNat = collatzStep cur.toNat := by
  have hmod : cur.toNat % 2 = 1 := by
    have : (cur &&& 1).toNat ≠ 0 := fun h => hodd (BitVec.eq_of_toNat_eq h)
    have := bv_and_one_toNat cur; omega
  have hle : cur.toNat ≤ 6148914691236517204 := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hovf
    change ¬ (6148914691236517204 < cur.toNat) at hovf; omega
  have hadd : (cur * 3 + 1).toNat = cur.toNat * 3 + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    change ((cur.toNat * 3) % 2 ^ 64 + 1) % 2 ^ 64 = cur.toNat * 3 + 1; omega
  rw [hadd, collatzStep, ite_eq_right (fun h => by omega), Nat.mul_comm]

private theorem collatz_even_step (cur : BitVec 64) (heven : (cur &&& 1) = 0) :
    (cur >>> (1 : BitVec 64)).toNat = collatzStep cur.toNat := by
  have hmod : cur.toNat % 2 = 0 := by
    have h0 : (cur &&& 1).toNat = 0 := congrArg BitVec.toNat heven
    rw [bv_and_one_toNat] at h0; exact h0
  have hshr : (cur >>> (1 : BitVec 64)).toNat = cur.toNat / 2 := by
    change (cur >>> (1 : Nat)).toNat = cur.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hshr]; simp [collatzStep, hmod]

/-- Direct total-correctness WP proof for `collatz_check` (`<= std3`, zero `FrameCalc`). -/
theorem collatzFn_wp (Γ : Env) :
    ∀ args m Q X, collatzContract args m Q X → Func.wp Γ collatzFn.body args m Q X := by
  rintro ⟨n, fuel, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, collatzFn, wp]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, -⟩
  suffices h : ∀ (k : Nat) (cur : BitVec 64),
      (∀ r, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → collatzReachesOne k cur.toNat) → Q (r, ()) m) →
      J (cur, BitVec.ofNat 64 k, ()) m by simpa using h fuel.toNat n hQ
  intro k; induction k with
  | zero =>
    intro cur hcur; apply hJ; wp_unfold
    refine ⟨fun h1 => hcur 1#64 (.inr rfl) (fun _ => by
      simp [collatzReachesOne, congrArg BitVec.toNat h1, collatzIter]),
      fun _ => ⟨fun hne => absurd rfl hne, fun _ => hcur 0#64 (.inl rfl) (by simp)⟩⟩
  | succ k ih =>
    intro cur hcur; apply hJ; wp_unfold
    refine ⟨fun h1 => hcur 1#64 (.inr rfl) (fun _ => by
      simp [collatzReachesOne, congrArg BitVec.toNat h1, collatzIter]), fun hne1 => ?_⟩
    refine ⟨fun _ => ⟨fun _ => hcur 0#64 (.inl rfl) (by simp), fun _ => ?_⟩,
      fun _ => hcur 0#64 (.inl rfl) (by simp)⟩
    have hsub : BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by grind
    have hcne1 : cur.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
    refine ⟨fun hodd => ⟨fun _ => hcur 0#64 (.inl rfl) (by simp), fun hovf => ?_⟩, fun heven => ?_⟩
    · rw [hsub]; exact ih _ fun r hr h1 => hcur r hr fun hr1 => by
        rw [collatzReachesOne, collatzIter, ite_eq_right (fun h => absurd h hcne1),
          ← collatz_odd_step cur hodd hovf]; exact h1 hr1
    · rw [hsub]; exact ih _ fun r hr h1 => hcur r hr fun hr1 => by
        rw [collatzReachesOne, collatzIter, ite_eq_right (fun h => absurd h hcne1),
          ← collatz_even_step cur heven]; exact h1 hr1

theorem collatzMod_wf : ∀ f ∈ collatzMod.fns, f.Wf := by
  intro f hf; cases hf with | head => exact collatzFn_wf | tail _ h => cases h

theorem collatzMod_wp :
    ∀ f ∈ collatzMod.fns, ∀ xs m Q X,
      collatzEnv f.name f.as f.rs xs m Q X → Func.wp collatzEnv f.body xs m Q X := by
  intro f hf; cases hf with | head => exact collatzFn_wp collatzEnv | tail _ h => cases h

theorem collatzEnv_noExit :
    ∀ f ∈ collatzMod.fns, ∀ args m Q X X',
      collatzEnv f.name f.as f.rs args m Q X → collatzEnv f.name f.as f.rs args m Q X' := by
  intro f hf; cases hf with | head => exact fun _ _ _ _ _ h => h | tail _ h => cases h

end

end LeanQbe.T.Examples.CollatzNative
