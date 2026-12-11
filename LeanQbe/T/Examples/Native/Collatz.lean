module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Notation
public import LeanQbe.T.Module
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Verified Collatz Native Procedure (`LeanQbe.T.Examples.Native.Collatz`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) QBE-IR Collatz reachability
checker packaged as a `QbeUnit` and `NativeProc`:
- `collatzStep`, `collatzReachesOne`: pure Collatz specification.
- `collatzCheckFn`, `collatzMod`, `collatzUnit`: verified QBE module (`ModuleOk`).
- `collatzProc (n fuel : UInt64) : NativeProc`: arch-free procedure taking `(n, fuel)` as
  64-bit immediate arguments (`#[.imm n, .imm fuel]`), proved once against `QbeCallSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.Collatz

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Pure Collatz Specification -/

/-- Single Collatz step on natural numbers. -/
@[expose] public def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Bounded-fuel Collatz reachability to `1` (false on `0`). -/
@[expose] public def collatzReachesOne : Nat → Nat → Prop
  | _, 1 => True
  | 0, _ => False
  | fuel + 1, n => n ≠ 0 ∧ collatzReachesOne fuel (collatzStep n)

/-! ## 2. Verified QBE Module and `QbeUnit` -/

/-- Pure-register QBE-IR Collatz checker with explicit `u64` `3*n+1` overflow guard
(`(2^64 - 2) / 3 = 6148914691236517204`). -/
@[expose] public def collatzCheckFn : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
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

@[expose] public def collatzMod : Module := ⟨[collatzCheckFn], [], [], []⟩

@[expose] public def collatzEnv : Env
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

public theorem collatzMod_ok : ModuleOk collatzEnv collatzMod :=
  Module.moduleOk_of_checkAcyclic collatzMod_acyclic
    (fun _ h => by simp [collatzMod] at h; subst h; exact collatzCheck_wf)
    (fun _ h xs m Q X hc => by
      simp [collatzMod] at h; subst h; rcases xs with ⟨a, b, ⟨⟩⟩
      exact collatzCheck_wp _ a b m Q X hc)

/-- Verified QBE unit for `collatz_check`. -/
@[expose] public def collatzUnit : QbeUnit :=
  ⟨collatzMod, collatzEnv, collatzMod_ok⟩

/-! ## 3. Arch-Free `NativeProc` -/

/-- Native ABI for `collatz_check(n, fuel)`: two 64-bit immediates, zero buffers. -/
@[expose] public def collatzAbi (n fuel : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm fuel]

/-- Default length-only arena domain for `collatzAbi`. -/
@[expose] public def collatzDom (n fuel : UInt64) : NativeDom :=
  nativeArenaDom (collatzAbi n fuel)

/-- Soundness postcondition: `obs.rc = 1#64` implies `collatzReachesOne fuel.toNat n.toNat`. -/
@[expose] public def collatzPost (n fuel : UInt64) : NativePost :=
  fun _ obs => obs.rc = 1#64 → collatzReachesOne fuel.toNat n.toNat

/-- Arch-free `QbeCallSpec` proof for `collatz_check`. -/
public theorem collatz_callSpec (n fuel : UInt64) :
    QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
      (collatzPost n fuel) := by
  refine ⟨collatzCheckFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact collatzCheck_wp collatzEnv n.toBitVec fuel.toBitVec m _ _
    fun _ h => ⟨#[], ArenaReadsOuts.empty, fun h1 => h h1⟩

/-- Arch-free `NativeProc` for `collatz_check(n, fuel)`. -/
@[expose] public def collatzProc (n fuel : UInt64) : NativeProc where
  unit := collatzUnit
  fn := "collatz_check"
  abi := collatzAbi n fuel
  dom := collatzDom n fuel
  post := collatzPost n fuel
  spec := collatz_callSpec n fuel

/-- Empty input array is admitted by `collatzDom`. -/
public theorem collatzDom_empty (n fuel : UInt64) : collatzDom n fuel #[] = true := rfl

/-- Non-vacuity witness at the pure specification level. -/
public theorem collatz_6_8_reachesOne : collatzReachesOne 8 6 := by
  simp [collatzReachesOne, collatzStep]

end LeanQbe.T.Examples.Native.Collatz
