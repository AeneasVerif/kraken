module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Notation
public import LeanQbe.T.Module
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.HeadOpRules
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-! # Arch-Free Verified Collatz Native Procedure (`LeanQbe.T.Examples.Native.Collatz`) -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true
namespace LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC

/-- Single Collatz step on natural numbers. -/
@[expose] public def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Bounded-fuel Collatz reachability to `1` (false on `0`). -/
@[expose] public def collatzReachesOne : Nat → Nat → Prop
  | _, 1 => True
  | 0, _ => False
  | fuel + 1, n => n ≠ 0 ∧ collatzReachesOne fuel (collatzStep n)

/-- Pure-register QBE-IR Collatz checker with explicit `u64` `3*n+1` overflow guard. -/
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
    (hQ : ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) → Q (rc, ()) m) :
    Func.wp Γ collatzCheckFn.body (n, fuel, ()) m Q X := by
  dsimp only [Func.wp, collatzCheckFn]
  refine wp_loop_group (fun k xs m' => m' = m ∧ xs.2.1.toNat = k ∧
    ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne xs.2.1.toNat xs.1.toNat) → Q (rc, ()) m) ?_
    fun J hJ => by
      dsimp only [wp, vals, Arg.val]; exact hJ fuel.toNat (n, fuel, ()) m ⟨rfl, rfl, hQ⟩
  intro J k ⟨x, f, ⟨⟩⟩ m' hlt ⟨hm, hfk, hxQ⟩; subst m'; dsimp only [Blocks.get_here] at *
  have stepNext (hx1 : x ≠ 1) (hx0 : x ≠ 0) (hf0 : f ≠ 0) (nx : BitVec 64)
      (hnx : nx.toNat = collatzStep x.toNat) : J (nx, f - 1, ()) m := by
    have hfpos : 0 < f.toNat := Nat.pos_of_ne_zero fun h => hf0 (BitVec.eq_of_toNat_eq h)
    obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfpos)
    have hf1 : (f - 1).toNat = f' := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1 : BitVec 64).toNat ≤ f.toNat from
        hfpos)), hf']; exact Nat.succ_sub_one f'
    refine hlt (f - 1).toNat _ _ (by omega) ⟨rfl, rfl, fun rc hrc => hxQ rc fun h => ?_⟩
    dsimp only at hrc; rw [hf1, hnx] at hrc
    rw [hf', collatzReachesOne_succ fun h1 => hx1 (BitVec.eq_of_toNat_eq h1)]
    exact ⟨fun h0 => hx0 (BitVec.eq_of_toNat_eq h0), hrc h⟩
  sym =>
    fsteps
    · tactic =>
        exact hxQ 1#64 fun _ => by
          rw [hc, show (1 : BitVec 64).toNat = 1 from rfl]; cases f.toNat <;> trivial
    · tactic => exact hxQ 0#64 fun h => nomatch h
    · tactic => exact hxQ 0#64 fun h => nomatch h
    · tactic => exact hxQ 0#64 fun h => nomatch h
    · tactic =>
        rename_i hx1 hx0 hf0 hodd
        rw [show (6148914691236517204 : BitVec 64).toNat = 6148914691236517204 from rfl] at hc
        have hmod : x.toNat % 2 ≠ 0 := fun hz => hodd <| BitVec.eq_of_toNat_eq <| by
          rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, hz]
          rfl
        have h1 : (x * 3 : BitVec 64).toNat = x.toNat * 3 := by
          rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        refine stepNext hx1 hx0 hf0 _ ?_; dsimp only [collatzStep]; rw [ite_eq_right hmod]
        rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    · tactic =>
        rename_i hx1 hx0 hf0
        have hmod : x.toNat % 2 = 0 := by
          have h2 := congrArg BitVec.toNat hc
          rwa [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h2
        refine stepNext hx1 hx0 hf0 _ ?_; dsimp only [collatzStep]; rw [ite_eq_left hmod]
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem collatzMod_ok : ModuleOk collatzEnv collatzMod :=
  Module.moduleOk_of_checkAcyclic collatzMod_acyclic
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact collatzCheck_wf)
    (fun _ h xs m Q X hc => by
      rcases List.mem_singleton.mp h with rfl; rcases xs with ⟨a, b, ⟨⟩⟩
      exact collatzCheck_wp _ a b m Q X hc)

@[expose] public def collatzUnit : QbeUnit := ⟨collatzMod, collatzEnv, collatzMod_ok⟩
@[expose] public def collatzAbi (n fuel : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm fuel]
@[expose] public def collatzDom (n fuel : UInt64) : NativeDom :=
  nativeArenaDom (collatzAbi n fuel)
@[expose] public def collatzPost (n fuel : UInt64) : NativePost :=
  fun _ obs => obs.rc = 1#64 → collatzReachesOne fuel.toNat n.toNat

public theorem collatz_callSpec (n fuel : UInt64) :
    QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
      (collatzPost n fuel) := by
  refine ⟨collatzCheckFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact collatzCheck_wp collatzEnv n.toBitVec fuel.toBitVec m _ _
    fun _ h => ⟨#[], ArenaReadsOuts.empty, fun h1 => h h1⟩

@[expose] public def collatzProc (n fuel : UInt64) : NativeProc where
  unit := collatzUnit
  fn := "collatz_check"
  abi := collatzAbi n fuel
  dom := collatzDom n fuel
  post := collatzPost n fuel
  spec := collatz_callSpec n fuel

public theorem collatzDom_empty (n fuel : UInt64) : collatzDom n fuel #[] = true := rfl
private theorem collatz_step_ok {f n m : Nat} (hr : collatzReachesOne f m)
    (h0 : n ≠ 0 := by decide) (hs : collatzStep n = m := by decide) :
    collatzReachesOne (f + 1) n :=
  match n with | 0 => absurd rfl h0 | 1 => trivial | _ + 2 => ⟨h0, hs.symm ▸ hr⟩

public theorem collatz_6_8_reachesOne : collatzReachesOne 8 6 :=
  collatz_step_ok (m := 3) <| collatz_step_ok (m := 10) <| collatz_step_ok (m := 5) <|
    collatz_step_ok (m := 16) <| collatz_step_ok (m := 8) <| collatz_step_ok (m := 4) <|
    collatz_step_ok (m := 2) <| collatz_step_ok (m := 1) trivial

end LeanQbe.T.Examples.Native.Collatz
