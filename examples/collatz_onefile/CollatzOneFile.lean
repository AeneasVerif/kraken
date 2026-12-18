module

public import LeanQbeAttest
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import QbeCompiler
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.Portable
public meta import QbeCompiler

/-!
# One-File Zero-Axiom Collatz Showcase (`CollatzOneFile`)

End-to-end single-file showcase (`<= 100` cols, zero ISA/compiler internals, `<= std3`):
1. Pure Collatz specification (`collatzStep`, `collatzReachesOne`).
2. Verified `tqbe` IR (`collatzCheckFn`), loop-invariant WP proof (`collatzMod_ok`), `collatzProc`,
   plus `collatzUnit_opsDet` (`Module.opsDet = true`) and `collatzUnit_noStackAlloc`.
3. `qbe_realize collatzUnit exports ["collatz_check"]` lowers, checks image, & registers.
4. `qbe_exec` tactic delegates directly to `LeanQbe.Attest.runExec` (`0` minted axioms, `<= std3`)
   and closes the goal inside the Lean kernel.
-/

set_option autoImplicit false

namespace LeanQbe.Examples.CollatzOneFile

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

/-! ## 2. Verified QBE IR and Procedure Contract -/

/-- QBE-IR Collatz checker with explicit `u64` `3*n+1` overflow guard. -/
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
    dsimp only [wp, vals, Arg.val]; exact hJ fuel.toNat (n, fuel, ()) m ⟨rfl, rfl, hQ⟩)
  intro J k ⟨x, f, ⟨⟩⟩ m' hlt ⟨hm, hfk, hxQ⟩
  subst hm; dsimp only [Blocks.get_here] at *
  simp only [wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_lshr_eq,
    wp_let_cmp_eq, wp_jnz, wp_jump, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
    evalBits_eq_beq, evalBits_ne_bne, evalBits_ugt_eq, lift2, liftCmp, cast_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, beq_eq_false_iff_ne, bne_eq_false_iff_eq, BitVec.reduceToNat, Nat.reduceMod]
  refine ⟨fun hx1 => hxQ 1#64 (fun _ => by simp [hx1, collatzReachesOne]), fun hx1 => ?_⟩
  refine ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hx0 => ?_⟩
  refine ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hf0 => ?_⟩
  have hfpos : 0 < f.toNat := by bv_omega
  have hf1 : (f - 1).toNat = f.toNat - 1 := by bv_omega
  have hx0' : x.toNat ≠ 0 := by bv_omega
  have hx1' : x.toNat ≠ 1 := by bv_omega
  obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfpos)
  refine ⟨fun hodd => ⟨fun _ => hxQ 0#64 (fun h => by cases h), fun hov => ?_⟩,
    fun heven => ?_⟩
  · have hle : x.toNat ≤ 6148914691236517204 := by simp [BitVec.ult] at hov; omega
    have hmul : (x * 3 + 1 : BitVec 64).toNat = 3 * x.toNat + 1 := by bv_omega
    refine hlt (f - 1).toNat _ _ (by omega) ⟨rfl, rfl, fun rc hrc => hxQ rc (fun h => ?_)⟩
    have hmod : x.toNat % 2 ≠ 0 := fun hz => hodd <| BitVec.eq_of_toNat_eq <| by
      simp [BitVec.toNat_and, Nat.and_one_is_mod, hz]
    dsimp only at hrc; rw [hf1, hf', hmul] at hrc; rw [hf', collatzReachesOne_succ hx1']
    exact ⟨hx0', by simpa [collatzStep, hmod] using hrc h⟩
  · have hdiv : (x >>> 1).toNat = x.toNat / 2 := by bv_omega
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

@[expose] public def collatzUnit : QbeUnit := ⟨collatzMod, collatzEnv, collatzMod_ok⟩

public theorem collatzUnit_opsDet : collatzUnit.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun _ h => collatzUnit.modOk.wf_mem h) (by t_kernel_rfl)

public instance collatzUnit_noStackAlloc : ModuleNoStackAlloc collatzUnit.mod :=
  ModuleNoStackAlloc.of_opsDet collatzUnit_opsDet

@[expose] public def collatzAbi (n fuel : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm fuel]
@[expose] public def collatzDom (n fuel : UInt64) : NativeDom := nativeArenaDom (collatzAbi n fuel)
@[expose] public def collatzPost (n fuel : UInt64) : NativePost :=
  fun _ obs => obs.rc = 1#64 → collatzReachesOne fuel.toNat n.toNat

public theorem collatz_callSpec (n fuel : UInt64) :
    QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
      (collatzPost n fuel) := by
  refine ⟨collatzCheckFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact collatzCheck_wp collatzEnv n.toBitVec fuel.toBitVec m _ _
    fun _ h => ⟨#[], ArenaReadsOuts.empty, fun h1 => h h1⟩

@[expose] public def collatzProc (n fuel : UInt64) : NativeProc :=
  ⟨collatzUnit, "collatz_check", collatzAbi n fuel, collatzDom n fuel, collatzPost n fuel,
    collatz_callSpec n fuel⟩

/-! ## 3. Realize Native Machine Code (No-Op on Non-Native Hosts) -/

qbe_realize collatzUnit exports ["collatz_check"]

/-! ## 4. Zero-Axiom Execution Tactic (`qbe_exec`) -/

end LeanQbe.Examples.CollatzOneFile

public section
/-- Execute a verified `NativeProc` via `LeanQbe.Attest.runExec` (`0` minted axioms, `<= std3`). -/
syntax (name := qbeExecTactic) "qbe_exec " term:arg : tactic
end

public meta section

namespace LeanQbe.Examples.CollatzOneFile

open Lean Elab Meta Tactic LeanQbe.T.Native

private def closePostGoal (prf tgt : Lean.Expr) (rc : UInt64) : MetaM Lean.Expr := do
  let prfTy ← whnf (← inferType prf)
  if let .forallE _ lhsEq rhs _ := prfTy then
    if !tgt.isForall then
      let (``Eq, #[_, l, r]) := (← whnf lhsEq).getAppFnArgs
        | throwError "qbe_exec: guard mismatch"
      unless (← isDefEq l r) && (← isDefEq (rhs.instantiate1 (← mkEqRefl r)) tgt) do
        throwError "qbe_exec: guard failed (rc={rc})"
      return mkApp prf (← mkEqRefl r)
  unless ← isDefEq prfTy tgt do
    throwError "qbe_exec: goal mismatch (rc={rc})"
  return prf

def qbeExecProof (proc tgt : Lean.Expr) : MetaM (ExecResult × Lean.Expr) := do
  let (res, hPost) ← LeanQbe.Attest.runExec proc #[]
  return (res, ← closePostGoal hPost tgt res.rc)

@[tactic qbeExecTactic]
def elabQbeExec : Tactic := fun stx => withMainContext do
  let procE ← Term.withoutErrToSorry <| Term.elabTerm stx[1] (some (mkConst ``NativeProc))
  Term.synthesizeSyntheticMVarsNoPostponing
  let (_, prf) ← qbeExecProof procE (← getMainTarget)
  closeMainGoal `qbe_exec prf

end LeanQbe.Examples.CollatzOneFile

end

namespace LeanQbe.Examples.CollatzOneFile

/-! ## 5. Live Collatz Proofs via `qbe_exec` -/

/-- `n = 27` (111 steps) reaches `1` within `200` steps. -/
public theorem collatz_27 : collatzReachesOne 200 27 := by
  qbe_exec (collatzProc 27 200)

/-- `n = 837799` (524 steps) reaches `1` within `600` steps. -/
public theorem collatz_837799 : collatzReachesOne 600 837799 := by
  qbe_exec (collatzProc 837799 600)

/-- Pure specification witness (zero axioms beyond `std3`). -/
public theorem collatz_6_8_reachesOne : collatzReachesOne 8 6 := by
  simp [collatzReachesOne, collatzStep]

/-- Non-vacuity: `fuel = 50` is rejected cleanly (`rc = 0`). -/
example : True := by
  fail_if_success have _h : collatzReachesOne 50 27 := by qbe_exec (collatzProc 27 50)
  trivial

#print axioms collatz_27
#print axioms collatz_837799

end LeanQbe.Examples.CollatzOneFile
