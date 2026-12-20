/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart4
import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Lower-Layer Top Assembly (`SingleFile/UnivTcMemSafeLowerTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) top-level assembly of
Wave-E6 `TcMemSafeLower` (`153` total fields across Parts 1–4) directly inside the closed zero-mock
`725`-fn `sfMasterTcCbMod` (`0` mocks, `0` externs, `0` exits!):

1. **Gap 1 Closed (`sfTcMemSafeCompiledEnv`, `0` mocks, `0` edits to existing files):**
   Adds 1 sound compiled spec row (`lkReduceNatBinopInvalidOpSpec`: `¬ lkNatBinOpValid op →
   Q (0#64, ()) m`) for real compiled `lk_reduce_nat_binop ∈ sfFullCompiledTcMod.fns`, closing
   `TcMsExprOps.reduceNatBinop_strict_ok` for ALL `op : BitVec 32` (`sfTcMemSafeCompiledEnv_sound`,
   `sfTcMemSafeFullEnv_sound`, `sfTcMemSafeClosedEnv_sound` over ALL `725` unique C0 fns!).
2. **`152/153` Unconditional + Strict-Part of `#153` (`sfTcMemSafeLower_compiled_of_boundary`):**
   - Part 1/4 (`TcMsInvOps`, `41/41`): 100% unconditionally discharged (`sfMsInvOps_compiled`),
   - Part 2/4 (`TcMsVecLctxOps`, `15/15`): 100% unconditionally discharged
     (`sfMsVecLctxOps_compiled`),
   - Part 3/4 (`TcMsExprOps`, `55/56` unconditional + `limbLenNat ≠ lkMaxMpzLimbs` of
     `reduceNatBinop_checked_ok`),
   - Part 4/4 (`TcMsEnvOps`, `41/41`): 100% unconditionally discharged (`sfMsEnvOps_compiled`).
   Isolates ONLY the single exact boundary predicate `SfReduceNatBinopMaxLimbOk` (`op ∈ {2, 4}`
   with `limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs`), lifting ALL `7` top-level cyclic
   `lkTcFullRecMod` entry points (`whnf`, `infer`, `isDefEq`, `check`, `ensureSortCore`,
   `ensureSort`, `isProp`) into `sfTcMemSafeClosedEnv`!
3. **Formal `0`-Hypothesis Boundary Obstruction Proof:**
   Formally proves (`lkWorklistDropOomSafe_lit_mpz_false` and
   `lkWorklistDropOomSafe_expr_lit_mpz_false`) that under `LkWorklistDropOomSafe` (`del_stack` OOM
   sticky-freeze at `del_cap = 0`), BOTH `lk_expr_mk_lit` OOM (`lk_dec(rt, lit)`) AND post-check
   `cDec rt r` (`lk_dec(rt, r)`) can freeze a `lkMaxMpzLimbs`-limb MPZ in the heap, provably
   falsifying global `LkHeapMpzBoundWf` (`limbs.length < lkMaxMpzLimbs`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop

open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit (lk_reduce_nat_binop lk_reduce_nat_binop_body)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cGet cCall1 mRd32 cDec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (lkNatBinOpEval rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat (lkNatBinOpStrictOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec (sfAlgNatRecExtraFns)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfFullCompiledTcMod sfFullCompiledTcEnv_disjoint_fullRec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterTcCbMod sfMasterTcCbClosedEnv sfMasterTcCbEnv_sound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore (TcMemSafeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart4
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivTcMemSafeLowerTop must remain arch-free; found {bad}"
end

private theorem wpRoInd_env_lift_top {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : ∀ nm a b x m0 P E, Γ1 nm a b x m0 P E → Γ2 nm a b x m0 P E)
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) : Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hle (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

public section

/-! ## 1. Sound 1-Row Compiled Extension for Invalid `lk_reduce_nat_binop` Opcodes -/

/-- Valid binary `Nat.*` opcode predicate (`op ∈ {2..15}`). -/
@[expose] def lkNatBinOpValid (op : BitVec 32) : Prop :=
  op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨ op = 8#32 ∨
  op = 9#32 ∨ op = 10#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32

/-- Exact pure specification of compiled `lk_reduce_nat_binop` for invalid opcodes `op ∉ {2..15}`:
performs zero calls and zero memory operations and returns `0#64` immediately. -/
@[expose] def lkReduceNatBinopInvalidOpSpec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun (_, _, op, _, _, ()) m Q _ => ¬ lkNatBinOpValid op ∧ Q (0#64, ()) m

/-- Direct `Func.wp` proof of `lkReduceNatBinopInvalidOpSpec` on real compiled
`lk_reduce_nat_binop.body` (`0` callee specs needed!). -/
theorem lk_reduce_nat_binop_invalidOp_wp (Γ : Env) :
    ∀ xs m Q X, lkReduceNatBinopInvalidOpSpec xs m Q X →
      Func.wp Γ lk_reduce_nat_binop.body xs m Q X := by
  dsimp [lk_reduce_nat_binop]; rintro ⟨rt, pool, op, v1, v2, ⟨⟩⟩ m Q X ⟨hInv, hQ⟩
  have h2 : op ≠ 2#32 := fun h => hInv (Or.inl h)
  have h3 : op ≠ 3#32 := fun h => hInv (Or.inr (Or.inl h))
  have h4 : op ≠ 4#32 := fun h => hInv (Or.inr (Or.inr (Or.inl h)))
  have h5 : op ≠ 5#32 := fun h => hInv (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h6 : op ≠ 6#32 := fun h => hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h7 : op ≠ 7#32 := fun h => hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have h8 : op ≠ 8#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have h9 : op ≠ 9#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  have h10 : op ≠ 10#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  have h11 : op ≠ 11#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  have h12 : op ≠ 12#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))))
  have h13 : op ≠ 13#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h))))))))))))
  have h14 : op ≠ 14#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h)))))))))))))
  have h15 : op ≠ 15#32 := fun h =>
    hInv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr h)))))))))))))
  unfold Func.wp lk_reduce_nat_binop_body
  refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun _ _ => False)
                  (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun _ _ => False)
                    (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group (fun _ _ => False)
                      (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group (fun _ _ => False)
                        (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group (fun _ _ => False)
                          (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
                        sym => fsteps

/-- Singleton compiled environment adding `lkReduceNatBinopInvalidOpSpec` for real compiled
`lk_reduce_nat_binop ∈ sfFullCompiledTcMod.fns`. -/
@[expose] def sfTcMemSafeInvalidOpEnv : Env :=
  fun nm as bs xs m Q X =>
    nm = "lk_reduce_nat_binop" ∧
    ∃ (has : as = [i64, i64, i32, i64, i64]) (hrs : bs = [i64]),
      lkReduceNatBinopInvalidOpSpec (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X

/-- **Closed Zero-Mock Compiled Lower Environment (`sfTcMemSafeCompiledEnv Ψ`)**:
extends `sfTcTotalTermCompiledEnv Ψ` with 1 sound compiled row (`lkReduceNatBinopInvalidOpSpec`)
for `lk_reduce_nat_binop ∈ sfFullCompiledTcMod.fns` (`0` mocks, `0` externs, `0` exits!). -/
abbrev sfTcMemSafeCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfTcTotalTermCompiledEnv Ψ) sfTcMemSafeInvalidOpEnv

/-- **Closed Zero-Mock `102 + 614`-Unique-Fn TypeChecker Environment (`sfTcMemSafeFullEnv Ψ`)**:
mirrors `sfTcTotalTermFullEnv`'s disjoint `Env.override` (`0` shadowing / `0` mocks, proved via
`sfFullCompiledTcEnv_disjoint_fullRec`), executing ALL `102` cyclic `lkTcFullRecMod` functions
over unshadowed `sfTcMemSafeCompiledEnv Ψ`. -/
abbrev sfTcMemSafeFullEnv (Ψ : CodeSpecEnv) : Env :=
  Env.override (lkTcFullRecMod.fns.map Fn.name)
    (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfTcMemSafeCompiledEnv Ψ))
      (sfTcMemSafeCompiledEnv Ψ))
    (sfTcMemSafeCompiledEnv Ψ)

/-- **Closed Zero-Mock Unified `725`-Fn Execution Environment (`sfTcMemSafeClosedEnv ro Ψ`)**:
joins `sfTcMemSafeFullEnv Ψ` (`102 + 614` fns) AND `sfMasterTcCbClosedEnv ro Ψ` (`9` callback
wrappers + `102 + 614` fns) strictly inside `sfMasterTcCbMod.fns` (`725` unique real C0 fns,
`0` mocks, `0` externs, `0` exits!). -/
abbrev sfTcMemSafeClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  envOr (sfTcMemSafeFullEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ)

theorem lk_reduce_nat_binop_mem_sfFullCompiledTcMod :
    lk_reduce_nat_binop ∈ sfFullCompiledTcMod.fns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (by simp [sfAlgNatRecExtraFns]))))

theorem sfTcMemSafeCompiled_of_totalTerm (Ψ : CodeSpecEnv) :
    EnvSub (sfTcTotalTermCompiledEnv Ψ) (sfTcMemSafeCompiledEnv Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem sfTcMemSafeCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcMemSafeCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcMemSafeCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hBase | ⟨rfl, rfl, rfl, hInv⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcTotalTermCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hBase
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_top (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · exact ⟨lk_reduce_nat_binop, lk_reduce_nat_binop_mem_sfFullCompiledTcMod, rfl, rfl, rfl,
      func_wp_to_wpRoInd (lk_reduce_nat_binop_invalidOp_wp _ _ _ _ _ hInv)⟩

theorem sfTcMemSafeCompiled_envSub_full (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    EnvSub (sfTcMemSafeCompiledEnv Ψ) (sfTcMemSafeFullEnv Ψ) := by
  intro f as bs xs m Q X h
  obtain ⟨fn, hfn, hfnEq, _⟩ := sfTcMemSafeCompiledEnv_sound ro Ψ hΨM f as bs xs m Q X h
  have hnot : f ∉ lkTcFullRecMod.fns.map Fn.name :=
    hfnEq ▸ sfFullCompiledTcEnv_disjoint_fullRec fn hfn
  exact (Env.override_neg hnot).mpr h

theorem sfTcMemSafeRec_envSub_full (Ψ : CodeSpecEnv) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfTcMemSafeCompiledEnv Ψ))
        (sfTcMemSafeCompiledEnv Ψ))
      (sfTcMemSafeFullEnv Ψ) := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · exact (Env.override_pos hmem).mpr h
  · rcases h with ⟨hsig, _⟩ | ⟨hsig, hExt⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hfn ▸ List.mem_map_of_mem hf) hmem
    · exact (Env.override_neg hmem).mpr hExt

theorem sfTcMemSafeFullEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcMemSafeFullEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcMemSafeFullEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · have hRec := (Env.override_pos hmem).mp h
    rcases hRec with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      have has : f.as = as := congrArg (fun t => t.2.1) hsigEq
      have hrs : f.rs = bs := congrArg (fun t => t.2.2) hsigEq
      subst hfn; subst has; subst hrs
      have hwp := lkTcFullRecMod_sound_rec (sfTcMemSafeCompiledEnv Ψ) f hf xs m Q X
        (Or.inl ⟨hsig, k, hk⟩)
      exact ⟨f, List.mem_append_left _ hf, rfl, rfl, rfl,
        func_wp_to_wpRoInd (wp_env_mono (sfTcMemSafeRec_envSub_full Ψ) _ m hwp)⟩
    · obtain ⟨ex, hex, hsigEq⟩ := List.mem_map.mp hsig
      have hExNm : ex.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hExNm.symm ▸ hmem) (lkTcFullRecExterns_no_internal ex hex)
  · have hComp := (Env.override_neg hmem).mp h
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcMemSafeCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hComp
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_env_lift_top (sfTcMemSafeCompiled_envSub_full ro Ψ hΨM) hwp⟩

/-- **Master Closed Zero-Mock `725`-Fn Soundness (`sfTcMemSafeClosedEnv_sound`)**:
EVERY call accepted by `sfTcMemSafeClosedEnv ro Ψ` is implemented by a real compiled C0 function
`f ∈ sfMasterTcCbMod.fns` (`725` unique real C0 fns, `0` mocks, `0` externs, `0` exits!). -/
theorem sfTcMemSafeClosedEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcMemSafeClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcMemSafeClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hMaster
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcMemSafeFullEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    have hfM : f ∈ sfMasterTcCbMod.fns := by
      dsimp only [sfMasterTcCbMod]
      rcases List.mem_append.mp hf with hRec | hComp
      · exact List.mem_append_left _ (List.mem_append_right _ hRec)
      · exact List.mem_append_right _ hComp
    exact ⟨f, hfM, hfn, has, hrs, wpRoInd_env_lift_top (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q X hMaster
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_top (fun _ _ _ _ _ _ _ hg => Or.inr hg) hwp⟩

/-! ## 2. Unconditional `reduceNatBinop_strict_ok` (ALL `op : BitVec 32`) & EnvSub Lifts -/

/-- **100% Unconditional `reduceNatBinop_strict_ok`** for ALL `op : BitVec 32` inside zero-mock
`sfTcMemSafeCompiledEnv Ψ` (valid ops `{2..15}` via `msMem_reduceNatBinop_strict_valid_ok`,
invalid ops `∉ {2..15}` via `lkReduceNatBinopInvalidOpSpec`). -/
theorem msMem_reduceNatBinop_strict_all_ok {cfg Ψ H R A F d k op v1 n1 v2 n2 m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hv1 : LiveNatIn H v1 n1) (hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (hRv2 : RcReachMs cfg.R_env R H v2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32) → ∃ n, rE = .lit (.natVal n))) → Q (r, ()) m') :
    sfTcMemSafeCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hVal : lkNatBinOpValid op
  · exact Or.inl (msMem_reduceNatBinop_strict_valid_ok hm hv1 hRv1 hv2 hRv2 hStrict hVal hQ)
  · exact Or.inr ⟨rfl, rfl, rfl, hVal,
      hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm) (fun h => absurd rfl h)⟩

private theorem tcMsInvOps_envSub {R_env rt pool st tc M invMs Γ1 Γ2} (hsub : EnvSub Γ1 Γ2)
    (h : TcMsInvOps R_env rt pool st tc M invMs Γ1) :
    TcMsInvOps R_env rt pool st tc M invMs Γ2 :=
  { h with
    inc_ok := fun hm ho hQ => hsub _ _ _ _ _ _ _ (h.inc_ok hm ho hQ)
    dec_scalar_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_scalar_ok hm hQ)
    dec_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_ok hm hQ)
    setErr_ok := fun hm hc h1 h2 h3 hQ => hsub _ _ _ _ _ _ _ (h.setErr_ok hm hc h1 h2 h3 hQ)
    syncEnv_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.syncEnv_ok hm hQ)
    box_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.box_ok hm hQ)
    tag_expr_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.tag_expr_ok hm he hQ)
    tag_lit_ok := fun hm hl hQ => hsub _ _ _ _ _ _ _ (h.tag_lit_ok hm hl hQ)
    ctorGet_expr_ok := fun hm he hRe hi hQ =>
      hsub _ _ _ _ _ _ _ (h.ctorGet_expr_ok hm he hRe hi hQ)
    ctorGet_litNat_ok := fun hm hl hRl hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_litNat_ok hm hl hRl hQ)
    ctorGet_fvar_ok := fun hm he hRe hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_fvar_ok hm he hRe hQ)
    ctorGet_lctxType_ok := fun hm hd hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_lctxType_ok hm hd hQ)
    mapFind_ok := fun hm hmp he hRe hQ => hsub _ _ _ _ _ _ _ (h.mapFind_ok hm hmp he hRe hQ)
    mapInsert_ok := fun hm hmp hk hRk hv hRv hQ =>
      hsub _ _ _ _ _ _ _ (h.mapInsert_ok hm hmp hk hRk hv hRv hQ)
    psetContains_ok := fun hm hps ha hb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetContains_ok hm hps ha hb hQ)
    psetInsert_ok := fun hm hps ha hRa hb hRb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetInsert_ok hm hps ha hRa hb hRb hQ) }

private theorem tcMsVecLctxOps_envSub {R_env rt st tc invMs Γ1 Γ2} (hsub : EnvSub Γ1 Γ2)
    (h : TcMsVecLctxOps R_env rt st tc invMs Γ1) :
    TcMsVecLctxOps R_env rt st tc invMs Γ2 :=
  { vecNextCap_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.vecNextCap_ok hm hQ)
    u64VecAlloc_fresh_ok := fun hm hn hQ => hsub _ _ _ _ _ _ _ (h.u64VecAlloc_fresh_ok hm hn hQ)
    u64VecAlloc_objVec_ok := fun ht hm hl1 hl2 hQ =>
      hsub _ _ _ _ _ _ _ (h.u64VecAlloc_objVec_ok ht hm hl1 hl2 hQ)
    u64VecFillFwd_ok := fun hm he hRe hd ho ha hl hQ =>
      hsub _ _ _ _ _ _ _ (h.u64VecFillFwd_ok hm he hRe hd ho ha hl hQ)
    u64VecFillRev_ok := fun hm he hRe hd ho ha hl hQ =>
      hsub _ _ _ _ _ _ _ (h.u64VecFillRev_ok hm he hRe hd ho ha hl hQ)
    u64VecFree_ok := fun ht hm hQ => hsub _ _ _ _ _ _ _ (h.u64VecFree_ok ht hm hQ)
    objVecFree_ok := fun ht hm hQ => hsub _ _ _ _ _ _ _ (h.objVecFree_ok ht hm hQ)
    lctxIsLetFvar_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.lctxIsLetFvar_ok hm he hQ)
    lctxFindDeclFvar_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.lctxFindDeclFvar_ok hm he hQ)
    lctxWhnfFvar_ok := fun hm he hRe hQ => hsub _ _ _ _ _ _ _ (h.lctxWhnfFvar_ok hm he hRe hQ)
    lctxMkCdeclFresh_ok := fun hm hun hRun hty hRty hQ =>
      hsub _ _ _ _ _ _ _ (h.lctxMkCdeclFresh_ok hm hun hRun hty hRty hQ)
    lctxMkLdeclFresh_ok := fun hm hun hRun hty hRty hv hRv hQ =>
      hsub _ _ _ _ _ _ _ (h.lctxMkLdeclFresh_ok hm hun hRun hty hRty hv hRv hQ)
    lctxValidateFvars_ok := fun ht hm hp hQ =>
      hsub _ _ _ _ _ _ _ (h.lctxValidateFvars_ok ht hm hp hQ)
    lctxMkPi_ok := fun ht hm hp hb hRb hQ => hsub _ _ _ _ _ _ _ (h.lctxMkPi_ok ht hm hp hb hRb hQ)
    lctxMkLambda_ok := fun ht hm hp hb hRb hQ =>
      hsub _ _ _ _ _ _ _ (h.lctxMkLambda_ok ht hm hp hb hRb hQ) }

private theorem tcMsEnvOps_envSub {R_env rt pool st tc invMs Γ1 Γ2} (hsub : EnvSub Γ1 Γ2)
    (h : TcMsEnvOps R_env rt pool st tc invMs Γ1) :
    TcMsEnvOps R_env rt pool st tc invMs Γ2 :=
  { envFind_ok := fun hm he hn hQ => hsub _ _ _ _ _ _ _ (h.envFind_ok hm he hn hQ)
    isQuotInit_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.isQuotInit_ok hm he hQ)
    listLength_lps_ok := fun hm hl hQ => hsub _ _ _ _ _ _ _ (h.listLength_lps_ok hm hl hQ)
    listLength_lvls_ok := fun hm hl hQ => hsub _ _ _ _ _ _ _ (h.listLength_lvls_ok hm hl hQ)
    listHead_lps_ok := fun hm hl hR hQ => hsub _ _ _ _ _ _ _ (h.listHead_lps_ok hm hl hR hQ)
    listTail_lps_ok := fun hm hl hR hQ => hsub _ _ _ _ _ _ _ (h.listTail_lps_ok hm hl hR hQ)
    listHead_lvls_ok := fun hm hl hR hQ => hsub _ _ _ _ _ _ _ (h.listHead_lvls_ok hm hl hR hQ)
    listTail_lvls_ok := fun hm hl hR hQ => hsub _ _ _ _ _ _ _ (h.listTail_lvls_ok hm hl hR hQ)
    cinfoLparams_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cinfoLparams_ok hm hc hR hQ)
    cinfoType_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cinfoType_ok hm hc hR hQ)
    cinfoName_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cinfoName_ok hm hc hR hQ)
    cinfoHints_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cinfoHints_ok hm hc hR hQ)
    cinfoIsUnsafe_ok := fun hm hc hQ => hsub _ _ _ _ _ _ _ (h.cinfoIsUnsafe_ok hm hc hQ)
    cinfoIsDefn_ok := fun hm hc hQ => hsub _ _ _ _ _ _ _ (h.cinfoIsDefn_ok hm hc hQ)
    cinfoIsInduct_ok := fun hm hc hQ => hsub _ _ _ _ _ _ _ (h.cinfoIsInduct_ok hm hc hQ)
    cinfoIsCtor_ok := fun hm hc hQ => hsub _ _ _ _ _ _ _ (h.cinfoIsCtor_ok hm hc hQ)
    cinfoIsRec_ok := fun hm hc hQ => hsub _ _ _ _ _ _ _ (h.cinfoIsRec_ok hm hc hQ)
    cinfoVal_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cinfoVal_ok hm hc hR hQ)
    defnValSafety_ok := fun hm hd hQ => hsub _ _ _ _ _ _ _ (h.defnValSafety_ok hm hd hQ)
    inductValCtors_ok := fun hm hi hR hQ => hsub _ _ _ _ _ _ _ (h.inductValCtors_ok hm hi hR hQ)
    inductValHasProj_ok := fun hm hi hQ => hsub _ _ _ _ _ _ _ (h.inductValHasProj_ok hm hi hQ)
    inductValNparams_ok := fun hm hi hR hQ =>
      hsub _ _ _ _ _ _ _ (h.inductValNparams_ok hm hi hR hQ)
    inductValHasEta_ok := fun hm hi hQ => hsub _ _ _ _ _ _ _ (h.inductValHasEta_ok hm hi hQ)
    inductValHasLargeElim_ok := fun hm hi hQ =>
      hsub _ _ _ _ _ _ _ (h.inductValHasLargeElim_ok hm hi hQ)
    ctorValInduct_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.ctorValInduct_ok hm hc hR hQ)
    ctorValNparams_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.ctorValNparams_ok hm hc hR hQ)
    ctorValNfields_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.ctorValNfields_ok hm hc hR hQ)
    ctorGet_inductCval_ok := fun hm hi hR hQ =>
      hsub _ _ _ _ _ _ _ (h.ctorGet_inductCval_ok hm hi hR hQ)
    cvalName_ok := fun hm hc hR hQ => hsub _ _ _ _ _ _ _ (h.cvalName_ok hm hc hR hQ)
    recValRules_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recValRules_ok hm hr hR hQ)
    recValMajorInduct_ok := fun hm hr hR hQ =>
      hsub _ _ _ _ _ _ _ (h.recValMajorInduct_ok hm hr hR hQ)
    recValMajorIdx_ok := fun hm hr hQ => hsub _ _ _ _ _ _ _ (h.recValMajorIdx_ok hm hr hQ)
    recValK_ok := fun hm hr hQ => hsub _ _ _ _ _ _ _ (h.recValK_ok hm hr hQ)
    recValNparams_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recValNparams_ok hm hr hR hQ)
    recValNmotives_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recValNmotives_ok hm hr hR hQ)
    recValNminors_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recValNminors_ok hm hr hR hQ)
    getRecRuleFor_ok := fun hm hr hR hmaj hQ =>
      hsub _ _ _ _ _ _ _ (h.getRecRuleFor_ok hm hr hR hmaj hQ)
    recRuleNfields_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recRuleNfields_ok hm hr hR hQ)
    recRuleRhs_ok := fun hm hr hR hQ => hsub _ _ _ _ _ _ _ (h.recRuleRhs_ok hm hr hR hQ)
    rhCompare_ok := fun hm ha hb hQ => hsub _ _ _ _ _ _ _ (h.rhCompare_ok hm ha hb hQ)
    rhIsRegular_ok := fun hm ha hQ => hsub _ _ _ _ _ _ _ (h.rhIsRegular_ok hm ha hQ) }

/-! ## 3. Exact Single-Edge Boundary Isolation (`limbLenNat = lkMaxMpzLimbs`) & Top Assembly -/

/-- Exact single remaining edge-case boundary for field `#153/153` (`reduceNatBinop_checked_ok`)
when `op ∈ {2, 4}` (`ADD` / `MUL`) produces an MPZ with EXACTLY `lkMaxMpzLimbs` (`0x0FFFFFFF`)
limbs while `LkTwoZoneExtInv` permits `rt->del_cap = 0`. Every other case (`152/153` full fields
+ all `limbLenNat ≠ lkMaxMpzLimbs` cases of `reduceNatBinop_checked_ok`) is 100% unconditionally
discharged inside zero-mock `sfTcMemSafeCompiledEnv Ψ`! -/
@[expose] def SfReduceNatBinopMaxLimbOk (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (Γext : Env) : Prop :=
  ∀ {H R A F d k op v1 n1 v2 n2 m} {Q : Post [i64]},
    SfTcMemSafeInvAtMem cfg Ψ H R A F d k m →
    LiveNatIn H v1 n1 → RcReachMs cfg.R_env R H v1 →
    LiveNatIn H v2 n2 → RcReachMs cfg.R_env R H v2 →
    (op = 2#32 ∨ op = 4#32) →
    limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs →
    (∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           Γext ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMem cfg Ψ H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)

/-- **Part 3/4 (`TcMsExprOps`, `55/56` Unconditional + Strict-Part of `#56`)** inside zero-mock
`sfTcMemSafeCompiledEnv Ψ` over raw `SfTcMemSafeInvAtMem cfg Ψ` (given Mode-V `hAcc` when
`cfg.hooks ≠ 0#64`, trivial for Plain mode, and ONLY the single `limbLenNat = lkMaxMpzLimbs`
edge `hMaxLimb`). -/
theorem sfMsExprOps_compiled_of_boundary (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelErrZeroOk cfg Ψ)
    (hMaxLimb : SfReduceNatBinopMaxLimbOk cfg Ψ (sfTcMemSafeCompiledEnv Ψ)) :
    TcMsExprOps cfg.R_env cfg.rt cfg.pool cfg.tc
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcMemSafeCompiledEnv Ψ) :=
  { accelDispatch_ok := fun hm he hRe hQ =>
      Or.inl (msMem_accelDispatch_ok ⟨hm, hAcc⟩ he hRe fun r H' m' hst hm' hres =>
        hQ r H' m' hst hm'.1 hres)
    unfoldDef_ok := fun hm he hRe hQ => Or.inl (msMem_unfoldDef_ok hm he hRe hQ)
    hasLooseBvars_ok := fun hm he hQ => Or.inl (msMem_hasLooseBvars_ok hm he hQ)
    hasFvar_ok := fun hm he hQ => Or.inl (msMem_hasFvar_ok hm he hQ)
    binderInfo_ok := fun hm he hbi hQ => Or.inl (msMem_binderInfo_ok hm he hbi hQ)
    exprEqv_ok := fun hm ha hb hQ => Or.inl (msMem_exprEqv_ok hm ha hb hQ)
    getAppFn_ok := fun hm he hRe hQ => Or.inl (msMem_getAppFn_ok hm he hRe hQ)
    getAppNumArgs_ok := fun hm he hQ => Or.inl (msMem_getAppNumArgs_ok hm he hQ)
    normZero_ok := fun hm hu hQ => Or.inl (msMem_normZero_ok hm hu hQ)
    levelEquiv_ok := fun hm ha _ hb _ hQ => Or.inl (msMem_levelEquiv_ok hm ha hb hQ)
    levelListEquiv_ok := fun hm ha _ hb _ hQ => Or.inl (msMem_levelListEquiv_ok hm ha hb hQ)
    checkLevel_ok := fun hm hu _ hQ => Or.inl (msMem_checkLevel_ok hm hu hQ)
    levelMkSucc_ok := fun hm hu hdb hQ => Or.inl (msMem_levelMkSucc_ok hm hu hdb hQ)
    levelMkIMax_ok := fun hm hu hdbu _ hv hdbv _ hQ =>
      Or.inl (msMem_levelMkIMax_ok hm hu hdbu hv hdbv hQ)
    exprMkSort_ok := fun hm hu hdb hQ => Or.inl (msMem_exprMkSort_ok hm hu hdb hQ)
    exprMkApp_ok := fun hm hf ha hQ => Or.inl (msMem_exprMkApp_ok hm hf ha hQ)
    exprMkConst_ok := fun hm hnm hus hdb hQ => Or.inl (msMem_exprMkConst_ok hm hnm hus hdb hQ)
    exprMkBVar_ok := fun hm hn hQ => Or.inl (msMem_exprMkBVar_ok hm hn hQ)
    exprMkLam_ok := fun hm hnm hd hb hQ => Or.inl (msMem_exprMkLam_ok hm hnm hd hb hQ)
    exprMkProj_ok := fun hm hsn hidx hp hQ => Or.inl (msMem_exprMkProj_ok hm hsn hidx hp hQ)
    litMkNat_ok := fun hm hn hQ => Or.inl (msMem_litMkNat_ok hm hn hQ)
    exprMkLit_ok := fun hm hl hQ => Or.inl (msMem_exprMkLit_ok hm hl hQ)
    litType_ok := fun hm hl _ hQ => Or.inl (msMem_litType_ok hm hl hQ)
    litEq_ok := fun hm ha hb hQ => Or.inl (msMem_litEq_ok hm ha hb hQ)
    mkDontCare_ok := fun hm hQ => Or.inl (msMem_mkDontCare_ok hm hQ)
    instLParams_ok := fun hm he hRe hps hRps hvs hdb hRvs hQ =>
      Or.inl (msMem_instLParams_ok hm he hRe hps hRps hvs hdb hRvs hQ)
    inst1_ok := fun hm he hRe hs hRs hQ => Or.inl (msMem_inst1_ok hm he hRe hs hRs hQ)
    inst_buf_ok := fun hm hd hlen he hRe hptrs hsc hQ =>
      Or.inl (msMem_inst_buf_ok hm hd hlen he hRe hptrs hsc hQ)
    instRev_buf_ok := fun hm hd hlen he hRe hptrs hsc hQ =>
      Or.inl (msMem_instRev_buf_ok hm hd hlen he hRe hptrs hsc hQ)
    instRev_objVec_ok := fun htok hm he hRe hptrs hQ =>
      Or.inl (msMem_instRev_objVec_ok htok hm he hRe hptrs hQ)
    cheapBeta_ok := fun hm he hRe hQ => Or.inl (msMem_cheapBeta_ok hm he hRe hQ)
    applyRevArgs_ok := fun hm hd hlen hfn hptrs hc hQ =>
      Or.inl (msMem_applyRevArgs_ok hm hd hlen hfn hptrs hc hQ)
    mkAppSlice_buf_ok := fun hm hd hlen hfn hptrs hsc hQ =>
      Or.inl (msMem_mkAppSlice_buf_ok hm hd hlen hfn hptrs hsc hQ)
    mkAppSlice_objVec_ok := fun htok hm hfn hptrs hQ =>
      Or.inl (msMem_mkAppSlice_objVec_ok htok hm hfn hptrs hQ)
    toProjIdx_ok := fun hm hi hQ => Or.inl (msMem_toProjIdx_ok hm hi hQ)
    natSizeInBytes_ok := fun hm hn hQ => Or.inl (msMem_natSizeInBytes_ok hm hn hQ)
    checkNatSize_ok := fun hm hQ => Or.inl (msMem_checkNatSize_ok hm hQ)
    natToU64Sat_ok := fun hm hn hQ => Or.inl (msMem_natToU64Sat_ok hm hn hQ)
    natBeq_ok := fun hm ha hb hQ => Or.inl (msMem_natBeq_ok hm ha hb hQ)
    exprToNatVal_ok := fun hm he hRe hQ => Or.inl (msMem_exprToNatVal_ok hm he hRe hQ)
    natSucc_ok := fun hm hv hRv hQ =>
      Or.inl (msMem_natSucc_ok hm hv hRv fun r H' m' hst hbr =>
        hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ =>
          ⟨hr0, fun hΓ' hCont => hOv (fun hex x m0 P hg => hΓ' hex x m0 P (Or.inl hg)) hCont⟩))
    reduceNatBinop_strict_ok := fun hm hv1 hRv1 hv2 hRv2 hSt hQ =>
      msMem_reduceNatBinop_strict_all_ok hm hv1 hRv1 hv2 hRv2 hSt hQ
    reduceNatBinop_checked_ok := fun {H R A F d k op v1 n1 v2 n2 m Q}
        hm hv1 hRv1 hv2 hRv2 h24 hQ => by
      by_cases hEqMax : limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs
      · exact hMaxLimb hm hv1 hRv1 hv2 hRv2 h24 hEqMax hQ
      · exact Or.inl (msMem_reduceNatBinop_checked_ok_of_boundary hm hv1 hRv1 hv2 hRv2 h24
          (fun h => absurd h hEqMax) fun r H' m' hst hbr =>
            hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ =>
              ⟨hr0, fun hΓ' hCont =>
                hOv (fun hex x m0 P hg => hΓ' hex x m0 P (Or.inl hg)) hCont⟩))
    getCountArg_ok := fun hm hn hQ => Or.inl (msMem_getCountArg_ok hm hn hQ)
    nameIsNatOp_ok := fun hm hnm hQ => Or.inl (msMem_nameIsNatOp_ok hm hnm hQ)
    isNatZero_ok := fun hm he hQ => Or.inl (msMem_isNatZero_ok hm he hQ)
    isNatSucc_ok := fun hm he hRe hQ => Or.inl (msMem_isNatSucc_ok hm he hRe hQ)
    natLitToCtor_ok := fun hm he hRe hQ => Or.inl (msMem_natLitToCtor_ok hm he hRe hQ)
    isStrOfList_ok := fun hm hs hQ => Or.inl (msMem_isStrOfList_ok hm hs hQ)
    strLitToCtor_ok := fun hm he hRe hQ => Or.inl (msMem_strLitToCtor_ok hm he hRe hQ)
    isEagerReduce_ok := fun hm he hQ => Or.inl (msMem_isEagerReduce_ok hm he hQ)
    isBoolTrue_ok := fun hm he hQ => Or.inl (msMem_isBoolTrue_ok hm he hQ)
    isQuotName_ok := fun hm hnm hQ => Or.inl (msMem_isQuotName_ok hm hnm hQ)
    isCtorApp_ok := fun hm he hQ => Or.inl (msMem_isCtorApp_ok hm he hQ)
    isDelta_ok := fun hm he hQ => Or.inl (msMem_isDelta_ok hm he hQ)
    nameEq_ok := fun hm ha hb hQ => Or.inl (msMem_nameEq_ok hm ha hb hQ) }

/-- **Unified `4/4`-Part `TcMemSafeLower` Assembly (`152/153` Unconditional + Strict-Part of
`#153`) inside Closed Zero-Mock `sfTcMemSafeCompiledEnv Ψ`!**
Parametric ONLY in `hAcc` (vacuous for Plain mode `cfg.hooks = 0#64`) and the single exact
`limbLenNat = lkMaxMpzLimbs` edge `hMaxLimb` (ZERO `witRemLowerEnv`!). -/
theorem sfTcMemSafeLower_compiled_of_boundary (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelErrZeroOk cfg Ψ)
    (hMaxLimb : SfReduceNatBinopMaxLimbOk cfg Ψ (sfTcMemSafeCompiledEnv Ψ)) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcMemSafeCompiledEnv Ψ) :=
  { inv := tcMsInvOps_envSub (sfTcMemSafeCompiled_of_totalTerm Ψ) (sfMsInvOps_compiled cfg Ψ)
    vl := tcMsVecLctxOps_envSub (sfTcMemSafeCompiled_of_totalTerm Ψ)
      (sfMsVecLctxOps_compiled cfg Ψ)
    expr := sfMsExprOps_compiled_of_boundary cfg Ψ hAcc hMaxLimb
    env := tcMsEnvOps_envSub (sfTcMemSafeCompiled_of_totalTerm Ψ) (sfMsEnvOps_compiled cfg Ψ) }

/-- **Closed `Func.wp` Total Memory-Safety Induction Theorem
(`lkTcFullMemSafe_closed_of_boundary`)**: fires `lkTcFullMemSafe_ind` over closed zero-mock
`sfTcMemSafeCompiledEnv Ψ` (whose recursive `Env.ofModuleRec lkTcFullRecMod ...` embeds
unshadowed into `725`-fn `sfTcMemSafeClosedEnv ro Ψ` via `sfTcMemSafeRec_envSub_closed`),
parameterized ONLY by the single exact `limbLenNat = lkMaxMpzLimbs` edge `hMaxLimb`! -/
theorem lkTcFullMemSafe_closed_of_boundary (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelErrZeroOk cfg Ψ)
    (hMaxLimb : SfReduceNatBinopMaxLimbOk cfg Ψ (sfTcMemSafeCompiledEnv Ψ)) :
    ∀ fl : Nat, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcMemSafeCompiledEnv Ψ) fl :=
  lkTcFullMemSafe_ind (sfTcMemSafeLower_compiled_of_boundary cfg Ψ hAcc hMaxLimb)

/-- **Closed `725`-Fn `Func.wpRoInd` Lift for ALL `7` Top-Level TypeChecker Entry Points**
(`whnf`, `infer`, `isDefEq`, `check`, `ensureSortCore`, `ensureSort`, `isProp`) directly inside
`sfTcMemSafeClosedEnv ro Ψ`! -/
theorem sfTcMemSafeRec_envSub_closed (ro : RoState) (Ψ : CodeSpecEnv) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfTcMemSafeCompiledEnv Ψ))
        (sfTcMemSafeCompiledEnv Ψ))
      (sfTcMemSafeClosedEnv ro Ψ) :=
  fun nm as bs xs m Q X h => Or.inl (sfTcMemSafeRec_envSub_full Ψ nm as bs xs m Q X h)

/-! ## 4. Formal `0`-Hypothesis Obstruction Theorems for `limbLenNat = lkMaxMpzLimbs` -/

/-- **Formal Obstruction (Core Step):** Under `LkDecChildOomPost` (`del_stack` OOM sticky-freeze
at `del_cap = 0`), dropping a last-ref (`rc = 1`) MPZ `rnat` with `limbs.length = lkMaxMpzLimbs`
CANNOT preserve global `LkHeapMpzBoundWf` (`limbs.length < lkMaxMpzLimbs`), because the OOM
sticky-freeze branch leaves `rnat` live with `rc = lkRcStuckSt` and unchanged `limbs.length =
lkMaxMpzLimbs`. -/
theorem lkDecChildOomPost_stuck_mpz_false {H H_queued : LkHeapMap} {Q : List (BitVec 64)}
    {rnat : BitVec 64} {eo : LkHeapObj} {mpA mpS : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {lcap : Nat}
    (hr0 : rnat ≠ 0#64) (hrNs : isTaggedScalar rnat = false)
    (hH : H rnat = some eo) (hrc : eo.hdr.rc = 1#32)
    (hpay : eo.pay = .mpz mpA mpS mpD limbs lcap) (hlen : limbs.length = lkMaxMpzLimbs) :
    ¬ LkDecChildOomPost H H_queued LkPersistMap.empty Q rnat
      (fun H1 _ _ => LkHeapMpzBoundWf H1) := by
  intro hpost
  unfold LkDecChildOomPost at hpost
  rw [ite_eq_right (fun h => h.elim hr0 (by rw [hrNs]; decide))] at hpost
  dsimp only [LkPersistMap.empty] at hpost
  rw [hH] at hpost; dsimp only at hpost
  have hlast : lkRcIsLastRef eo.hdr.rc = true := by rw [hrc]; decide
  rw [ite_eq_left hlast] at hpost
  have hBnd := hpost.2
  have hIns : (H.insert rnat { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) rnat =
      some { eo with hdr := { eo.hdr with rc := lkRcStuckSt } } := by
    simp [LkHeapMap.insert]
  have hlt := hBnd rnat _ mpA mpS mpD limbs lcap hIns hpay
  omega

/-- **Formal Obstruction — Path A (`lk_expr_mk_lit` OOM calling `lk_dec(rt, lit)`):**
On ANY `k : Nat`, `LkWorklistDropOomSafe` dropping a 1-child `Literal.natVal` node `lit -> rnat`
whose child MPZ `rnat` has `rc = 1` and `limbs.length = lkMaxMpzLimbs` CANNOT establish global
`LkHeapMpzBoundWf`! -/
theorem lkWorklistDropOomSafe_lit_mpz_false {k : Nat} {H : LkHeapMap}
    {lit rnat : BitVec 64} {eo_lit eo_nat : LkHeapObj} {mpA mpS : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {lcap : Nat}
    (hne : lit ≠ rnat) (hr0 : rnat ≠ 0#64) (hrNs : isTaggedScalar rnat = false)
    (hch : eo_lit.pay.children = [rnat]) (hH : H rnat = some eo_nat)
    (hrc : eo_nat.hdr.rc = 1#32) (hpay : eo_nat.pay = .mpz mpA mpS mpD limbs lcap)
    (hlen : limbs.length = lkMaxMpzLimbs) :
    ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k lit eo_lit
      (H.erase lit) [] LkHeapMap.empty := by
  intro hdrop
  have hHer : (H.erase lit) rnat = some eo_nat := by
    simp [LkHeapMap.erase, Ne.symm hne, hH]
  have hlast : lkRcIsLastRef eo_nat.hdr.rc = true := by rw [hrc]; decide
  have hIns :
      ((H.erase lit).insert rnat { eo_nat with hdr := { eo_nat.hdr with rc := lkRcStuckSt } })
      rnat = some { eo_nat with hdr := { eo_nat.hdr with rc := lkRcStuckSt } } := by
    simp [LkHeapMap.insert]
  cases k with
  | zero =>
    unfold LkWorklistDropOomSafe at hdrop
    rw [hch] at hdrop
    unfold LkDecChildrenOomPost LkDecChildOomPost at hdrop
    rw [ite_eq_right (fun h => h.elim hr0 (by rw [hrNs]; decide))] at hdrop
    dsimp only [LkPersistMap.empty] at hdrop
    rw [hHer] at hdrop; dsimp only at hdrop
    rw [ite_eq_left hlast] at hdrop
    have hlt := hdrop.2.2.2 rnat _ mpA mpS mpD limbs lcap hIns hpay
    omega
  | succ k' =>
    unfold LkWorklistDropOomSafe at hdrop
    rw [hch] at hdrop
    unfold LkDecChildrenOomPost LkDecChildOomPost at hdrop
    rw [ite_eq_right (fun h => h.elim hr0 (by rw [hrNs]; decide))] at hdrop
    dsimp only [LkPersistMap.empty] at hdrop
    rw [hHer] at hdrop; dsimp only at hdrop
    rw [ite_eq_left hlast] at hdrop
    rcases hdrop.2 with ⟨_, _, hBnd⟩ | ⟨Q1', nxt, _, hNil, _⟩
    · have hlt := hBnd rnat _ mpA mpS mpD limbs lcap hIns hpay; omega
    · exact absurd hNil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm

/-- **Formal Obstruction — Path B (`cDec rt r` on `r -> lit -> rnat`):**
On ANY `k : Nat`, `LkWorklistDropOomSafe` dropping a 1-child `Expr.lit` node `r -> lit` where
`lit` has `rc = 1` and live `rnat` (`limbs.length = lkMaxMpzLimbs`) sits in `H` CANNOT establish
global `LkHeapMpzBoundWf` (on `del_stack` OOM, `lit` freezes to `lkRcStuckSt` leaving `rnat`
permanently live with `limbs.length = lkMaxMpzLimbs`)! -/
theorem lkWorklistDropOomSafe_expr_lit_mpz_false {k : Nat} {H : LkHeapMap}
    {r lit rnat : BitVec 64} {eo_r eo_lit eo_nat : LkHeapObj}
    {mpA mpS : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {lcap : Nat}
    (hrl : r ≠ lit) (hrr : r ≠ rnat) (hlr : lit ≠ rnat)
    (hl0 : lit ≠ 0#64) (hlNs : isTaggedScalar lit = false)
    (hch : eo_r.pay.children = [lit])
    (hHlit : H lit = some eo_lit) (hrcLit : eo_lit.hdr.rc = 1#32)
    (hHnat : H rnat = some eo_nat) (hpay : eo_nat.pay = .mpz mpA mpS mpD limbs lcap)
    (hlen : limbs.length = lkMaxMpzLimbs) :
    ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k r eo_r
      (H.erase r) [] LkHeapMap.empty := by
  intro hdrop
  have hHerLit : (H.erase r) lit = some eo_lit := by simp [LkHeapMap.erase, Ne.symm hrl, hHlit]
  have hlast : lkRcIsLastRef eo_lit.hdr.rc = true := by rw [hrcLit]; decide
  have hInsNat :
      ((H.erase r).insert lit { eo_lit with hdr := { eo_lit.hdr with rc := lkRcStuckSt } }) rnat =
      some eo_nat := by
    simp [LkHeapMap.insert, LkHeapMap.erase, Ne.symm hlr, Ne.symm hrr, hHnat]
  cases k with
  | zero =>
    unfold LkWorklistDropOomSafe at hdrop
    rw [hch] at hdrop
    unfold LkDecChildrenOomPost LkDecChildOomPost at hdrop
    rw [ite_eq_right (fun h => h.elim hl0 (by rw [hlNs]; decide))] at hdrop
    dsimp only [LkPersistMap.empty] at hdrop
    rw [hHerLit] at hdrop; dsimp only at hdrop
    rw [ite_eq_left hlast] at hdrop
    have hlt := hdrop.2.2.2 rnat _ mpA mpS mpD limbs lcap hInsNat hpay
    omega
  | succ k' =>
    unfold LkWorklistDropOomSafe at hdrop
    rw [hch] at hdrop
    unfold LkDecChildrenOomPost LkDecChildOomPost at hdrop
    rw [ite_eq_right (fun h => h.elim hl0 (by rw [hlNs]; decide))] at hdrop
    dsimp only [LkPersistMap.empty] at hdrop
    rw [hHerLit] at hdrop; dsimp only at hdrop
    rw [ite_eq_left hlast] at hdrop
    rcases hdrop.2 with ⟨_, _, hBnd⟩ | ⟨Q1', nxt, _, hNil, _⟩
    · have hlt := hBnd rnat _ mpA mpS mpD limbs lcap hInsNat hpay; omega
    · exact absurd hNil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkNatBinOpValid
#assert_std3 lkReduceNatBinopInvalidOpSpec
#assert_std3 lk_reduce_nat_binop_invalidOp_wp
#assert_std3 sfTcMemSafeInvalidOpEnv
#assert_std3 sfTcMemSafeCompiledEnv
#assert_std3 sfTcMemSafeFullEnv
#assert_std3 sfTcMemSafeClosedEnv
#assert_std3 lk_reduce_nat_binop_mem_sfFullCompiledTcMod
#assert_std3 sfTcMemSafeCompiled_of_totalTerm
#assert_std3 sfTcMemSafeCompiledEnv_sound
#assert_std3 sfTcMemSafeCompiled_envSub_full
#assert_std3 sfTcMemSafeRec_envSub_full
#assert_std3 sfTcMemSafeFullEnv_sound
#assert_std3 sfTcMemSafeClosedEnv_sound
#assert_std3 msMem_reduceNatBinop_strict_all_ok
#assert_std3 SfReduceNatBinopMaxLimbOk
#assert_std3 sfMsExprOps_compiled_of_boundary
#assert_std3 sfTcMemSafeLower_compiled_of_boundary
#assert_std3 lkTcFullMemSafe_closed_of_boundary
#assert_std3 sfTcMemSafeRec_envSub_closed
#assert_std3 lkDecChildOomPost_stuck_mpz_false
#assert_std3 lkWorklistDropOomSafe_lit_mpz_false
#assert_std3 lkWorklistDropOomSafe_expr_lit_mpz_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
