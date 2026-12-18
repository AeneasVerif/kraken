/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C `lazy_delta_reduction`, `fuelCut_isDefEqCoreH`, & Master `lkTcFullCicH_ind`
(`SingleFile/UnivTcFullCicClose`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the Wave-C heap-indexed,
frame-polymorphic, 19-rule `IsDefEqCastB` mutual-induction soundness engine over the REAL `102`-fn
cyclic `lkTcFullRecMod`:

1. **`lazyDeltaLoopH_sound_aux` & `rank6_lazyDeltaReductionH`**:
   - Closes `lean__tc_lazy_delta_reduction` directly over `ConsumingStep2H` + symmetric
     `TcDefEqPairCastB` (including bare-`.sort` fast paths via `rank5_lkReduceNat_sortH`!).
2. **`fuelCut_isDefEqCoreH` (`lean__tc_is_def_eq_core`, Rank `0`)**:
   - Proves `defEqCoreCleanH_ok`, `defEqCoreFallbacksH_ok`, `defEqCoreAfterDeltaH_ok`,
     `defEqCoreAfterBoolH_ok`, and `fuelCut_isDefEqCoreH` over `FreshOwnedH` + `ConsumingStep2H` +
     `consumingStep2H_drop2_to_borrow`!
3. **Master Well-Founded Mutual Induction (`lkTcFullCicH_ind`)**:
   - Discharges `∀ fl : Nat, TcFullCicAtH ... fl` by strong induction on `fl` and exact topological
     rank `0..11`, with **ZERO** `TcCicCalleeSound` hypothesis!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicClose leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyH4 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extH4 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyH4 _ hex) h

local macro "ecall4" h:term : tactic =>
  `(tactic| (refine cCall_extH4 ($h) (by decide)))

local macro "mlist4" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_4 (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem lkDecStep_anti_base_4 {S1 S2 : BitVec 64 → Prop} {o : BitVec 64}
    {H H' : LkHeapMap} (hsub : ∀ p, S1 p → S2 p) (h : LkDecStep S2 o H H') :
    LkDecStep S1 o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

private theorem stepEq_refl (eE : LkExpr) (e' : VExpr) {P : Prop} : (eE = eE ∧ e' = e') ∨ P :=
  Or.inl ⟨rfl, rfl⟩

private theorem stepEq_trans {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E e2E : LkExpr} {e0' e1' e2' : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h01 : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T)
    (h12 : (e2E = e1E ∧ e1' = e2') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1' e2' T) :
    (e2E = e0E ∧ e0' = e2') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e2' T := by
  rcases h01 with ⟨rfl, rfl⟩ | ⟨T, h1⟩
  · exact h12
  · rcases h12 with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact Or.inr ⟨T, h1⟩
    · exact Or.inr ⟨T, .trans h1 (hmE.metaCast.defeq_cast h2 (IsDefEqCastB.refl_r h1))⟩

private theorem typedOrSort_step {InBound bud env oc} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E : LkExpr} {e0' e1' : VExpr}
    (h0 : TcTypedOrSortCastB InBound bud env oc lps v Δ e0E e0')
    (hs : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T) :
    TcTypedOrSortCastB InBound bud env oc lps v Δ e1E e1' := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨T, h⟩
  · exact h0
  · exact Or.inl ⟨T, IsDefEqCastB.refl_r h⟩

private theorem hasType_step {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E : LkExpr} {e0' e1' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' A)
    (hs : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T) :
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1' A := by
  rcases hs with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact h0
  · exact IsDefEqCastB.refl_r (hmE.metaCast.defeq_cast h h0)

private theorem pair_after_step {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {a0E b0E aE bE : LkExpr} {a0' b0' a' b' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ a0E b0E a0' b0' A)
    (hA : (aE = a0E ∧ a0' = a') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a' Ta)
    (hB : (bE = b0E ∧ b0' = b') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b' Tb) :
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A := by
  rcases hpair with ⟨haA, hbT⟩ | ⟨hbA, haT⟩
  · exact Or.inl ⟨hasType_step hmE haA hA, typedOrSort_step hbT hB⟩
  · exact Or.inr ⟨hasType_step hmE hbA hB, typedOrSort_step haT hA⟩

private theorem defeq_pullback_pair {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {a0E b0E aE bE : LkExpr} {a0' b0' a' b' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hA : (aE = a0E ∧ a0' = a') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a' Ta)
    (hB : (bE = b0E ∧ b0' = b') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b' Tb)
    (hAB : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b0' A := by
  have h1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b' A := by
    rcases hA with ⟨_, rfl⟩ | ⟨_, ha⟩
    · exact hAB
    · exact .trans (.symm (hmE.metaCast.defeq_cast (.symm ha) (IsDefEqCastB.refl_l hAB))) hAB
  rcases hB with ⟨_, rfl⟩ | ⟨_, hb⟩
  · exact h1
  · exact .trans h1 (hmE.metaCast.defeq_cast (.symm hb) (IsDefEqCastB.refl_r h1))

private theorem pair_left_typed_or_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A) :
    (∃ Ta, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta) ∨
      (∃ uE u', aE = .sort uE ∧ a' = .sort u' ∧ lkLevelToVLevel lps uE = some u') := by
  rcases hpair with ⟨haA, _⟩ | ⟨_, haT⟩
  · exact Or.inl ⟨A, haA⟩
  · exact haT

private theorem pair_right_typed_or_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A) :
    (∃ Tb, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb) ∨
      (∃ uE u', bE = .sort uE ∧ b' = .sort u' ∧ lkLevelToVLevel lps uE = some u') :=
  pair_left_typed_or_sort hpair.symm

private theorem pair_both_typed_of_ne_sort {InBound bud env oc lkenv lps v Δ aE bE a' b' A}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hna : ∀ uE, aE ≠ .sort uE) (hnb : ∀ uE, bE ≠ .sort uE) :
    ∃ Ta Tb, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb ∧
      (IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' Ta →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) := by
  rcases tcDefEqPairCastB_cases hmE hpair with ⟨Ta, haTa, hbT, hcast⟩ | ⟨uE, _, hEq, _⟩
  · rcases hbT with ⟨Tb, hbTb⟩ | ⟨uE, _, hEq, _⟩
    · exact ⟨Ta, Tb, haTa, hbTb, hcast⟩
    · exact False.elim (hnb uE hEq)
  · exact False.elim (hna uE hEq)

private theorem handlesSafe2_of_fresh2_consuming {H0 H1 H2 H3 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (hfp0 : LiveFootprint H0 S)
    (hfrA : FreshOwnedH H0 H1 S a)
    (hfrB : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = a)) b)
    (hc : ConsumingStep2H S H2 H3 a b a1 b1 err) :
    LkHandlesSafe H3 S [a1, b1] ∧ (err = 0#32 → LkHandlesSafe H3 S [b1, a1]) := by
  let Sa := HeapReach H1 (fun p => S p ∨ p = a)
  have hSsubA : ∀ p, S p → Sa p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have haSa : Sa a := TwoZoneReach.root (Or.inr rfl)
  have hSafe1 : LkHandlesSafe H1 S [a] := lkHandlesSafe_singleton_of_fresh hfp0 hfrA
  have hfp1 := liveFootprint_mono_on hfp0 hfrA.1.1
  have hSafe2ab : LkHandlesSafe H2 S [a, b] := by
    simpa only [List.singleton_append] using hfrB.2.2 S [a] [] hfp1 hSsubA
      (fun x hx => by simp at hx; subst hx; exact haSa) hSafe1
  have hSafe2ba : LkHandlesSafe H2 S [b, a] := by
    simpa only [List.nil_append] using hfrB.2.2 S [] [a] hfp1 hSsubA
      (fun x hx => by simp at hx; subst hx; exact haSa) hSafe1
  have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsubA hfrB.1.1)
  exact hc.2 S [] hfp2 (fun _ h => h) (fun _ h => nomatch h) hSafe2ab hSafe2ba

public section

/-! ## 1. `lazyDeltaLoopH_sound_aux` & `rank6_lazyDeltaReductionH` -/

private theorem lazyDeltaLoopH_sound_aux
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {S Fr Δ lps a0E b0E a0' b0' A Q} (hv : okV lps)
    (hpair0 : TcDefEqPairCastB InBound bud env oc lps v Δ a0E b0E a0' b0' A)
    (kOut k : Nat) (hkOut : kOut ≤ fl) (hk : k ≤ kOut)
    (H : LkHeapMap) (hfp : LiveFootprint H S)
    (a b : BitVec 64) (aE bE : LkExpr) (a' b' : VExpr) (m : Mem 64)
    (hm : invH H Fr Δ lps k m)
    (hdaE : LiveExprIn H a aE) (hdbE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hstepA : (aE = a0E ∧ a0' = a') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a' Ta)
    (hstepB : (bE = b0E ∧ b0' = b') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b' Tb)
    (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (hQ : ∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err →
      invH H' Fr Δ lps kOut m' → LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b0' A) ∧
        (st = 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = a0E ∧ a0' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a1' Ta) ∧
            ((b1E = b0E ∧ b0' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') :
    leanTcLazyDeltaLoop (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tc Q (k + 1) a b m := by
  have hpair := pair_after_step hmE hpair0 hstepA hstepB
  let S1 := HeapReach H (fun p => S p ∨ p = a ∨ p = b)
  have hfpS1 : LiveFootprint H S1 :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
      rcases hp with hpS | rfl | rfl
      · exact hfp.2 p hpS
      · exact liveExprIn_liveObjAtH hdaE
      · exact liveExprIn_liveObjAtH hdbE
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have haS1 : S1 a := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hbS1 : S1 b := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hmemOff : lean__tc_is_def_eq_offset ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemNat : lk_tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist4)
  have hmemCore : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hmemStep : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  dsimp only [leanTcLazyDeltaLoop]
  obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel H Fr Δ lps k m hm
  refine ⟨flV, Rfl, hmfl, ?_⟩
  by_cases hfl0 : flV = 0#64
  · rw [ite_eq_left hfl0]
    exact fullFailH hs hm hfpS1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hbr1 hm1 =>
      fullDec1NH hs 4 hm1 fun m2 hm2 =>
        hQ a b 3#32 ec H1 m2 (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr1)
          (hs.inv_mono hk hm2)
          (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr1.1 hfpS1.1 hbS1 hdbE)) fun _ =>
            ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflpos : 0 < flV.toNat := by
      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    cases k with
    | zero => omega
    | succ k' =>
      have hk'lt : k' < kOut := by omega
      have hk'le : k' ≤ kOut := Nat.le_of_lt hk'lt
      have hk'fl : k' ≤ fl := Nat.le_trans hk'le hkOut
      have hm1' : invH H Fr Δ lps k' m1 := hs.inv_mono (by omega) (hupd hfl0 m1 hm1)
      have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M k' rk' 0 ≤ kBudget M kOut 6 0 - 1 := fun {rk'} hrk =>
        kBudget_sub1_fuel hk'lt hrk (Nat.zero_le M)
      have hretErr : ∀ ec H' m', BorrowStepH S1 H H' → invH H' Fr Δ lps k' m' →
          cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
            (fun m'' => Q (a, b, 3#32, ec, ()) m'') m' := fun ec H' m' hbr' hm' =>
        fullDec1NH hs 4 hm' fun m'' hm'' =>
          hQ a b 3#32 ec H' m'' (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr')
            (hs.inv_mono hk'le hm'')
            (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr'.1 hfpS1.1 hbS1 hdbE))
            fun _ => ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
      let Γp := lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)
      let doStepB (m' : Mem 64) : Prop :=
        cCall Γp "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
          (fun (a', b', st, err, ()) m2 =>
            cDec1N Γp rt 4 (fun m3 =>
              if err ≠ 0#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 3#32, err, ()) m'')) m3
              else if st = 1#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 2#32, 0#32, ()) m'')) m3
              else if st = 2#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 1#32, 0#32, ()) m'')) m3
              else if st = 3#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 0#32, 0#32, ()) m'')) m3
              else cDec1N Γp rt 2 (leanTcLazyDeltaLoop Γp rt tc Q (k' + 1) a' b') m3) m2) m'
      have hdoStep : ∀ H' m', BorrowStepH S1 H H' → invH H' Fr Δ lps k' m' → doStepB m' :=
        fun H' m' hbr' hm' => by
        dsimp only [doStepB, Γp]
        have hcPre : ConsumingStep2H S H H' a b a b 0#32 :=
          consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr'
        have ⟨hab', hba'Fn⟩ := hcPre.2 S [] hfp (fun _ h => h) (fun _ h => nomatch h) hab hba
        have hfp' := liveFootprint_mono_on hfp hcPre.1
        refine cCall_fullRec_fn (hbf (by omega)) hmemStep
          (rank4_lazyDeltaStepH hmE hs hdE hfull hk'fl hv hm' hfp'
            (liveExprIn_mono_on hbr'.1 hfpS1.1 haS1 hdaE)
            (liveExprIn_mono_on hbr'.1 hfpS1.1 hbS1 hdbE)
            hlcA hlcB hcohA hcohB htrA htrB hpair hab' (hba'Fn rfl)
            fun a1 b1 st err H2 m2 hc2 hm2 hlb1 hstep => ?_)
        have hc02 : ConsumingStep2H S H H2 a b a1 b1 err := consumingStep2H_trans hcPre hc2
        refine fullDec1NH hs 4 hm2 fun m3 hm3 => ?_
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr]
          exact fullDec1NH hs 4 hm3 fun m4 hm4 => fullDec1NH hs 2 hm4 fun m5 hm5 =>
            hQ a1 b1 3#32 err H2 m5 hc02 (hs.inv_mono hk'le hm5) hlb1 fun hz => absurd hz herr
        · rw [ite_eq_right herr]
          have herr0 : err = 0#32 := Decidable.of_not_not herr
          obtain ⟨hEq2, hCont⟩ := hstep herr0
          by_cases hs1 : st = 1#32
          · rw [ite_eq_left hs1]
            obtain ⟨a1E, b1E, a1', b1', hda1, hdb1, hlc1, hlc2, hcoh1, hcoh2, htr1, htr2,
              hAs, hBs⟩ := hCont (hs1 ▸ by decide)
            exact fullDec1NH hs 4 hm3 fun m4 hm4 => fullDec1NH hs 2 hm4 fun m5 hm5 =>
              hQ a1 b1 2#32 0#32 H2 m5 (herr0 ▸ hc02) (hs.inv_mono hk'le hm5) hlb1 fun _ =>
                ⟨fun hc => absurd hc (by decide), fun _ =>
                  ⟨a1E, b1E, a1', b1', hda1, hdb1, hlc1, hlc2, hcoh1, hcoh2, htr1, htr2,
                    stepEq_trans hmE hstepA hAs, stepEq_trans hmE hstepB hBs⟩⟩
          · rw [ite_eq_right hs1]; by_cases hs2 : st = 2#32
            · rw [ite_eq_left hs2]
              exact fullDec1NH hs 4 hm3 fun m4 hm4 => fullDec1NH hs 2 hm4 fun m5 hm5 =>
                hQ a1 b1 1#32 0#32 H2 m5 (herr0 ▸ hc02) (hs.inv_mono hk'le hm5) hlb1 fun _ =>
                  ⟨fun _ => defeq_pullback_pair hmE hstepA hstepB (hEq2 hs2), fun hc => by cases hc⟩
            · rw [ite_eq_right hs2]; by_cases hs3 : st = 3#32
              · rw [ite_eq_left hs3]
                exact fullDec1NH hs 4 hm3 fun m4 hm4 => fullDec1NH hs 2 hm4 fun m5 hm5 =>
                  hQ a1 b1 0#32 0#32 H2 m5 (herr0 ▸ hc02) (hs.inv_mono hk'le hm5) hlb1 fun _ =>
                    ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
              · rw [ite_eq_right hs3]
                obtain ⟨a1E, b1E, a1', b1', hda1, hdb1, hlc1, hlc2, hcoh1, hcoh2, htr1, htr2,
                  hAs, hBs⟩ := hCont hs2
                have ⟨hab2, hba2Fn⟩ := hc2.2 S [] hfp' (fun _ h => h) (fun _ h => nomatch h)
                  hab' (hba'Fn rfl)
                exact fullDec1NH hs 2 hm3 fun m4 hm4 =>
                  lazyDeltaLoopH_sound_aux hmE hs hdI hdE hfull hv hpair0 kOut k' hkOut hk'le
                    H2 (liveFootprint_mono_on hfp' hc2.1) a1 b1 a1E b1E a1' b1' m4 hm4 hda1 hdb1
                    hlc1 hlc2 hcoh1 hcoh2 htr1 htr2
                    (stepEq_trans hmE hstepA hAs) (stepEq_trans hmE hstepB hBs)
                    hab2 (hba2Fn herr0)
                    fun a2 b2 st' err' H3 m5 hc23 hm5 hlb2 hres =>
                      hQ a2 b2 st' err' H3 m5 (consumingStep2H_trans (herr0 ▸ hc02) hc23) hm5
                        hlb2 hres
      let tryNatB (m' : Mem 64) : Prop :=
        cCall1 Γp "lk_tc_reduce_nat" t2 i64 (tc, a, ()) (fun tvRaw =>
          mAdoptTcOptRes Γp rt tc tvRaw
            (fun ec => cDec1N Γp rt 4 (fun m'' => Q (a, b, 3#32, ec, ()) m''))
            (cCall1 Γp "lk_tc_reduce_nat" t2 i64 (tc, b, ()) (fun svRaw =>
              mAdoptTcOptRes Γp rt tc svRaw
                (fun ec => cDec1N Γp rt 4 (fun m'' => Q (a, b, 3#32, ec, ()) m'')) doStepB
                (fun sv =>
                  cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                    (fun (ok, eq, err, ()) m2 =>
                      if ok = false then
                        cDec1N Γp rt 4
                          (cDec Γp rt sv (fun m'' => Q (a, b, 3#32, err, ()) m'')) m2
                      else cDec1N Γp rt 4
                        (cDec Γp rt sv
                          (fun m'' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'')) m2))))
            (fun tv =>
              cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b, ())
                (fun (ok, eq, err, ()) m2 =>
                  if ok = false then
                    cDec1N Γp rt 4
                      (cDec Γp rt tv (fun m'' => Q (a, b, 3#32, err, ()) m'')) m2
                  else cDec1N Γp rt 4
                    (cDec Γp rt tv
                      (fun m'' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'')) m2))) m'
      have htryNatB : ∀ H3 m3, BorrowStepH S1 H H3 → invH H3 Fr Δ lps k' m3 →
          cCall1 Γp "lk_tc_reduce_nat" t2 i64 (tc, b, ()) (fun svRaw =>
            mAdoptTcOptRes Γp rt tc svRaw
              (fun ec => cDec1N Γp rt 4 (fun m'' => Q (a, b, 3#32, ec, ()) m'')) doStepB
              (fun sv =>
                cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                  (fun (ok, eq, err, ()) m2 =>
                    if ok = false then
                      cDec1N Γp rt 4
                        (cDec Γp rt sv (fun m'' => Q (a, b, 3#32, err, ()) m'')) m2
                    else cDec1N Γp rt 4
                      (cDec Γp rt sv
                        (fun m'' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'')) m2))) m3 :=
        fun H3 m3 hbr03 hm3 => by
        dsimp only [Γp]
        have hfpS13 := liveFootprint_mono_on hfpS1 hbr03.1
        have hdbE3 := liveExprIn_mono_on hbr03.1 hfpS1.1 hbS1 hdbE
        rcases pair_right_typed_or_sort hpair with ⟨Tb, hbTb⟩ | ⟨uE, _, hbEq, _, _⟩
        · refine cCall_fullRec_fn (hbf (by omega)) hmemNat
            (rank5_lkReduceNatH hs hdI hfull hk'fl hv hm3 hfpS13 hbS1
              ⟨bE, hdbE3, hlcB, hcohB, htrB⟩ hbTb fun svRaw H4 m4 hbr4 hm4 hsv => ?_)
          have hbr04 := borrowStepH_trans hbr03 hbr4
          refine fullAdoptTcOptResH hs hfpS13 hbr4 hm4 (fun h0 => (hsv h0).1)
            (fun ec H' m' hbr' hm' => hretErr ec H' m' (borrowStepH_trans hbr03 hbr') hm')
            (hdoStep H4 m4 hbr04 hm4) (fun hsv0 => ?_)
          obtain ⟨hfrSv, sv', ⟨svE, hdsvE, hlcSv, hcohSv, htrSv⟩, hdeqSv⟩ := hsv hsv0
          have hfpS14 := liveFootprint_mono_on hfpS13 hbr4.1
          let S2 := HeapReach H4 (fun p => S1 p ∨ p = svRaw)
          have hfpS2 : LiveFootprint H4 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
              hp.elim (hfpS14.2 p) (· ▸ liveExprIn_liveObjAtH hdsvE)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSvIn2 : S2 svRaw := TwoZoneReach.root (Or.inr rfl)
          have hpairSv : TcDefEqPairCastB InBound bud env oc lps v Δ aE svE a' sv' A :=
            pair_after_step hmE hpair (stepEq_refl aE a') (Or.inr ⟨Tb, hdeqSv⟩)
          refine cCall_fullRec_fn (hbf (by omega)) hmemCore
            (hfull.cut.isDefEqCore_ok hk'fl hv hm4 hfpS2 (hS1sub2 a haS1) hSvIn2
              (liveExprIn_mono_on hbr04.1 hfpS1.1 haS1 hdaE) hdsvE hlcA hlcSv hcohA hcohSv htrA
              htrSv hpairSv fun ok eq err H5 m5 hbr5 hm5 heq => ?_); dsimp only
          have hfrSv5 := freshOwnedH_comp_borrow hfpS13 hS1sub2 hSvIn2 (hs.inv_wf hm5)
            (hs.inv_noDangling hm5) hfrSv hbr5
          have hfpS15 := liveFootprint_mono_on hfpS13 hfrSv5.1.1
          cases ok
          · simp only [↓reduceIte]
            exact fullDec1NH hs 4 hm5 fun m6 hm6 => by
              ecall4 hs.dec_drop_ok H5 S1 Fr Δ lps k' svRaw m6 _ hm6 hfpS15 hfrSv5.2.1
                fun _ H6 m7 hst6 hm7 =>
                  have hbr06 := borrowStepH_trans hbr03 (freshOwnedH_drop_to_borrow hfpS13
                    (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                    hfrSv5 hst6)
                  hQ a b 3#32 err H6 m7 (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr06)
                    (hs.inv_mono hk'le hm7)
                    (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr06.1 hfpS1.1 hbS1 hdbE))
                    fun _ => ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            exact fullDec1NH hs 4 hm5 fun m6 hm6 => by
              ecall4 hs.dec_drop_ok H5 S1 Fr Δ lps k' svRaw m6 _ hm6 hfpS15 hfrSv5.2.1
                fun _ H6 m7 hst6 hm7 =>
                  have hbr06 := borrowStepH_trans hbr03 (freshOwnedH_drop_to_borrow hfpS13
                    (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                    hfrSv5 hst6)
                  hQ a b (if eq then 1#32 else 0#32) 0#32 H6 m7
                    (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr06) (hs.inv_mono hk'le hm7)
                    (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr06.1 hfpS1.1 hbS1 hdbE))
                    fun _ => ⟨fun h1 => by
                      cases eq
                      · cases h1
                      · exact defeq_pullback_pair hmE hstepA
                          (stepEq_trans (e2E := svE) hmE hstepB (Or.inr ⟨Tb, hdeqSv⟩))
                          (heq rfl rfl),
                     fun h2 => by cases eq <;> cases h2⟩
        · refine cCall_fullRec_fn (hbf (by omega)) hmemNat
            (rank5_lkReduceNat_sortH (S := S1) hs hdE hm3 hfpS13 (hbEq ▸ hdbE3)
              fun svRaw H4 m4 hbr4 hm4 hfalse => ?_)
          have hbr04 := borrowStepH_trans hbr03 hbr4
          exact fullAdoptTcOptResH hs hfpS13 hbr4 hm4 (fun h0 => False.elim (hfalse h0))
            (fun ec H' m' hbr' hm' => hretErr ec H' m' (borrowStepH_trans hbr03 hbr') hm')
            (hdoStep H4 m4 hbr04 hm4) (fun h0 => False.elim (hfalse h0))
      have htryNat : ∀ H2 m2, BorrowStepH S1 H H2 → invH H2 Fr Δ lps k' m2 → tryNatB m2 :=
        fun H2 m2 hbr02 hm2 => by
        dsimp only [tryNatB, Γp]
        have hfpS12 := liveFootprint_mono_on hfpS1 hbr02.1
        have hdaE2 := liveExprIn_mono_on hbr02.1 hfpS1.1 haS1 hdaE
        rcases pair_left_typed_or_sort hpair with ⟨Ta, haTa⟩ | ⟨uE, _, haEq, _, _⟩
        · refine cCall_fullRec_fn (hbf (by omega)) hmemNat
            (rank5_lkReduceNatH hs hdI hfull hk'fl hv hm2 hfpS12 haS1
              ⟨aE, hdaE2, hlcA, hcohA, htrA⟩ haTa fun tvRaw H3 m3 hbr3 hm3 htv => ?_)
          have hbr03 := borrowStepH_trans hbr02 hbr3
          refine fullAdoptTcOptResH hs hfpS12 hbr3 hm3 (fun h0 => (htv h0).1)
            (fun ec H' m' hbr' hm' => hretErr ec H' m' (borrowStepH_trans hbr02 hbr') hm')
            (htryNatB H3 m3 hbr03 hm3) (fun htv0 => ?_)
          obtain ⟨hfrTv, tv', ⟨tvE, hdtvE, hlcTv, hcohTv, htrTv⟩, hdeqTv⟩ := htv htv0
          have hfpS13 := liveFootprint_mono_on hfpS12 hbr3.1
          let S2 := HeapReach H3 (fun p => S1 p ∨ p = tvRaw)
          have hfpS2 : LiveFootprint H3 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
              hp.elim (hfpS13.2 p) (· ▸ liveExprIn_liveObjAtH hdtvE)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hTvIn2 : S2 tvRaw := TwoZoneReach.root (Or.inr rfl)
          have hpairTv : TcDefEqPairCastB InBound bud env oc lps v Δ tvE bE tv' b' A :=
            pair_after_step hmE hpair (Or.inr ⟨Ta, hdeqTv⟩) (stepEq_refl bE b')
          refine cCall_fullRec_fn (hbf (by omega)) hmemCore
            (hfull.cut.isDefEqCore_ok hk'fl hv hm3 hfpS2 hTvIn2 (hS1sub2 b hbS1) hdtvE
              (liveExprIn_mono_on hbr03.1 hfpS1.1 hbS1 hdbE) hlcTv hlcB hcohTv hcohB htrTv htrB
              hpairTv fun ok eq err H4 m4 hbr4 hm4 heq => ?_); dsimp only
          have hfrTv4 := freshOwnedH_comp_borrow hfpS12 hS1sub2 hTvIn2 (hs.inv_wf hm4)
            (hs.inv_noDangling hm4) hfrTv hbr4
          have hfpS14 := liveFootprint_mono_on hfpS12 hfrTv4.1.1
          cases ok
          · simp only [↓reduceIte]
            exact fullDec1NH hs 4 hm4 fun m5 hm5 => by
              ecall4 hs.dec_drop_ok H4 S1 Fr Δ lps k' tvRaw m5 _ hm5 hfpS14 hfrTv4.2.1
                fun _ H5 m6 hst5 hm6 =>
                  have hbr05 := borrowStepH_trans hbr02 (freshOwnedH_drop_to_borrow hfpS12
                    (hs.inv_wf hm5) (hs.inv_noDangling hm5) (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                    hfrTv4 hst5)
                  hQ a b 3#32 err H5 m6 (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr05)
                    (hs.inv_mono hk'le hm6)
                    (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr05.1 hfpS1.1 hbS1 hdbE))
                    fun _ => ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            exact fullDec1NH hs 4 hm4 fun m5 hm5 => by
              ecall4 hs.dec_drop_ok H4 S1 Fr Δ lps k' tvRaw m5 _ hm5 hfpS14 hfrTv4.2.1
                fun _ H5 m6 hst5 hm6 =>
                  have hbr05 := borrowStepH_trans hbr02 (freshOwnedH_drop_to_borrow hfpS12
                    (hs.inv_wf hm5) (hs.inv_noDangling hm5) (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                    hfrTv4 hst5)
                  hQ a b (if eq then 1#32 else 0#32) 0#32 H5 m6
                    (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr05) (hs.inv_mono hk'le hm6)
                    (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr05.1 hfpS1.1 hbS1 hdbE))
                    fun _ => ⟨fun h1 => by
                      cases eq
                      · cases h1
                      · exact defeq_pullback_pair hmE
                          (stepEq_trans (e2E := tvE) hmE hstepA (Or.inr ⟨Ta, hdeqTv⟩)) hstepB
                          (heq rfl rfl),
                     fun h2 => by cases eq <;> cases h2⟩
        · refine cCall_fullRec_fn (hbf (by omega)) hmemNat
            (rank5_lkReduceNat_sortH (S := S1) hs hdE hm2 hfpS12 (haEq ▸ hdaE2)
              fun tvRaw H3 m3 hbr3 hm3 hfalse => ?_)
          have hbr03 := borrowStepH_trans hbr02 hbr3
          exact fullAdoptTcOptResH hs hfpS12 hbr3 hm3 (fun h0 => False.elim (hfalse h0))
            (fun ec H' m' hbr' hm' => hretErr ec H' m' (borrowStepH_trans hbr02 hbr') hm')
            (htryNatB H3 m3 hbr03 hm3) (fun h0 => False.elim (hfalse h0))
      refine cCall_fullRec_fn (hbf (by omega)) hmemOff
        (hfull.isDefEqOffset_ok hk'fl hv hm1' hfpS1 haS1 hbS1 hdaE hdbE hlcA hlcB hcohA hcohB
          htrA htrB hpair fun ok rOff err H2 m2 hbr2 hm2 hrOff => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]; exact hretErr err H2 m2 hbr2 hm2
      · simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hne2 : rOff ≠ 2#32
        · rw [ite_eq_left hne2]
          exact fullDec1NH hs 4 hm2 fun m3 hm3 =>
            hQ a b rOff 0#32 H2 m3 (consumingStep2H_of_borrow hSsub1 haS1 hbS1 hbr2)
              (hs.inv_mono hk'le hm3)
              (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr2.1 hfpS1.1 hbS1 hdbE)) fun _ =>
                ⟨fun h1 => defeq_pullback_pair hmE hstepA hstepB (hrOff rfl h1),
                 fun h2 => absurd h2 hne2⟩
        · rw [ite_eq_right hne2]
          have hdaE2 := liveExprIn_mono_on hbr2.1 hfpS1.1 haS1 hdaE
          have hdbE2 := liveExprIn_mono_on hbr2.1 hfpS1.1 hbS1 hdbE
          ecall4 hs.hasFvar_ok H2 Fr Δ lps k' a aE m2 _ hm2 hdaE2 fun (hfa, ()) m3 hm3 => ?_
          dsimp only
          have hchkEager : ∀ m4, invH H2 Fr Δ lps k' m4 →
              mRd32 (tc + 36#64) (fun er m5 =>
                if er ≠ 0#32 then tryNatB m5 else doStepB m5) m4 := fun m4 hm4 => by
            obtain ⟨er, Rer, hmer, _⟩ := hs.inv_eager H2 Fr Δ lps k' m4 hm4
            refine ⟨er, Rer, hmer, ?_⟩; dsimp only
            by_cases her : er ≠ 0#32
            · rw [ite_eq_left her]; exact htryNat H2 m4 hbr2 hm4
            · rw [ite_eq_right her]; exact hdoStep H2 m4 hbr2 hm4
          by_cases hfa0 : hfa ≠ 0#32
          · rw [ite_eq_left hfa0]; exact hchkEager m3 hm3
          · rw [ite_eq_right hfa0]
            ecall4 hs.hasFvar_ok H2 Fr Δ lps k' b bE m3 _ hm3 hdbE2 fun (hfb, ()) m4 hm4 => ?_
            dsimp only
            by_cases hfb0 : hfb ≠ 0#32
            · rw [ite_eq_left hfb0]; exact hchkEager m4 hm4
            · rw [ite_eq_right hfb0]; exact htryNat H2 m4 hbr2 hm4
termination_by k

theorem rank6_lazyDeltaReductionH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps a0 b0 a0E b0E a0' b0' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hda : LiveExprIn H a0 a0E) (hdb : LiveExprIn H b0 b0E)
    (hlcA : lkExprLC a0E) (hlcB : lkExprLC b0E)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ a0E)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ b0E)
    (htrA : TrExprS env lkenv lps Δ a0E a0') (htrB : TrExprS env lkenv lps Δ b0E b0')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ a0E b0E a0' b0' A)
    (hab : LkHandlesSafe H S [a0, b0]) (hba : LkHandlesSafe H S [b0, a0])
    (hQ : ∀ a1 b1 st err H' m', ConsumingStep2H S H H' a0 b0 a1 b1 err →
      invH H' Fr Δ lps k m' → LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b0' A) ∧
        (st = 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = a0E ∧ a0' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a1' Ta) ∧
            ((b1E = b0E ∧ b0' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lean__tc_lazy_delta_reduction" t4 tDeltaRes
      (rt, tc, a0, b0, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist4
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction, leanTcLazyDeltaReductionSpec]
  exact ⟨k + 1, lazyDeltaLoopH_sound_aux hmE hs hdI hdE hfull hv hpair k k hk (Nat.le_refl k) H
    hfp a0 b0 a0E b0E a0' b0' m hm hda hdb hlcA hlcB hcohA hcohB htrA htrB
    (stepEq_refl a0E a0') (stepEq_refl b0E b0') hab hba hQ⟩

/-! ## 2. `fuelCut_isDefEqCoreH` (`lean__tc_is_def_eq_core`, Rank `0`) -/

private theorem defEqCoreCleanH_ok
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext f}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H0 H1 H2 H3 S Fr Δ lps v tN0 sN0 tN sN errD t' s' A Q res m}
    (hfp0 : LiveFootprint H0 S)
    (hfrT0 : FreshOwnedH H0 H1 S tN0)
    (hfrS0 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = tN0)) sN0)
    (hc : ConsumingStep2H S H2 H3 tN0 sN0 tN sN errD)
    (hlb : LkLiveObjAtH H3 sN)
    (hm : invH H3 Fr Δ lps f m)
    (hres : res.1 = true → res.2.1 = true →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps (f + 1) m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q res m := by
  rcases res with ⟨ok, eq, err, ⟨⟩⟩
  dsimp only [leanTcDefEqCoreClean]
  have hSsubA : ∀ p, S p → HeapReach H1 (fun q => S q ∨ q = tN0) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfp3 : LiveFootprint H3 S :=
    liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hfrT0.1.1
      (LkHeapLeOn.trans (LkHeapLeOn.anti hSsubA hfrS0.1.1) hc.1))
  have hSafe3 : LkHandlesSafe H3 S [tN, sN] :=
    (handlesSafe2_of_fresh2_consuming hfp0 hfrT0 hfrS0 hc).1
  refine fullDec1NH hs 2 hm fun m1 hm1 => ?_
  refine fullDropHandleH hs hm1 hfp3 (fun z hz => by simp at hz; subst hz; exact hlb) hSafe3
    fun H4 m2 hd1 hm2 hSafe4 => ?_
  have hsubSb1 : ∀ q, HeapReach H3 (fun p => S p ∨ p = sN) q →
      HeapReach H3 (fun p => S p ∨ ∃ z ∈ [sN], p = z) q := by
    intro q hq; induction hq with
    | root hr =>
      exact TwoZoneReach.root (hr.elim Or.inl fun h => Or.inr ⟨sN, List.mem_cons_self, h⟩)
    | step _ hc' ih => exact TwoZoneReach.step ih hc'
  have hd1' : LkDecStep (HeapReach H3 (fun p => S p ∨ p = sN)) tN H3 H4 :=
    lkDecStep_anti_base_4 hsubSb1 hd1
  have hfp4 : LiveFootprint H4 S :=
    liveFootprint_mono_on hfp3 (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd1'.1)
  refine fullDropHandleH (hs0 := []) hs hm2 hfp4 (fun _ h => nomatch h) hSafe4
    fun H5 m3 hd2 hm3 _ => ?_
  have hd2' : LkDecStep S sN H4 H5 :=
    lkDecStep_anti_base_4 (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd2
  have hbr05 : BorrowStepH S H0 H5 :=
    consumingStep2H_drop2_to_borrow hfp0 (hs.inv_wf hm1) (hs.inv_noDangling hm1)
      (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hs.inv_wf hm3) (hs.inv_noDangling hm3)
      hfrT0 hfrS0 hc hd1' hd2'
  refine fullDec1NH hs 2 hm3 fun m4 hm4 => ?_
  exact fullRecDepthExitH hs hm4 fun m5 hm5 =>
    hQ ok eq err H5 m5 hbr05 (hs.inv_mono (Nat.le_succ f) hm5) hres

private abbrev fallbacksCont (Γp : Env) (rt tc tN sN : BitVec 64) (Q : Post tExpB)
    (tNNRaw sNN : BitVec 64) (m2 : Mem 64) : Prop :=
  if tNNRaw ≠ tN ∨ sNN ≠ sN then
    cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tNNRaw, sNN, ())
      (fun res => cDec Γp rt sNN (cDec Γp rt tNNRaw
        (leanTcDefEqCoreClean Γp rt tc tN sN Q res))) m2
  else
    cDec Γp rt sNN (cDec Γp rt tNNRaw
      (cCall Γp "lean__tc_is_def_eq_app" t4 tExpB (rt, tc, tN, sN, ())
        (fun (ok1, a1, err1, ()) m3 =>
          if ok1 = false then leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err1, ()) m3
          else if a1 = true then leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m3
          else cCall Γp "lean__tc_try_eta_expansion_core" t4 tExpB (rt, tc, tN, sN, ())
            (fun (ok2, e1, err2, ()) m4 =>
              if ok2 = false then leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err2, ()) m4
              else if e1 = true then leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m4
              else cCall Γp "lean__tc_try_eta_expansion_core" t4 tExpB (rt, tc, sN, tN, ())
                (fun (ok3, e2, err3, ()) m5 =>
                  if ok3 = false then
                    leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err3, ()) m5
                  else if e2 = true then
                    leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m5
                  else cCall Γp "lean__tc_try_eta_struct_core" t4 tExpB (rt, tc, tN, sN, ())
                    (fun (ok4, es1, err4, ()) m6 =>
                      if ok4 = false then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err4, ()) m6
                      else if es1 = true then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m6
                      else cCall Γp "lean__tc_try_eta_struct_core" t4 tExpB (rt, tc, sN, tN, ())
                        (fun (ok5, es2, err5, ()) m7 =>
                          if ok5 = false then
                            leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err5, ()) m7
                          else if es2 = true then
                            leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m7
                          else cCall Γp "lean__tc_try_string_lit_expansion_core" t4 tExpU
                            (rt, tc, tN, sN, ()) (fun (ok6, sl1, err6, ()) m8 =>
                              if ok6 = false then
                                leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err6, ()) m8
                              else if sl1 ≠ 2#32 then
                                leanTcDefEqCoreClean Γp rt tc tN sN Q
                                  (true, decide (sl1 = 1#32), 0#32, ()) m8
                              else cCall Γp "lean__tc_try_string_lit_expansion_core" t4 tExpU
                                (rt, tc, sN, tN, ()) (fun (ok7, sl2, err7, ()) m9 =>
                                  if ok7 = false then
                                    leanTcDefEqCoreClean Γp rt tc tN sN Q
                                      (false, false, err7, ()) m9
                                  else if sl2 ≠ 2#32 then
                                    leanTcDefEqCoreClean Γp rt tc tN sN Q
                                      (true, decide (sl2 = 1#32), 0#32, ()) m9
                                  else cCall Γp "lean__tc_is_def_eq_unit_like" t4 tExpB
                                    (rt, tc, tN, sN, ())
                                    (leanTcDefEqCoreClean Γp rt tc tN sN Q) m9) m8) m7) m6) m5) m4)
          m3))) m2

private theorem defEqCoreFallbacksH_ok
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext f}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hpf : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext f)
    {H0 H1 H2 H3 S Fr Δ lps tN0 sN0 tN sN tE sE tNE sNE t' s' tN' sN' A Q m}
    (hv : okV lps) (hfp0 : LiveFootprint H0 S)
    (hfrT0 : FreshOwnedH H0 H1 S tN0)
    (hfrS0 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = tN0)) sN0)
    (hc : ConsumingStep2H S H2 H3 tN0 sN0 tN sN 0#32)
    (hm : invH H3 Fr Δ lps f m)
    (hdtNE : LiveExprIn H3 tN tNE) (hdsNE : LiveExprIn H3 sN sNE)
    (hlcTN : lkExprLC tNE) (hlcSN : lkExprLC sNE)
    (hcohTN : TrExprCohSub InBound bud env oc lkenv lps v Δ tNE)
    (hcohSN : TrExprCohSub InBound bud env oc lkenv lps v Δ sNE)
    (htrTN : TrExprS env lkenv lps Δ tNE tN') (htrSN : TrExprS env lkenv lps Δ sNE sN')
    (hpair0 : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hstepT : (tNE = tE ∧ t' = tN') ∨
      ∃ Tt, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' tN' Tt)
    (hstepS : (sNE = sE ∧ s' = sN') ∨
      ∃ Ts, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx s' sN' Ts)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps (f + 1) m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q m := by
  have hpairN := pair_after_step hmE hpair0 hstepT hstepS
  have hSsubA : ∀ p, S p → HeapReach H1 (fun q => S q ∨ q = tN0) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfp3 : LiveFootprint H3 S :=
    liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hfrT0.1.1
      (LkHeapLeOn.trans (LkHeapLeOn.anti hSsubA hfrS0.1.1) hc.1))
  let S3 := HeapReach H3 (fun p => S p ∨ p = tN ∨ p = sN)
  have hfpS3 : LiveFootprint H3 S3 :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
      rcases hp with hpS | rfl | rfl
      · exact hfp3.2 p hpS
      · exact liveExprIn_liveObjAtH hdtNE
      · exact liveExprIn_liveObjAtH hdsNE
  have hSsub3 : ∀ p, S p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have htN3 : S3 tN := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hsN3 : S3 sN := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M f rk' 0 ≤ kBudget M (f + 1) 0 0 - 1 := fun {rk'} hrk =>
    kBudget_sub1_fuel (Nat.lt_succ_self f) hrk (Nat.zero_le M)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemDC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hmemApp : lean__tc_is_def_eq_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hmemEta : lean__tc_try_eta_expansion_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hmemES : lean__tc_try_eta_struct_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hmemStr : lean__tc_try_string_lit_expansion_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemUL : lean__tc_is_def_eq_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hclAt : ∀ H' m' res, BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        res m' := fun H' m' res hbr' hm' hres => by
    have hc' : ConsumingStep2H S H2 H' tN0 sN0 tN sN 0#32 :=
      consumingStep2H_trans hc (consumingStep2H_of_borrow hSsub3 htN3 hsN3 hbr')
    exact defEqCoreCleanH_ok hs hfp0 hfrT0 hfrS0 hc'
      (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr'.1 hfpS3.1 hsN3 hdsNE)) hm' hres hQ
  have hclErr : ∀ ec H' m', BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (false, false, ec, ()) m' :=
    fun ec H' m' hbr' hm' => hclAt H' m' _ hbr' hm' fun hc => by cases hc
  have hclOk : ∀ H' m', BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (true, true, 0#32, ()) m' := fun H' m' hbr' hm' hNS =>
    hclAt H' m' _ hbr' hm' fun _ _ => defeq_pullback_pair hmE hstepT hstepS hNS
  have hstep2 : ∀ tNNRaw H4 m4, BorrowStepH S3 H3 H4 → invH H4 Fr Δ lps f m4 →
      FreshOwnedH H3 H4 S3 tNNRaw →
      ∀ tNNE tNN', LiveExprIn H4 tNNRaw tNNE → lkExprLC tNNE →
        TrExprCohSub InBound bud env oc lkenv lps v Δ tNNE →
        TrExprS env lkenv lps Δ tNNE tNN' →
        ((tNNE = tNE ∧ tN' = tNN') ∨
          ∃ Tt, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' tNN' Tt) →
      cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) "lk_tc_whnf_core" t2ii i64
        (tc, sN, 0#32, 0#32, ()) (fun sNNRaw =>
          mAdoptTcRes (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc sNNRaw
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tNNRaw
              (leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc tN sN Q (false, false, ec, ())))
            (fun sNN => fallbacksCont (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
              rt tc tN sN Q tNNRaw sNN)) m4 := fun tNNRaw H4 m4 hbr4 hm4 hfrTNN tNNE tNN' hdtNNE
      hlcTNN hcohTNN htrTNN hstepTNN => by
    have hfpS34 := liveFootprint_mono_on hfpS3 hbr4.1
    let S4 := HeapReach H4 (fun p => S3 p ∨ p = tNNRaw)
    have hfpS4 : LiveFootprint H4 S4 :=
      liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
        hp.elim (hfpS34.2 p) (· ▸ liveExprIn_liveObjAtH hdtNNE)
    have hS3sub4 : ∀ p, S3 p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hTnn4 : S4 tNNRaw := TwoZoneReach.root (Or.inr rfl)
    have hcontS : ∀ sNNRaw H5 m5, BorrowStepH S4 H4 H5 → invH H5 Fr Δ lps f m5 →
        FreshOwnedH H4 H5 S4 sNNRaw →
        ∀ sNNE sNN', LiveExprIn H5 sNNRaw sNNE → lkExprLC sNNE →
          TrExprCohSub InBound bud env oc lkenv lps v Δ sNNE →
          TrExprS env lkenv lps Δ sNNE sNN' →
          ((sNNE = sNE ∧ sN' = sNN') ∨
            ∃ Ts, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx sN' sNN' Ts) →
        fallbacksCont (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
          rt tc tN sN Q tNNRaw sNNRaw m5 := fun sNNRaw H5 m5 hbr5 hm5 hfrSNN sNNE sNN' hdsNNE
        hlcSNN hcohSNN htrSNN hstepSNN => by
      dsimp only [fallbacksCont]
      have hfpS45 := liveFootprint_mono_on hfpS4 hbr5.1
      by_cases hchg : tNNRaw ≠ tN ∨ sNNRaw ≠ sN
      · rw [ite_eq_left hchg]
        let S5 := HeapReach H5 (fun p => S4 p ∨ p = sNNRaw)
        have hfpS5 : LiveFootprint H5 S5 :=
          liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
            hp.elim (hfpS45.2 p) (· ▸ liveExprIn_liveObjAtH hdsNNE)
        have hS4sub5 : ∀ p, S4 p → S5 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hSnn5 : S5 sNNRaw := TwoZoneReach.root (Or.inr rfl)
        have hpairNN := pair_after_step hmE hpairN hstepTNN hstepSNN
        refine cCall_fullRec_fn (hbf (by omega)) hmemDC
          (hpf.cut.isDefEqCore_ok (Nat.le_refl f) hv hm5 hfpS5 (hS4sub5 tNNRaw hTnn4) hSnn5
            (liveExprIn_mono_on hbr5.1 hfpS4.1 hTnn4 hdtNNE) hdsNNE hlcTNN hlcSNN hcohTNN hcohSNN
            htrTNN htrSNN hpairNN fun ok eq err H6 m6 hbr6 hm6 heq => ?_)
        have hfrSnn6 := freshOwnedH_comp_borrow hfpS4 hS4sub5 hSnn5 (hs.inv_wf hm6)
          (hs.inv_noDangling hm6) hfrSNN hbr6
        ecall4 hs.dec_drop_ok H6 S4 Fr Δ lps f sNNRaw m6 _ hm6
          (liveFootprint_mono_on hfpS4 hfrSnn6.1.1) hfrSnn6.2.1 fun _ H7 m7 hst7 hm7 => ?_
        have hbr47 := freshOwnedH_drop_to_borrow hfpS4 (hs.inv_wf hm6) (hs.inv_noDangling hm6)
          (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrSnn6 hst7
        have hfrTnn7 := freshOwnedH_comp_borrow hfpS3 hS3sub4 hTnn4 (hs.inv_wf hm7)
          (hs.inv_noDangling hm7) hfrTNN hbr47
        ecall4 hs.dec_drop_ok H7 S3 Fr Δ lps f tNNRaw m7 _ hm7
          (liveFootprint_mono_on hfpS3 hfrTnn7.1.1) hfrTnn7.2.1 fun _ H8 m8 hst8 hm8 =>
            hclAt H8 m8 (ok, eq, err, ())
              (freshOwnedH_drop_to_borrow hfpS3 (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                (hs.inv_wf hm8) (hs.inv_noDangling hm8) hfrTnn7 hst8) hm8 fun hok heqT =>
              defeq_pullback_pair hmE (stepEq_trans hmE hstepT hstepTNN)
                (stepEq_trans hmE hstepS hstepSNN) (heq hok heqT)
      · rw [ite_eq_right hchg]
        ecall4 hs.dec_drop_ok H5 S4 Fr Δ lps f sNNRaw m5 _ hm5 hfpS45 hfrSNN.2.1
          fun _ H6 m6 hst6 hm6 => ?_
        have hbr46 := freshOwnedH_drop_to_borrow hfpS4 (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrSNN hst6
        have hfrTnn6 := freshOwnedH_comp_borrow hfpS3 hS3sub4 hTnn4 (hs.inv_wf hm6)
          (hs.inv_noDangling hm6) hfrTNN hbr46
        ecall4 hs.dec_drop_ok H6 S3 Fr Δ lps f tNNRaw m6 _ hm6
          (liveFootprint_mono_on hfpS3 hfrTnn6.1.1) hfrTnn6.2.1 fun _ H7 m7 hst7 hm7 => ?_
        have hbr37 := freshOwnedH_drop_to_borrow hfpS3 (hs.inv_wf hm6) (hs.inv_noDangling hm6)
          (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrTnn6 hst7
        have hfpS37 := liveFootprint_mono_on hfpS3 hbr37.1
        refine cCall_fullRec_fn (hbf (by omega)) hmemApp
          (rank2_isDefEqAppH hdE hpf (Nat.le_refl f) hv hm7 hfpS37 htN3 hsN3
            (liveExprIn_mono_on hbr37.1 hfpS3.1 htN3 hdtNE)
            (liveExprIn_mono_on hbr37.1 hfpS3.1 hsN3 hdsNE)
            hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpairN fun ok1 a1 err1 H8 m8 hbr8 hm8 ha1 => ?_)
        dsimp only; have hbr38 := borrowStepH_trans hbr37 hbr8
        cases ok1
        · simp only [↓reduceIte]; exact hclErr err1 H8 m8 hbr38 hm8
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases a1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine cCall_fullRec_fn (hbf (by omega)) hmemEta
              (rank11_tryEtaExpansionH hs hdI hdE hpf (Nat.le_refl f) hv hm8
                (liveFootprint_mono_on hfpS3 hbr38.1) htN3 hsN3
                (liveExprIn_mono_on hbr38.1 hfpS3.1 htN3 hdtNE)
                (liveExprIn_mono_on hbr38.1 hfpS3.1 hsN3 hdsNE)
                hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpairN
                fun ok2 e1 err2 H9 m9 hbr9 hm9 he1 => ?_)
            dsimp only; have hbr39 := borrowStepH_trans hbr38 hbr9
            cases ok2
            · simp only [↓reduceIte]; exact hclErr err2 H9 m9 hbr39 hm9
            · simp only [Bool.true_eq_false, ↓reduceIte]; cases e1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine cCall_fullRec_fn (hbf (by omega)) hmemEta
                  (rank11_tryEtaExpansionH hs hdI hdE hpf (Nat.le_refl f) hv hm9
                    (liveFootprint_mono_on hfpS3 hbr39.1) hsN3 htN3
                    (liveExprIn_mono_on hbr39.1 hfpS3.1 hsN3 hdsNE)
                    (liveExprIn_mono_on hbr39.1 hfpS3.1 htN3 hdtNE)
                    hlcSN hlcTN hcohSN hcohTN htrSN htrTN hpairN.symm
                    fun ok3 e2 err3 H10 m10 hbr10 hm10 he2 => ?_)
                dsimp only; have hbr310 := borrowStepH_trans hbr39 hbr10
                cases ok3
                · simp only [↓reduceIte]; exact hclErr err3 H10 m10 hbr310 hm10
                · simp only [Bool.true_eq_false, ↓reduceIte]; cases e2
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine cCall_fullRec_fn (hbf (by omega)) hmemES
                      (rank5_tryEtaStructH hs hdE hpf (Nat.le_refl f) hv hm10
                        (liveFootprint_mono_on hfpS3 hbr310.1) htN3 hsN3
                        (liveExprIn_mono_on hbr310.1 hfpS3.1 htN3 hdtNE)
                        (liveExprIn_mono_on hbr310.1 hfpS3.1 hsN3 hdsNE)
                        hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpairN
                        fun ok4 es1 err4 H11 m11 hbr11 hm11 hes1 => ?_)
                    dsimp only; have hbr311 := borrowStepH_trans hbr310 hbr11
                    cases ok4
                    · simp only [↓reduceIte]; exact hclErr err4 H11 m11 hbr311 hm11
                    · simp only [Bool.true_eq_false, ↓reduceIte]; cases es1
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        refine cCall_fullRec_fn (hbf (by omega)) hmemES
                          (rank5_tryEtaStructH hs hdE hpf (Nat.le_refl f) hv hm11
                            (liveFootprint_mono_on hfpS3 hbr311.1) hsN3 htN3
                            (liveExprIn_mono_on hbr311.1 hfpS3.1 hsN3 hdsNE)
                            (liveExprIn_mono_on hbr311.1 hfpS3.1 htN3 hdtNE)
                            hlcSN hlcTN hcohSN hcohTN htrSN htrTN hpairN.symm
                            fun ok5 es2 err5 H12 m12 hbr12 hm12 hes2 => ?_)
                        dsimp only; have hbr312 := borrowStepH_trans hbr311 hbr12
                        cases ok5
                        · simp only [↓reduceIte]; exact hclErr err5 H12 m12 hbr312 hm12
                        · simp only [Bool.true_eq_false, ↓reduceIte]; cases es2
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            refine cCall_fullRec_fn (hbf (by omega)) hmemStr
                              (hpf.tryStrLitExp_ok (Nat.le_refl f) hv hm12
                                (liveFootprint_mono_on hfpS3 hbr312.1) htN3 hsN3
                                (liveExprIn_mono_on hbr312.1 hfpS3.1 htN3 hdtNE)
                                (liveExprIn_mono_on hbr312.1 hfpS3.1 hsN3 hdsNE)
                                hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpairN
                                fun ok6 sl1 err6 H13 m13 hbr13 hm13 hsl1 => ?_)
                            dsimp only; have hbr313 := borrowStepH_trans hbr312 hbr13
                            cases ok6
                            · simp only [↓reduceIte]; exact hclErr err6 H13 m13 hbr313 hm13
                            · simp only [Bool.true_eq_false, ↓reduceIte]
                              by_cases hsl1ne : sl1 ≠ 2#32
                              · rw [ite_eq_left hsl1ne]
                                exact hclAt H13 m13 _ hbr313 hm13 fun _ hdec =>
                                  defeq_pullback_pair hmE hstepT hstepS
                                    (hsl1 rfl (of_decide_eq_true hdec))
                              · rw [ite_eq_right hsl1ne]
                                refine cCall_fullRec_fn (hbf (by omega)) hmemStr
                                  (hpf.tryStrLitExp_ok (Nat.le_refl f) hv hm13
                                    (liveFootprint_mono_on hfpS3 hbr313.1) hsN3 htN3
                                    (liveExprIn_mono_on hbr313.1 hfpS3.1 hsN3 hdsNE)
                                    (liveExprIn_mono_on hbr313.1 hfpS3.1 htN3 hdtNE)
                                    hlcSN hlcTN hcohSN hcohTN htrSN htrTN hpairN.symm
                                    fun ok7 sl2 err7 H14 m14 hbr14 hm14 hsl2 => ?_)
                                dsimp only; have hbr314 := borrowStepH_trans hbr313 hbr14
                                cases ok7
                                · simp only [↓reduceIte]; exact hclErr err7 H14 m14 hbr314 hm14
                                · simp only [Bool.true_eq_false, ↓reduceIte]
                                  by_cases hsl2ne : sl2 ≠ 2#32
                                  · rw [ite_eq_left hsl2ne]
                                    exact hclAt H14 m14 _ hbr314 hm14 fun _ hdec =>
                                      defeq_pullback_pair hmE hstepT hstepS
                                        (.symm (hsl2 rfl (of_decide_eq_true hdec)))
                                  · rw [ite_eq_right hsl2ne]
                                    refine cCall_fullRec_fn (hbf (by omega)) hmemUL
                                      (hpf.isDefEqUnitLike_ok (Nat.le_refl f) hv hm14
                                        (liveFootprint_mono_on hfpS3 hbr314.1) htN3 hsN3
                                        (liveExprIn_mono_on hbr314.1 hfpS3.1 htN3 hdtNE)
                                        (liveExprIn_mono_on hbr314.1 hfpS3.1 hsN3 hdsNE)
                                        hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpairN
                                        fun ok8 ul err8 H15 m15 hbr15 hm15 hul => ?_)
                                    exact hclAt H15 m15 _ (borrowStepH_trans hbr314 hbr15) hm15
                                      fun hok hu => defeq_pullback_pair hmE hstepT hstepS
                                        (hul hok hu)
                          · simp only [↓reduceIte]
                            exact hclOk H12 m12 hbr312 hm12 (.symm (hes2 rfl rfl))
                      · simp only [↓reduceIte]; exact hclOk H11 m11 hbr311 hm11 (hes1 rfl rfl)
                  · simp only [↓reduceIte]; exact hclOk H10 m10 hbr310 hm10 (.symm (he2 rfl rfl))
              · simp only [↓reduceIte]; exact hclOk H9 m9 hbr39 hm9 (he1 rfl rfl)
          · simp only [↓reduceIte]; exact hclOk H8 m8 hbr38 hm8 (ha1 rfl rfl)
    have hdsNE4 := liveExprIn_mono_on hbr4.1 hfpS3.1 hsN3 hdsNE
    rcases pair_right_typed_or_sort hpairN with ⟨Ts, hsTs⟩ | ⟨uE, u', hsEq, hsV, huL⟩
    · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
        (hpf.lkWhnfCore_ok (Nat.le_refl f) hv hm4 hfpS4 (hS3sub4 sN hsN3)
          ⟨sNE, hdsNE4, hlcSN, hcohSN, htrSN⟩ hsTs fun sNNRaw H5 m5 hbr5 hm5 hsNN => ?_)
      refine fullAdoptTcResH hs hfpS4 hbr5 hm5 (fun h0 => (hsNN h0).1)
        (fun ec H' m' hbr' hm' => by
          have hfrTnn' := freshOwnedH_comp_borrow hfpS3 hS3sub4 hTnn4 (hs.inv_wf hm')
            (hs.inv_noDangling hm') hfrTNN hbr'
          ecall4 hs.dec_drop_ok H' S3 Fr Δ lps f tNNRaw m' _ hm'
            (liveFootprint_mono_on hfpS3 hfrTnn'.1.1) hfrTnn'.2.1 fun _ H6 m6 hst6 hm6 =>
              hclErr ec H6 m6 (freshOwnedH_drop_to_borrow hfpS3 (hs.inv_wf hm')
                (hs.inv_noDangling hm') (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrTnn' hst6) hm6)
        (fun hs0 => by
          obtain ⟨hfrSNN, sNN', ⟨sNNE, hdsNNE, hlcSNN, hcohSNN, htrSNN⟩, hdeqSNN⟩ := hsNN hs0
          exact hcontS sNNRaw H5 m5 hbr5 hm5 hfrSNN sNNE sNN' hdsNNE hlcSNN hcohSNN htrSNN
            (Or.inr ⟨Ts, hdeqSNN⟩))
    · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
        (rank2_lkWhnfCore_sortH hs hm4 hfpS4 (hS3sub4 sN hsN3) (hsEq ▸ hdsNE4)
          fun sNNRaw H5 m5 hbr5 hm5 hsNN => ?_)
      refine fullAdoptTcResH hs hfpS4 hbr5 hm5 (fun h0 => (hsNN h0).1)
        (fun ec H' m' hbr' hm' => by
          have hfrTnn' := freshOwnedH_comp_borrow hfpS3 hS3sub4 hTnn4 (hs.inv_wf hm')
            (hs.inv_noDangling hm') hfrTNN hbr'
          ecall4 hs.dec_drop_ok H' S3 Fr Δ lps f tNNRaw m' _ hm'
            (liveFootprint_mono_on hfpS3 hfrTnn'.1.1) hfrTnn'.2.1 fun _ H6 m6 hst6 hm6 =>
              hclErr ec H6 m6 (freshOwnedH_drop_to_borrow hfpS3 (hs.inv_wf hm')
                (hs.inv_noDangling hm') (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrTnn' hst6) hm6)
        (fun hs0 => by
          obtain ⟨hfrSNN, hdsNNE⟩ := hsNN hs0
          exact hcontS sNNRaw H5 m5 hbr5 hm5 hfrSNN (.sort uE) (.sort u') hdsNNE
            (lkExprLC_sort _) (trExprCohSub_of_noProj trivial) (.sort huL)
            (Or.inl ⟨hsEq.symm, hsV⟩))
  dsimp only [leanTcDefEqCoreFallbacks]
  rcases pair_left_typed_or_sort hpairN with ⟨Tt, htTt⟩ | ⟨uE, u', htEq, htV, huL⟩
  · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
      (hpf.lkWhnfCore_ok (Nat.le_refl f) hv hm hfpS3 htN3 ⟨tNE, hdtNE, hlcTN, hcohTN, htrTN⟩ htTt
        fun tNNRaw H4 m4 hbr4 hm4 htNN => ?_)
    refine fullAdoptTcResH hs hfpS3 hbr4 hm4 (fun h0 => (htNN h0).1) hclErr fun ht0 => ?_
    obtain ⟨hfrTNN, tNN', ⟨tNNE, hdtNNE, hlcTNN, hcohTNN, htrTNN⟩, hdeqTNN⟩ := htNN ht0
    exact hstep2 tNNRaw H4 m4 hbr4 hm4 hfrTNN tNNE tNN' hdtNNE hlcTNN hcohTNN htrTNN
      (Or.inr ⟨Tt, hdeqTNN⟩)
  · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
      (rank2_lkWhnfCore_sortH hs hm hfpS3 htN3 (htEq ▸ hdtNE) fun tNNRaw H4 m4 hbr4 hm4 htNN => ?_)
    refine fullAdoptTcResH hs hfpS3 hbr4 hm4 (fun h0 => (htNN h0).1) hclErr fun ht0 => ?_
    obtain ⟨hfrTNN, hdtNNE⟩ := htNN ht0
    exact hstep2 tNNRaw H4 m4 hbr4 hm4 hfrTNN (.sort uE) (.sort u') hdtNNE (lkExprLC_sort _)
      (trExprCohSub_of_noProj trivial) (.sort huL) (Or.inl ⟨htEq.symm, htV⟩)

private theorem defEqCoreAfterDeltaH_ok
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext f}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hpf : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext f)
    {H0 H1 H2 H3 S Fr Δ lps tN0 sN0 tN sN tE sE tNE sNE t' s' tN' sN' A Q m}
    (hv : okV lps) (hfp0 : LiveFootprint H0 S)
    (hfrT0 : FreshOwnedH H0 H1 S tN0)
    (hfrS0 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = tN0)) sN0)
    (hc : ConsumingStep2H S H2 H3 tN0 sN0 tN sN 0#32)
    (hm : invH H3 Fr Δ lps f m)
    (hdtNE : LiveExprIn H3 tN tNE) (hdsNE : LiveExprIn H3 sN sNE)
    (hlcTN : lkExprLC tNE) (hlcSN : lkExprLC sNE)
    (hcohTN : TrExprCohSub InBound bud env oc lkenv lps v Δ tNE)
    (hcohSN : TrExprCohSub InBound bud env oc lkenv lps v Δ sNE)
    (htrTN : TrExprS env lkenv lps Δ tNE tN') (htrSN : TrExprS env lkenv lps Δ sNE sN')
    (hpair0 : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hstepT : (tNE = tE ∧ t' = tN') ∨
      ∃ Tt, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' tN' Tt)
    (hstepS : (sNE = sE ∧ s' = sN') ∨
      ∃ Ts, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx s' sN' Ts)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps (f + 1) m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q m := by
  have hpairN := pair_after_step hmE hpair0 hstepT hstepS
  have hSsubA : ∀ p, S p → HeapReach H1 (fun q => S q ∨ q = tN0) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfp3 : LiveFootprint H3 S :=
    liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hfrT0.1.1
      (LkHeapLeOn.trans (LkHeapLeOn.anti hSsubA hfrS0.1.1) hc.1))
  let S3 := HeapReach H3 (fun p => S p ∨ p = tN ∨ p = sN)
  have hfpS3 : LiveFootprint H3 S3 :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => by
      rcases hp with hpS | rfl | rfl
      · exact hfp3.2 p hpS
      · exact liveExprIn_liveObjAtH hdtNE
      · exact liveExprIn_liveObjAtH hdsNE
  have hSsub3 : ∀ p, S p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have htN3 : S3 tN := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hsN3 : S3 sN := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hbf5 : kBudget M f 5 0 ≤ kBudget M (f + 1) 0 0 - 1 :=
    kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
  have hmemProj : lean__tc_lazy_delta_proj_reduction ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hclAt : ∀ H' m' res, BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        res m' := fun H' m' res hbr' hm' hres => by
    have hc' : ConsumingStep2H S H2 H' tN0 sN0 tN sN 0#32 :=
      consumingStep2H_trans hc (consumingStep2H_of_borrow hSsub3 htN3 hsN3 hbr')
    exact defEqCoreCleanH_ok hs hfp0 hfrT0 hfrS0 hc'
      (liveExprIn_liveObjAtH (liveExprIn_mono_on hbr'.1 hfpS3.1 hsN3 hdsNE)) hm' hres hQ
  have hclErr : ∀ ec H' m', BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (false, false, ec, ()) m' :=
    fun ec H' m' hbr' hm' => hclAt H' m' _ hbr' hm' fun hc => by cases hc
  have hclOk : ∀ H' m', BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (true, true, 0#32, ()) m' := fun H' m' hbr' hm' hNS =>
    hclAt H' m' _ hbr' hm' fun _ _ => defeq_pullback_pair hmE hstepT hstepS hNS
  have hfb : ∀ H' m', BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m' →
      leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
        rt tc tN sN Q m' := fun H' m' hbr' hm' =>
    defEqCoreFallbacksH_ok hmE hs hdI hdE hpf hv hfp0 hfrT0 hfrS0
      (consumingStep2H_trans hc (consumingStep2H_of_borrow (err := 0#32) hSsub3 htN3 hsN3 hbr')) hm'
      (liveExprIn_mono_on hbr'.1 hfpS3.1 htN3 hdtNE)
      (liveExprIn_mono_on hbr'.1 hfpS3.1 hsN3 hdsNE)
      hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpair0 hstepT hstepS hQ
  dsimp only [leanTcDefEqCoreAfterDelta]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H3 Fr Δ lps f m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  let Γp := lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)
  let chkProjB (m1 : Mem 64) : Prop :=
    cTag Γp tN (fun tt m2 =>
      if tt ≠ 11#32 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m2
      else cTag Γp sN (fun ts m3 =>
        if ts ≠ 11#32 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m3
        else cGet Γp tN 0#32 (fun tn => cGet Γp sN 0#32 (fun sn =>
          mNameEq Γp pool tn sn (fun neq m4 =>
            if neq = false then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m4
            else cGet Γp tN 1#32 (fun ti => cGet Γp sN 1#32 (fun si =>
              cCall1 Γp "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
                if ib = 0#64 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m5
                else cGet Γp tN 2#32 (fun te => cGet Γp sN 2#32 (fun se =>
                  cGet Γp tN 0#32 (fun sn2 => cGet Γp tN 1#32 (fun ti2 =>
                  cCall Γp "lean__tc_lazy_delta_proj_reduction" t6 tExpB
                    (rt, tc, te, se, sn2, ti2, ()) (fun (ok, pr, err, ()) m6 =>
                      if ok = false then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err, ()) m6
                      else if pr = true then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m6
                      else leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m6))))) m5))) m4))) m3) m2) m1
  have hchkProj : ∀ H' m1, BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m1 → chkProjB m1 :=
    fun H' m1 hbr' hm1 => by
    dsimp only [chkProjB, Γp]
    have hdt' := liveExprIn_mono_on hbr'.1 hfpS3.1 htN3 hdtNE
    have hds' := liveExprIn_mono_on hbr'.1 hfpS3.1 hsN3 hdsNE
    have hfpS3' := liveFootprint_mono_on hfpS3 hbr'.1
    ecall4 hs.tag_ok H' Fr Δ lps f tN tNE m1 _ hm1 hdt'
      fun tt m2 hm2 _ _ _ _ _ _ ht11 _ _ _ _ => ?_; dsimp only
    by_cases htt : tt ≠ 11#32
    · rw [ite_eq_left htt]; exact hfb H' m2 hbr' hm2
    · rw [ite_eq_right htt]
      obtain ⟨sn1, i1, teE, htPEq⟩ := ht11 (Decidable.of_not_not htt)
      ecall4 hs.tag_ok H' Fr Δ lps f sN sNE m2 _ hm2 hds'
        fun ts m3 hm3 _ _ _ _ _ _ hs11 _ _ _ _ => ?_; dsimp only
      by_cases hts : ts ≠ 11#32
      · rw [ite_eq_left hts]; exact hfb H' m3 hbr' hm3
      · rw [ite_eq_right hts]
        obtain ⟨sn2, i2, seE, hsPEq⟩ := hs11 (Decidable.of_not_not hts)
        obtain ⟨Ta, Tb, htTa, hsTb, hcast⟩ := pair_both_typed_of_ne_sort hmE hpairN
          (fun _ hc => by rw [htPEq] at hc; cases hc) (fun _ hc => by rw [hsPEq] at hc; cases hc)
        refine hdE.proj_match_after_delta_ok (extSub_stepPrev Γext _) hm3 hfpS3' htN3 hsN3
          (htPEq ▸ hdt') (hsPEq ▸ hds')
          (fun H4 m4 hbr4 hm4 => hfb H4 m4 (borrowStepH_trans hbr' hbr4) hm4)
          fun te se sn2P ti2P H4 m4 hbr4 hm4 hSte hSse hSsn hSidx hdte hdse hsnP htiP hsn hi => ?_
        subst hsn; subst hi
        have hbr04 := borrowStepH_trans hbr' hbr4
        have hlcTe : lkExprLC teE := by rw [htPEq] at hlcTN; exact hlcTN
        have hlcSe : lkExprLC seE := by rw [hsPEq] at hlcSN; exact hlcSN
        have hcohTe : TrExprCohSub InBound bud env oc lkenv lps v Δ teE := by
          rw [htPEq] at hcohTN; exact hcohTN.2
        have hcohSe : TrExprCohSub InBound bud env oc lkenv lps v Δ seE := by
          rw [hsPEq] at hcohSN; exact hcohSN.2
        refine cCall_fullRec_fn hbf5 hmemProj
          (rank5_lazyDeltaProjH hmE hs hdI hdE hpf (Nat.le_refl f) hv hm4
            (liveFootprint_mono_on hfpS3 hbr04.1) hSte hSse hSsn hSidx hdte hdse hlcTe hlcSe
            hcohTe hcohSe hsnP htiP (htPEq ▸ htrTN) (hsPEq ▸ htrSN) htTa hsTb
            fun ok pr err H5 m5 hbr5 hm5 hpr => ?_); dsimp only
        have hbr05 := borrowStepH_trans hbr04 hbr5
        cases ok
        · simp only [↓reduceIte]; exact hclErr err H5 m5 hbr05 hm5
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases pr
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfb H5 m5 hbr05 hm5
          · simp only [↓reduceIte]; exact hclOk H5 m5 hbr05 hm5 (hcast (hpr rfl rfl))
  let chkFvarB (m1 : Mem 64) : Prop :=
    cTag Γp tN (fun tt m2 =>
      if tt ≠ 1#32 then chkProjB m2
      else cTag Γp sN (fun ts m3 =>
        if ts ≠ 1#32 then chkProjB m3
        else cGet Γp tN 0#32 (fun tn => cGet Γp sN 0#32 (fun sn =>
          mNameEq Γp pool tn sn (fun neq m4 =>
            if neq = true then leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m4
            else chkProjB m4))) m3) m2) m1
  have hchkFvar : ∀ H' m1, BorrowStepH S3 H3 H' → invH H' Fr Δ lps f m1 → chkFvarB m1 :=
    fun H' m1 hbr' hm1 => by
    dsimp only [chkFvarB, Γp]
    have hdt' := liveExprIn_mono_on hbr'.1 hfpS3.1 htN3 hdtNE
    have hds' := liveExprIn_mono_on hbr'.1 hfpS3.1 hsN3 hdsNE
    have hfpS3' := liveFootprint_mono_on hfpS3 hbr'.1
    ecall4 hs.tag_ok H' Fr Δ lps f tN tNE m1 _ hm1 hdt'
      fun tt m2 hm2 _ _ _ _ _ _ _ _ ht1 _ _ => ?_; dsimp only
    by_cases htt : tt ≠ 1#32
    · rw [ite_eq_left htt]; exact hchkProj H' m2 hbr' hm2
    · rw [ite_eq_right htt]
      obtain ⟨id1, htFEq⟩ := ht1 (Decidable.of_not_not htt)
      ecall4 hs.tag_ok H' Fr Δ lps f sN sNE m2 _ hm2 hds'
        fun ts m3 hm3 _ _ _ _ _ _ _ _ hs1 _ _ => ?_; dsimp only
      by_cases hts : ts ≠ 1#32
      · rw [ite_eq_left hts]; exact hchkProj H' m3 hbr' hm3
      · rw [ite_eq_right hts]
        obtain ⟨id2, hsFEq⟩ := hs1 (Decidable.of_not_not hts)
        obtain ⟨Ta, _, htTa, _, hcast⟩ := pair_both_typed_of_ne_sort hmE hpairN
          (fun _ hc => by rw [htFEq] at hc; cases hc) (fun _ hc => by rw [hsFEq] at hc; cases hc)
        exact hdE.fvar_after_delta_ok (extSub_stepPrev Γext _) hv hm3 hfpS3'
          (htFEq ▸ hdt') (hsFEq ▸ hds') (htFEq ▸ htrTN) (hsFEq ▸ htrSN) htTa
          (fun H4 m4 hbr4 hm4 => hchkProj H4 m4 (borrowStepH_trans hbr' hbr4) hm4)
          (fun H4 m4 hbr4 hm4 hdeq => hclOk H4 m4 (borrowStepH_trans hbr' hbr4) hm4 (hcast hdeq))
  ecall4 hs.tag_ok H3 Fr Δ lps f tN tNE m _ hm hdtNE
    fun tt m1 hm1 _ _ _ _ _ _ _ ht4 _ _ _ => ?_; dsimp only
  by_cases htt : tt ≠ 4#32
  · rw [ite_eq_left htt]; exact hchkFvar H3 m1 (borrowStepH_refl_4 S3 H3) hm1
  · rw [ite_eq_right htt]
    obtain ⟨n1, l1, htCEq⟩ := ht4 (Decidable.of_not_not htt)
    ecall4 hs.tag_ok H3 Fr Δ lps f sN sNE m1 _ hm1 hdsNE
      fun ts m2 hm2 _ _ _ _ _ _ _ hs4 _ _ _ => ?_; dsimp only
    by_cases hts : ts ≠ 4#32
    · rw [ite_eq_left hts]; exact hchkFvar H3 m2 (borrowStepH_refl_4 S3 H3) hm2
    · rw [ite_eq_right hts]
      obtain ⟨n2, l2, hsCEq⟩ := hs4 (Decidable.of_not_not hts)
      obtain ⟨Ta, Tb, htTa, hsTb, hcast⟩ := pair_both_typed_of_ne_sort hmE hpairN
        (fun _ hc => by rw [htCEq] at hc; cases hc) (fun _ hc => by rw [hsCEq] at hc; cases hc)
      exact hdE.const_after_delta_ok (extSub_stepPrev Γext _) hv hm2 hfpS3
        (htCEq ▸ hdtNE) (hsCEq ▸ hdsNE) (htCEq ▸ htrTN) (hsCEq ▸ htrSN) htTa ⟨Tb, hsTb⟩
        hclErr hchkFvar hfb (fun H4 m4 hbr4 hm4 hdeq => hclOk H4 m4 hbr4 hm4 (hcast hdeq))

private theorem defEqCoreAfterBoolH_ok
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext f}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hpf : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext f)
    {H0 S Fr Δ lps t s tE sE t' s' A Q m} (hv : okV lps)
    (hm : invH H0 Fr Δ lps f m) (hfp : LiveFootprint H0 S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H0 t tE) (hdsE : LiveExprIn H0 s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps (f + 1) m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc t s Q m := by
  have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M f rk' 0 ≤ kBudget M (f + 1) 0 0 - 1 := fun {rk'} hrk =>
    kBudget_sub1_fuel (Nat.lt_succ_self f) hrk (Nat.zero_le M)
  have hmemPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemLD : lean__tc_lazy_delta_reduction ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist4)
  have hexit : ∀ ok eq err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps f m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      scopedRecDepthExit tc (fun m'' => Q (ok, eq, err, ()) m'') m' :=
    fun ok eq err H' m' hbr' hm' hr => fullRecDepthExitH hs hm' fun m'' hm'' =>
      hQ ok eq err H' m'' hbr' (hs.inv_mono (Nat.le_succ f) hm'') hr
  dsimp only [leanTcDefEqCoreAfterBool]
  refine cCall_fullRec_fn (hbf (by omega)) hmemPI
    (hpf.isDefEqProofIrrel_ok (Nat.le_refl f) hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS
      htrT htrS hpair fun ok piR err H1 m1 hbr1 hm1 hpi => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]; exact hexit false false err H1 m1 hbr1 hm1 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hpi2 : piR ≠ 2#32
    · rw [ite_eq_left hpi2]
      exact hexit true (decide (piR = 1#32)) 0#32 H1 m1 hbr1 hm1 fun _ hdec =>
        hpi rfl (of_decide_eq_true hdec)
    · rw [ite_eq_right hpi2]
      have hfp1 := liveFootprint_mono_on hfp hbr1.1
      have hdtE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSt hdtE
      have hdsE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSs hdsE
      have hafterT : ∀ tN0Raw H2 m2, BorrowStepH S H0 H2 → invH H2 Fr Δ lps f m2 →
          FreshOwnedH H0 H2 S tN0Raw →
          ∀ tN0E tN0', LiveExprIn H2 tN0Raw tN0E → lkExprLC tN0E →
            TrExprCohSub InBound bud env oc lkenv lps v Δ tN0E →
            TrExprS env lkenv lps Δ tN0E tN0' →
            ((tN0E = tE ∧ t' = tN0') ∨
              ∃ Tt, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' tN0' Tt) →
          cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) "lk_tc_whnf_core" t2ii i64
            (tc, s, 0#32, 1#32, ()) (fun sN0Raw =>
              mAdoptTcRes (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc sN0Raw
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                  (scopedRecDepthExit tc (fun m' => Q (false, false, ec, ()) m')))
                (fun sN0 =>
                  let doDelta (m4 : Mem 64) : Prop :=
                    cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                      "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0Raw, sN0, ())
                      (fun (tN, sN, dSt, dErr, ()) m5 =>
                        cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 4 (fun m6 =>
                          if dErr ≠ 0#32 then
                            leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                              rt tc tN sN Q (false, false, dErr, ()) m6
                          else if dSt ≠ 2#32 then
                            leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                              rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m6
                          else leanTcDefEqCoreAfterDelta
                            (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                            rt tc tN sN Q m6) m5) m4
                  fun m3 =>
                    if tN0Raw ≠ t ∨ sN0 ≠ s then
                      cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, tN0Raw, sN0, ())
                        (fun (okQ, qr, errQ, ()) m4 =>
                          if okQ = false then
                            cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                              (cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt sN0
                                (cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 2
                                  (scopedRecDepthExit tc
                                    (fun m' => Q (false, false, errQ, ()) m'))))
                              m4
                          else if qr ≠ 2#32 then
                            cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                              (cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt sN0
                                (cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 2
                                  (scopedRecDepthExit tc
                                    (fun m' => Q (true, decide (qr = 1#32), 0#32, ()) m')))) m4
                          else doDelta m4) m3
                    else doDelta m3)) m2 :=
        fun tN0Raw H2 m2 hbr02 hm2 hfrT0 tN0E tN0' hdtN0E hlcT0 hcohT0 htrT0 hstepT0 => by
        have hfp2 := liveFootprint_mono_on hfp hbr02.1
        let S1 := HeapReach H2 (fun p => S p ∨ p = tN0Raw)
        have hfpS1 : LiveFootprint H2 S1 :=
          liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdtN0E)
        have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hT01 : S1 tN0Raw := TwoZoneReach.root (Or.inr rfl)
        have hafterS : ∀ sN0Raw H3 m3, BorrowStepH S1 H2 H3 → invH H3 Fr Δ lps f m3 →
            FreshOwnedH H2 H3 S1 sN0Raw →
            ∀ sN0E sN0', LiveExprIn H3 sN0Raw sN0E → lkExprLC sN0E →
              TrExprCohSub InBound bud env oc lkenv lps v Δ sN0E →
              TrExprS env lkenv lps Δ sN0E sN0' →
              ((sN0E = sE ∧ s' = sN0') ∨
                ∃ Ts, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx s' sN0' Ts) →
            let doDelta (m4 : Mem 64) : Prop :=
              cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0Raw, sN0Raw, ())
                (fun (tN, sN, dSt, dErr, ()) m5 =>
                  cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 4 (fun m6 =>
                    if dErr ≠ 0#32 then
                      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        rt tc tN sN Q (false, false, dErr, ()) m6
                    else if dSt ≠ 2#32 then
                      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m6
                    else leanTcDefEqCoreAfterDelta
                      (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q m6) m5) m4
            (if tN0Raw ≠ t ∨ sN0Raw ≠ s then
              cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, tN0Raw, sN0Raw, ())
                (fun (okQ, qr, errQ, ()) m4 =>
                  if okQ = false then
                    cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                      (cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt sN0Raw
                        (cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 2
                          (scopedRecDepthExit tc (fun m' => Q (false, false, errQ, ()) m')))) m4
                  else if qr ≠ 2#32 then
                    cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                      (cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt sN0Raw
                        (cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 2
                          (scopedRecDepthExit tc
                            (fun m' => Q (true, decide (qr = 1#32), 0#32, ()) m')))) m4
                  else doDelta m4) m3
            else doDelta m3) :=
          fun sN0Raw H3 m3 hbr3 hm3 hfrS0 sN0E sN0' hdsN0E hlcS0 hcohS0 htrS0 hstepS0 => by
          have hpair0N := pair_after_step hmE hpair hstepT0 hstepS0
          have hfpS13 := liveFootprint_mono_on hfpS1 hbr3.1
          let S2 := HeapReach H3 (fun p => S1 p ∨ p = sN0Raw)
          have hfpS2 : LiveFootprint H3 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
              hp.elim (hfpS13.2 p) (· ▸ liveExprIn_liveObjAtH hdsN0E)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSsub2 : ∀ p, S p → S2 p := fun p hp => hS1sub2 p (hSsub1 p hp)
          have hT02 : S2 tN0Raw := hS1sub2 tN0Raw hT01
          have hS02 : S2 sN0Raw := TwoZoneReach.root (Or.inr rfl)
          have hdtN03 := liveExprIn_mono_on hbr3.1 hfpS1.1 hT01 hdtN0E
          have hdoDelta : ∀ H4 m4, BorrowStepH S2 H3 H4 → invH H4 Fr Δ lps f m4 →
              cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0Raw, sN0Raw, ())
                (fun (tN, sN, dSt, dErr, ()) m5 =>
                  cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 4 (fun m6 =>
                    if dErr ≠ 0#32 then
                      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        rt tc tN sN Q (false, false, dErr, ()) m6
                    else if dSt ≠ 2#32 then
                      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m6
                    else leanTcDefEqCoreAfterDelta
                      (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q m6)
                    m5) m4 :=
            fun H4 m4 hbr4 hm4 => by
            have hc34 : ConsumingStep2H S H3 H4 tN0Raw sN0Raw tN0Raw sN0Raw 0#32 :=
              consumingStep2H_of_borrow hSsub2 hT02 hS02 hbr4
            have ⟨hab4, hba4Fn⟩ := handlesSafe2_of_fresh2_consuming hfp hfrT0 hfrS0 hc34
            have hfp4 := liveFootprint_mono_on hfp (LkHeapLeOn.trans hfrT0.1.1
              (LkHeapLeOn.trans (LkHeapLeOn.anti hSsub1 hfrS0.1.1) hc34.1))
            refine cCall_fullRec_fn (hbf (by omega)) hmemLD
              (rank6_lazyDeltaReductionH hmE hs hdI hdE hpf (Nat.le_refl f) hv hm4 hfp4
                (liveExprIn_mono_on hbr4.1 hfpS2.1 hT02 hdtN03)
                (liveExprIn_mono_on hbr4.1 hfpS2.1 hS02 hdsN0E)
                hlcT0 hlcS0 hcohT0 hcohS0 htrT0 htrS0 hpair0N hab4 (hba4Fn rfl)
                fun tN sN dSt dErr H5 m5 hc45 hm5 hlb5 hld => ?_)
            have hc35 := consumingStep2H_trans hc34 hc45
            refine fullDec1NH hs 4 hm5 fun m6 hm6 => ?_
            by_cases herr : dErr ≠ 0#32
            · rw [ite_eq_left herr]
              exact defEqCoreCleanH_ok hs hfp hfrT0 hfrS0 hc35 hlb5 hm6 (fun hc => by cases hc) hQ
            · rw [ite_eq_right herr]
              have herr0 : dErr = 0#32 := Decidable.of_not_not herr
              obtain ⟨hEq1, hDef2⟩ := hld herr0
              by_cases hd2 : dSt ≠ 2#32
              · rw [ite_eq_left hd2]
                exact defEqCoreCleanH_ok hs hfp hfrT0 hfrS0 (herr0 ▸ hc35) hlb5 hm6
                  (fun _ hdec => defeq_pullback_pair hmE hstepT0 hstepS0
                    (hEq1 (of_decide_eq_true hdec))) hQ
              · rw [ite_eq_right hd2]
                obtain ⟨tNE, sNE, tN', sN', hdtN, hdsN, hlcTN, hlcSN, hcohTN, hcohSN, htrTN,
                  htrSN, hAs, hBs⟩ := hDef2 (Decidable.of_not_not hd2)
                exact defEqCoreAfterDeltaH_ok hmE hs hdI hdE hpf hv hfp hfrT0 hfrS0
                  (herr0 ▸ hc35) hm6 hdtN hdsN hlcTN hlcSN hcohTN hcohSN htrTN htrSN hpair
                  (stepEq_trans hmE hstepT0 hAs) (stepEq_trans hmE hstepS0 hBs) hQ
          by_cases hchg : tN0Raw ≠ t ∨ sN0Raw ≠ s
          · rw [ite_eq_left hchg]
            refine cCall_fullRec_fn (hbf (by omega)) hmemQ
              (rank3_quickIsDefEqH hmE hs hdE hpf (Nat.le_refl f) hv hm3 hfpS2 hT02 hS02
                hdtN03 hdsN0E hlcT0 hlcS0 hcohT0 hcohS0 htrT0 htrS0 hpair0N
                fun okQ qr errQ H4 m4 hbr4 hm4 hqr => ?_); dsimp only
            have hdropBoth : ∀ okR eqR errR,
                (okR = true → eqR = true →
                  IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
                cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tN0Raw
                  (cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt sN0Raw
                    (cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 2
                      (scopedRecDepthExit tc (fun m' => Q (okR, eqR, errR, ()) m')))) m4 :=
              fun okR eqR errR hres => by
              have hc34 : ConsumingStep2H S H3 H4 tN0Raw sN0Raw tN0Raw sN0Raw 0#32 :=
                consumingStep2H_of_borrow hSsub2 hT02 hS02 hbr4
              have hSafe4 := (handlesSafe2_of_fresh2_consuming hfp hfrT0 hfrS0 hc34).1
              have hfp4 := liveFootprint_mono_on hfp (LkHeapLeOn.trans hfrT0.1.1
                (LkHeapLeOn.trans (LkHeapLeOn.anti hSsub1 hfrS0.1.1) hc34.1))
              have hlb4 : LkLiveObjAtH H4 sN0Raw :=
                liveExprIn_liveObjAtH (liveExprIn_mono_on hbr4.1 hfpS2.1 hS02 hdsN0E)
              refine fullDropHandleH hs hm4 hfp4
                (fun z hz => by simp at hz; subst hz; exact hlb4) hSafe4
                fun H5 m5 hd1 hm5 hSafe5 => ?_
              have hsubSb1 : ∀ q, HeapReach H4 (fun p => S p ∨ p = sN0Raw) q →
                  HeapReach H4 (fun p => S p ∨ ∃ z ∈ [sN0Raw], p = z) q := by
                intro q hq; induction hq with
                | root hr =>
                  exact TwoZoneReach.root
                    (hr.elim Or.inl fun h => Or.inr ⟨sN0Raw, List.mem_cons_self, h⟩)
                | step _ hc' ih => exact TwoZoneReach.step ih hc'
              have hd1' : LkDecStep (HeapReach H4 (fun p => S p ∨ p = sN0Raw)) tN0Raw H4 H5 :=
                lkDecStep_anti_base_4 hsubSb1 hd1
              have hfp5 := liveFootprint_mono_on hfp4
                (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd1'.1)
              refine fullDropHandleH (hs0 := []) hs hm5 hfp5 (fun _ h => nomatch h) hSafe5
                fun H6 m6 hd2 hm6 _ => ?_
              have hd2' : LkDecStep S sN0Raw H5 H6 :=
                lkDecStep_anti_base_4 (fun _ hp => TwoZoneReach.root (Or.inl hp)) hd2
              have hbr06 := consumingStep2H_drop2_to_borrow hfp (hs.inv_wf hm4)
                (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrT0 hfrS0 hc34 hd1' hd2'
              exact fullDec1NH hs 2 hm6 fun m7 hm7 => hexit okR eqR errR H6 m7 hbr06 hm7 hres
            cases okQ
            · simp only [↓reduceIte]; exact hdropBoth false false errQ fun hc => by cases hc
            · simp only [Bool.true_eq_false, ↓reduceIte]
              by_cases hq2 : qr ≠ 2#32
              · rw [ite_eq_left hq2]
                exact hdropBoth true (decide (qr = 1#32)) 0#32 fun _ hdec =>
                  defeq_pullback_pair hmE hstepT0 hstepS0 (hqr rfl (of_decide_eq_true hdec))
              · rw [ite_eq_right hq2]; exact hdoDelta H4 m4 hbr4 hm4
          · rw [ite_eq_right hchg]; exact hdoDelta H3 m3 (borrowStepH_refl_4 S2 H3) hm3
        have hdsE2 := liveExprIn_mono_on hbr02.1 hfp.1 hSs hdsE
        rcases pair_right_typed_or_sort hpair with ⟨Ts, hsTs⟩ | ⟨uE, u', hsEq, hsV, huL⟩
        · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
            (hpf.lkWhnfCore_ok (Nat.le_refl f) hv hm2 hfpS1 (hSsub1 s hSs)
              ⟨sE, hdsE2, hlcS, hcohS, htrS⟩ hsTs fun sN0Raw H3 m3 hbr3 hm3 hsN0 => ?_)
          refine fullAdoptTcResH hs hfpS1 hbr3 hm3 (fun h0 => (hsN0 h0).1)
            (fun ec H' m' hbr' hm' => by
              have hfrT0' := freshOwnedH_comp_borrow hfp hSsub1 hT01 (hs.inv_wf hm')
                (hs.inv_noDangling hm') hfrT0 hbr'
              ecall4 hs.dec_drop_ok H' S Fr Δ lps f tN0Raw m' _ hm'
                (liveFootprint_mono_on hfp hfrT0'.1.1) hfrT0'.2.1 fun _ H4 m4 hst4 hm4 =>
                  hexit false false ec H4 m4 (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm')
                    (hs.inv_noDangling hm') (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT0' hst4)
                    hm4 fun hc => by cases hc)
            (fun hs0 => by
              obtain ⟨hfrS0, sN0', ⟨sN0E, hdsN0E, hlcS0, hcohS0, htrS0⟩, hdeqS0⟩ := hsN0 hs0
              exact hafterS sN0Raw H3 m3 hbr3 hm3 hfrS0 sN0E sN0' hdsN0E hlcS0 hcohS0 htrS0
                (Or.inr ⟨Ts, hdeqS0⟩))
        · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
            (rank2_lkWhnfCore_sortH hs hm2 hfpS1 (hSsub1 s hSs) (hsEq ▸ hdsE2)
              fun sN0Raw H3 m3 hbr3 hm3 hsN0 => ?_)
          refine fullAdoptTcResH hs hfpS1 hbr3 hm3 (fun h0 => (hsN0 h0).1)
            (fun ec H' m' hbr' hm' => by
              have hfrT0' := freshOwnedH_comp_borrow hfp hSsub1 hT01 (hs.inv_wf hm')
                (hs.inv_noDangling hm') hfrT0 hbr'
              ecall4 hs.dec_drop_ok H' S Fr Δ lps f tN0Raw m' _ hm'
                (liveFootprint_mono_on hfp hfrT0'.1.1) hfrT0'.2.1 fun _ H4 m4 hst4 hm4 =>
                  hexit false false ec H4 m4 (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm')
                    (hs.inv_noDangling hm') (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT0' hst4)
                    hm4 fun hc => by cases hc)
            (fun hs0 => by
              obtain ⟨hfrS0, hdsN0E⟩ := hsN0 hs0
              exact hafterS sN0Raw H3 m3 hbr3 hm3 hfrS0 (.sort uE) (.sort u') hdsN0E
                (lkExprLC_sort _) (trExprCohSub_of_noProj trivial) (.sort huL)
                (Or.inl ⟨hsEq.symm, hsV⟩))
      rcases pair_left_typed_or_sort hpair with ⟨Tt, htTt⟩ | ⟨uE, u', htEq, htV, huL⟩
      · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
          (hpf.lkWhnfCore_ok (Nat.le_refl f) hv hm1 hfp1 hSt ⟨tE, hdtE1, hlcT, hcohT, htrT⟩ htTt
            fun tN0Raw H2 m2 hbr2 hm2 htN0 => ?_)
        have hbr02 := borrowStepH_trans hbr1 hbr2
        refine fullAdoptTcResH hs hfp1 hbr2 hm2 (fun h0 => (htN0 h0).1)
          (fun ec H' m' hbr' hm' => hexit false false ec H' m' (borrowStepH_trans hbr1 hbr') hm'
            fun hc => by cases hc)
          (fun ht0 => by
            obtain ⟨hfrT0, tN0', ⟨tN0E, hdtN0E, hlcT0, hcohT0, htrT0⟩, hdeqT0⟩ := htN0 ht0
            exact hafterT tN0Raw H2 m2 hbr02 hm2 (freshOwnedH_borrow_pre hbr1 hfrT0) tN0E tN0'
              hdtN0E hlcT0 hcohT0 htrT0 (Or.inr ⟨Tt, hdeqT0⟩))
      · refine cCall_fullRec_fn (hbf (by omega)) hmemWC
          (rank2_lkWhnfCore_sortH hs hm1 hfp1 hSt (htEq ▸ hdtE1)
            fun tN0Raw H2 m2 hbr2 hm2 htN0 => ?_)
        have hbr02 := borrowStepH_trans hbr1 hbr2
        refine fullAdoptTcResH hs hfp1 hbr2 hm2 (fun h0 => (htN0 h0).1)
          (fun ec H' m' hbr' hm' => hexit false false ec H' m' (borrowStepH_trans hbr1 hbr') hm'
            fun hc => by cases hc)
          (fun ht0 => by
            obtain ⟨hfrT0, hdtN0E⟩ := htN0 ht0
            exact hafterT tN0Raw H2 m2 hbr02 hm2 (freshOwnedH_borrow_pre hbr1 hfrT0) (.sort uE)
              (.sort u') hdtN0E (lkExprLC_sort _) (trExprCohSub_of_noProj trivial) (.sort huL)
              (Or.inl ⟨htEq.symm, htV⟩))

/-- **Rank-0 `fuelCut` Step Proof #4 (`lean__tc_is_def_eq_core`):**
- At `k = 0`: `scopedRecDepthEnter` rejects `flV = 0#64` immediately (`ok = false`).
- At `k = f + 1`: strictly decrements `tc->fuel` to `≤ f`, runs `lk_tc_sync_env`,
  `lean__tc_quick_is_def_eq`, the `Bool.true` eager-reduce shortcut (via `lk_tc_whnf`), and
  `leanTcDefEqCoreAfterBool` (`proof_irrel` -> `whnf_core` -> `lazy_delta` -> `const`/`fvar`/`proj`
  -> `app`/`eta`/`eta_struct`/`string_lit`/`unit_like`) using `hprev f`! -/
theorem fuelCut_isDefEqCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlist4
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist4)
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_core, leanTcIsDefEqCoreSpec,
    scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCodeH hs hm hfp fun ec H' m' hbr' hm' =>
      hQ false false ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecall4 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m _ hm hfp
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
        fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
          hQ false false ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecall4 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m _ hm hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
          fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
            hQ false false ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hff : f < fl := by omega
          have hpf := hprev f hff
          have hm0f : invH H Fr Δ lps f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          have hbf3 : kBudget M f 3 0 ≤ kBudget M (f + 1) 0 0 - 1 :=
            kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
          have hexit : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
              (ok = true → eq = true →
                IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
              scopedRecDepthExit tc (fun m'' => Q (ok, eq, err, ()) m'') m' :=
            fun ok eq err H' m' hbr' hm' hr => fullRecDepthExitH hs hm' fun m'' hm'' =>
              hQ ok eq err H' m'' hbr' (hs.inv_mono (Nat.le_succ f) hm'') hr
          have hafterBool : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
              leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc t s Q m' := fun H' m' hbr' hm' =>
            defEqCoreAfterBoolH_ok hmE hs hdI hdE hpf hv hm' (liveFootprint_mono_on hfp hbr'.1)
              hSt hSs (liveExprIn_mono_on hbr'.1 hfp.1 hSt hdtE)
              (liveExprIn_mono_on hbr'.1 hfp.1 hSs hdsE) hlcT hlcS hcohT hcohS htrT htrS hpair
              fun ok eq err H'' m'' hbr'' hm'' hr =>
                hQ ok eq err H'' m'' (borrowStepH_trans hbr' hbr'') hm'' hr
          ecall4 hs.syncEnv_ok H Fr Δ lps f m0 _ hm0f fun m1 hm1 => ?_
          refine cCall_fullRec_fn hbf3 hmemQ
            (rank3_quickIsDefEqH hmE hs hdE hpf (Nat.le_refl f) hv hm1 hfp hSt hSs hdtE hdsE
              hlcT hlcS hcohT hcohS htrT htrS hpair fun ok r err H2 m2 hbr2 hm2 hr => ?_)
          dsimp only
          cases ok
          · simp only [↓reduceIte]; exact hexit false false err H2 m2 hbr2 hm2 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            by_cases hr2 : r ≠ 2#32
            · rw [ite_eq_left hr2]
              exact hexit true (decide (r = 1#32)) 0#32 H2 m2 hbr2 hm2 fun _ hdec =>
                hr rfl (of_decide_eq_true hdec)
            · rw [ite_eq_right hr2]
              have hfp2 := liveFootprint_mono_on hfp hbr2.1
              have hdtE2 := liveExprIn_mono_on hbr2.1 hfp.1 hSt hdtE
              have hdsE2 := liveExprIn_mono_on hbr2.1 hfp.1 hSs hdsE
              have hchkBool : ∀ m3, invH H2 Fr Δ lps f m3 →
                  cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m4 =>
                      if bs = 0#32 then
                        leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                          rt tc t s Q m4
                      else cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
                          mAdoptTcRes (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                            rt tc wtRaw
                            (fun ec => scopedRecDepthExit tc
                              (fun m' => Q (false, false, ec, ()) m'))
                            (fun wt => cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                              "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m5 =>
                                if bwt ≠ 0#32 then
                                  cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt wt
                                    (scopedRecDepthExit tc (fun m' => Q (true, true, 0#32, ()) m'))
                                    m5
                                else cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt wt
                                  (leanTcDefEqCoreAfterBool
                                    (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                    rt tc t s Q) m5))) m4) m3 := fun m3 hm3 => by
                ecall4 hs.isBoolTrue_sound H2 Fr Δ lps f s s' m3 _ hv hm3
                  ⟨sE, hdsE2, hlcS, hcohS, htrS⟩ fun bs m4 hm4 hbs => ?_; dsimp only
                by_cases hbs0 : bs = 0#32
                · rw [ite_eq_left hbs0]; exact hafterBool H2 m4 hbr2 hm4
                · rw [ite_eq_right hbs0]
                  have hsTrue : s' = vBoolCtor true := hbs hbs0
                  rcases tcDefEqPairCastB_cases hmE hpair with ⟨Tt, htTt, _, hcast⟩ |
                      ⟨uE, u', htEq, _, huL, _⟩
                  · refine cCall_fullRec_fn hbf3 hmemW
                      (hpf.lkWhnf_ok (Nat.le_refl f) hv hm4 hfp2 hSt
                        ⟨tE, hdtE2, hlcT, hcohT, htrT⟩ htTt fun wtRaw H5 m5 hbr5 hm5 hwt => ?_)
                    refine fullAdoptTcResH hs hfp2 hbr5 hm5 (fun h0 => (hwt h0).1)
                      (fun ec H' m' hbr' hm' => hexit false false ec H' m'
                        (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc)
                      fun hwt0 => ?_
                    obtain ⟨hfrWt, wt', hdwt, hdeqWt⟩ := hwt hwt0
                    ecall4 hs.isBoolTrue_sound H5 Fr Δ lps f wtRaw wt' m5 _ hv hm5 hdwt
                      fun bwt m6 hm6 hbwt => ?_; dsimp only
                    by_cases hbwt0 : bwt ≠ 0#32
                    · rw [ite_eq_left hbwt0]
                      have hwtTrue : wt' = vBoolCtor true := hbwt hbwt0
                      ecall4 hs.dec_drop_ok H5 S Fr Δ lps f wtRaw m6 _ hm6
                        (liveFootprint_mono_on hfp2 hfrWt.1.1) hfrWt.2.1 fun _ H7 m7 hst7 hm7 =>
                          hexit true true 0#32 H7 m7
                            (borrowStepH_trans hbr2 (freshOwnedH_drop_to_borrow hfp2
                              (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7)
                              (hs.inv_noDangling hm7) hfrWt hst7))
                            hm7 fun _ _ => hcast (by rw [hsTrue, ← hwtTrue]; exact hdeqWt)
                    · rw [ite_eq_right hbwt0]
                      ecall4 hs.dec_drop_ok H5 S Fr Δ lps f wtRaw m6 _ hm6
                        (liveFootprint_mono_on hfp2 hfrWt.1.1) hfrWt.2.1 fun _ H7 m7 hst7 hm7 =>
                          hafterBool H7 m7
                            (borrowStepH_trans hbr2 (freshOwnedH_drop_to_borrow hfp2
                              (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7)
                              (hs.inv_noDangling hm7) hfrWt hst7)) hm7
                  · refine cCall_fullRec_fn hbf3 hmemW
                      (rank3_lkWhnf_sortH hs hpf.whnf_sort_ok (Nat.le_refl f) hm4 hfp2 hSt
                        (htEq ▸ hdtE2) fun wtRaw H5 m5 hbr5 hm5 hwt => ?_)
                    refine fullAdoptTcResH hs hfp2 hbr5 hm5 (fun h0 => (hwt h0).1)
                      (fun ec H' m' hbr' hm' => hexit false false ec H' m'
                        (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc)
                      fun hwt0 => ?_
                    obtain ⟨hfrWt, hdwt⟩ := hwt hwt0
                    ecall4 hs.isBoolTrue_sound H5 Fr Δ lps f wtRaw (.sort u') m5 _ hv hm5
                      ⟨.sort uE, hdwt, lkExprLC_sort _, trExprCohSub_of_noProj trivial, .sort huL⟩
                      fun bwt m6 hm6 hbwt => ?_; dsimp only
                    by_cases hbwt0 : bwt ≠ 0#32
                    · exfalso; have hc := hbwt hbwt0; cases hc
                    · rw [ite_eq_right hbwt0]
                      ecall4 hs.dec_drop_ok H5 S Fr Δ lps f wtRaw m6 _ hm6
                        (liveFootprint_mono_on hfp2 hfrWt.1.1) hfrWt.2.1 fun _ H7 m7 hst7 hm7 =>
                          hafterBool H7 m7
                            (borrowStepH_trans hbr2 (freshOwnedH_drop_to_borrow hfp2
                              (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7)
                              (hs.inv_noDangling hm7) hfrWt hst7)) hm7
              ecall4 hs.hasFvar_ok H2 Fr Δ lps f t tE m2 _ hm2 hdtE2 fun (hfv, ()) m3 hm3 => ?_
              dsimp only
              by_cases hfv0 : hfv ≠ 0#32
              · rw [ite_eq_left hfv0]
                obtain ⟨er, Rer, hmer, _⟩ := hs.inv_eager H2 Fr Δ lps f m3 hm3
                refine ⟨er, Rer, hmer, ?_⟩; dsimp only
                by_cases her : er ≠ 0#32
                · rw [ite_eq_left her]; exact hchkBool m3 hm3
                · rw [ite_eq_right her]; exact hafterBool H2 m3 hbr2 hm3
              · rw [ite_eq_right hfv0]; exact hchkBool m3 hm3

/-! ## 3. Master Well-Founded Mutual Induction (`lkTcFullCicH_ind`, ZERO `TcCicCalleeSound`!) -/

/-- **Master Wave-C Well-Founded Mutual Induction (`lkTcFullCicH_ind`):**
Discharges ALL cyclic TypeChecker soundness judgments across the REAL `102/102` cyclic module
`lkTcFullRecMod` for EVERY fuel bound `fl : Nat` by strong induction on `fl` (`Nat.strongRecOn`)
and exact topological DAG rank `0..11` over:
- `hmE : TcCastMeta InBound bud env oc lkenv` (19-rule `IsDefEqCastB`, unconditionally discharged
  from ANY `WFStd3B` or `WFStd3CastB`, ZERO Church-Rosser, ZERO `OmegaInaccessible`!),
- `hs : TcLowerCicInvH ...` (heap+frame indexed lower externs),
- `hdI : TcLowerDeepInvH ...` & `hdE : TcLowerDefEqInvH ...` (heap+frame loop-body contracts with
  ALL Wave-B obstructions closed)! -/
theorem lkTcFullCicH_ind
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    ∀ fl : Nat, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl := by
  intro fl
  induction fl using Nat.strongRecOn with
  | ind fl ih =>
    have hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl :=
      { inferTypeCore_ok := fun hk hv hm hfp hSe hd hlc hpre hQ =>
          fuelCut_inferTypeCoreH hmE hs hdI ih hk hv hm hfp hSe hd hlc hpre hQ
        inferTypeCore_sort_ok := fun hk hm hfp hSe hd hst huL hQ =>
          fuelCut_inferTypeCore_sortH hs ih hk hm hfp hSe hd hst huL hQ
        whnfCoreCached_ok := fun hk hv hm hfp hSe hd heT hQ =>
          fuelCut_whnfCoreCachedH hmE hs hdI ih hk hv hm hfp hSe hd heT hQ
        isDefEqCore_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
            hpair hQ =>
          fuelCut_isDefEqCoreH hmE hs hdI hdE ih hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT
            hcohS htrT htrS hpair hQ }
    exact tcFullCicAtH_of_cut hmE hs hdI hdE hcut ih

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 rank6_lazyDeltaReductionH
#assert_std3 fuelCut_isDefEqCoreH
#assert_std3 lkTcFullCicH_ind

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
