/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 3b (`SingleFile/UnivMpzBoundLePart3b`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) reachable-MPZ discharge of the
`10` instantiation / application / unfolding fields of Part 3/4 (`TcMsExprOps`) over
`SfTcMemSafeInvAtMemReach cfg Ψ` directly inside closed zero-mock `sfMpzBoundLeCompiledEnv Ψ`:
- Reusable `msReach_isDelta_spec` (backed by `msReach_envFindLocal_spec` from Part 4)
- `instLParams`, `inst1`, `inst_buf`, `instRev_buf`, `instRev_objVec`, `cheapBeta`,
  `applyRevArgs`, `mkAppSlice_buf`, `mkAppSlice_objVec`, `unfoldDef`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
  (lkExprCheapBetaReduce lkExprAppArgs lkExprStripLams)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppHead lkExprAppNumArgs lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv (LkEnvSlotsMeta lkEnvFindSlot)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (LkHeapMpzBounded liveExprIn_heap_some)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkHeapMpzWf liveExprIn_lkObjTagSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart3b leaked arch imports: {arch.toList}"
end

local macro "mem_extra_idx" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 1. `LkExprNatsBound` Preservation for Lift, Instantiate, & Cheap Beta -/

public section

/-- Any live `e.liftLooseBVarsPure s d` preserves `LkExprNatsBound` from `LkExprNatsBound e`. -/
theorem lkExprNatsBound_liftLooseBVarsPure_live {H : LkHeapMap} :
    ∀ {e : LkExpr} {s d : Nat} {p : BitVec 64},
      LkExprNatsBound e → LiveExprIn H p (e.liftLooseBVarsPure s d) →
      LkExprNatsBound (e.liftLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar i =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢; dsimp only at hlive ⊢
      by_cases hle : s ≤ i
      · rw [ite_eq_left hle] at hlive ⊢
        rcases hlive with ⟨_, _, _, hiLt⟩
        exact lkExprNatsBound_of_bvar_lt64 (by unfold lkExprMaxBvr at hiLt; omega)
      · rw [ite_eq_right hle]; exact hnb
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d p hnb _
    unfold LkExpr.liftLooseBVarsPure; split <;> exact hnb
  | app f a ihf iha =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢
      rcases hlive with ⟨fp, ap, _, hf, ha⟩; exact ⟨ihf hnb.1 hf, iha hnb.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢
      rcases hlive with ⟨_, tp, bp, _, _, ht, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihb hnb.2.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢
      rcases hlive with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihv hnb.2.2.1 hv, ihb hnb.2.2.2 hb⟩
  | mdata _ _ ih =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢
      rcases hlive with ⟨_, ep, _, _, he⟩; exact ih hnb he
  | proj _ _ _ ih =>
    intro s d p hnb hlive
    unfold LkExpr.liftLooseBVarsPure at hlive ⊢
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact hnb
    · rw [ite_eq_right hd] at hlive ⊢
      rcases hlive with ⟨_, _, ep, _, _, _, he⟩
      exact ⟨hnb.1, hnb.2.1, ih hnb.2.2 he⟩

/-- Any live `e.instantiatePure off subst rev` preserves `LkExprNatsBound`. -/
theorem lkExprNatsBound_instantiatePure_live {H : LkHeapMap} :
    ∀ {e : LkExpr} {off : Nat} {subst : List LkExpr} {rev : Bool} {p : BitVec 64},
      LkExprNatsBound e → (∀ s ∈ subst, LkExprNatsBound s) →
      LiveExprIn H p (e.instantiatePure off subst rev) →
      LkExprNatsBound (e.instantiatePure off subst rev) := by
  intro e; induction e with
  | bvar i =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢; dsimp only at hlive ⊢
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; exact hnb
      · rw [ite_eq_right hlt] at hlive ⊢
        by_cases hrel : i - off < subst.length
        · rw [ite_eq_left hrel] at hlive ⊢
          have hidxLt : (if rev = true then subst.length - 1 - (i - off)
              else i - off) < subst.length := by split <;> omega
          have hgetNb : LkExprNatsBound (subst.getD
              (if rev = true then subst.length - 1 - (i - off) else i - off)
              (.bvar 0)) := by
            simp only [List.getD, List.getElem?_eq_getElem hidxLt, Option.getD_some]
            exact hss _ (List.getElem_mem hidxLt)
          by_cases hoff0 : off = 0
          · rw [ite_eq_left hoff0]; exact hgetNb
          · rw [ite_eq_right hoff0] at hlive ⊢
            exact lkExprNatsBound_liftLooseBVarsPure_live hgetNb hlive
        · rw [ite_eq_right hrel] at hlive ⊢
          rcases hlive with ⟨_, _, _, hiLt⟩
          exact lkExprNatsBound_of_bvar_lt64 (by unfold lkExprMaxBvr at hiLt; omega)
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off subst rev p hnb _ _
    unfold LkExpr.instantiatePure; split <;> exact hnb
  | app f a ihf iha =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨fp, ap, _, hf, ha⟩
      exact ⟨ihf hnb.1 hss hf, iha hnb.2 hss ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, tp, bp, _, _, ht, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 hss ht, ihb hnb.2.2 hss hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 hss ht, ihv hnb.2.2.1 hss hv, ihb hnb.2.2.2 hss hb⟩
  | mdata _ _ ih =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, ep, _, _, he⟩; exact ih hnb hss he
  | proj _ _ _ ih =>
    intro off subst rev p hnb hss hlive
    unfold LkExpr.instantiatePure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, _, ep, _, _, _, he⟩
      exact ⟨hnb.1, hnb.2.1, ih hnb.2.2 hss he⟩

/-- `lkExprCheapBetaReduce` preserves `LkExprNatsBound` purely structurally! -/
theorem lkExprNatsBound_cheapBetaReduce {e : LkExpr} (hnb : LkExprNatsBound e) :
    LkExprNatsBound (lkExprCheapBetaReduce e) := by
  have hHead : ∀ x, LkExprNatsBound x → LkExprNatsBound (lkExprAppHead x) := by
    intro x; induction x with
    | app f _ ihf _ => intro h; exact ihf h.1
    | _ => intro h; exact h
  have hArgs : ∀ x, LkExprNatsBound x → ∀ a ∈ lkExprAppArgs x, LkExprNatsBound a := by
    intro x; induction x with
    | app f a ihf _ =>
      intro h y hy
      simp only [lkExprAppArgs, List.mem_append, List.mem_singleton] at hy
      rcases hy with hf | rfl
      · exact ihf h.1 y hf
      · exact h.2
    | _ => intro _ _ hy; cases hy
  have hStrip : ∀ (k : Nat) (x : LkExpr), LkExprNatsBound x →
      LkExprNatsBound (lkExprStripLams x k).1 := by
    intro k; induction k with
    | zero => intro x hx; cases x <;> exact hx
    | succ k' ih =>
      intro x hx; cases x with
      | lam _ _ bd _ => exact ih bd hx.2.2
      | _ => exact hx
  have hFold : ∀ (xs : List LkExpr) (acc : LkExpr),
      LkExprNatsBound acc → (∀ a ∈ xs, LkExprNatsBound a) →
      LkExprNatsBound (xs.foldl LkExpr.app acc) := by
    intro xs; induction xs with
    | nil => intro acc ha _; exact ha
    | cons a tl ih =>
      intro acc ha htl
      exact ih (.app acc a) ⟨ha, htl a List.mem_cons_self⟩
        (fun y hy => htl y (List.mem_cons_of_mem _ hy))
  unfold lkExprCheapBetaReduce
  cases e with
  | app f a =>
    dsimp only
    have hfnNb := hHead (.app f a) hnb
    have hargsNb := hArgs (.app f a) hnb
    split
    · rename_i _ _ _ _ hfnEq
      have hbdNb : LkExprNatsBound (lkExprStripLams (lkExprAppHead (.app f a))
          (lkExprAppArgs (.app f a)).length).1 := hStrip _ _ hfnNb
      split
      · exact hFold _ _ hbdNb (fun y hy => hargsNb y (List.mem_of_mem_drop hy))
      · split
        · split
          · split
            · rename_i head hget
              exact hFold _ _ (hargsNb head (List.mem_of_getElem? hget))
                (fun y hy => hargsNb y (List.mem_of_mem_drop hy))
            · exact hnb
          · exact hnb
        · exact hnb
    · exact hnb
  | _ => exact hnb

end

/-! ## 2. Finite-Heap `2 ^ 60` Cardinality Bounds & `array64` Slice Splitting -/

private theorem nodup_lt_length_le : ∀ {N : Nat} {l : List Nat},
    l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hnd, hlt => by
    have h1 : (l.erase N).Nodup := hnd.erase N
    have h2 : ∀ x ∈ l.erase N, x < N := fun x hx => by
      have hxNe : x ≠ N := fun hEq => by subst hEq; exact hnd.not_mem_erase hx
      have := hlt x (List.mem_of_mem_erase hx); omega
    have ih := nodup_lt_length_le h1 h2
    by_cases hmem : N ∈ l
    · have hlen := List.length_erase_of_mem hmem; omega
    · rw [List.erase_of_not_mem hmem] at ih; omega

private theorem nodup_subset_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx => by
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_subset_length_le hnd.2 hsub'
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

private theorem nodup_map_on_3b {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_on_3b hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have hEq := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba
    exact hnd.1 (hEq ▸ hb)

private theorem lkTwoZoneExt_addrs_le {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ addrs : List (BitVec 64), (∀ p, (∃ o, H p = some o) → p ∈ addrs) ∧ addrs.length ≤ 2 ^ 60 := by
  obtain ⟨m1, _, _, _, ⟨_, hcore⟩, _⟩ := sep_iff.mp hm
  obtain ⟨m2, _, _, _, hc, _⟩ := sep_iff.mp hcore
  rcases hc with ⟨_, _, _, addrs, _, _, hnd, _, _, hdom, _, _, _, _, _, _, _, _, hobj, _⟩
  refine ⟨addrs, fun p hp => (hdom p).mp hp, ?_⟩
  have hmapNd : (addrs.map (fun p : BitVec 64 => p.toNat / 16)).Nodup := by
    refine nodup_map_on_3b hnd (fun a ha b hb hEq => ?_)
    obtain ⟨oa, hoa⟩ := (hdom a).mpr ha
    obtain ⟨ob, hob⟩ := (hdom b).mpr hb
    have ha16 := (hobj a oa (Or.inl hoa)).2.2.1
    have hb16 := (hobj b ob (Or.inl hob)).2.2.1
    exact BitVec.eq_of_toNat_eq (by omega)
  have hmapLt : ∀ x ∈ addrs.map (fun p : BitVec 64 => p.toNat / 16), x < 2 ^ 60 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    have := p.isLt; omega
  have hlen := nodup_lt_length_le hmapNd hmapLt
  simpa using hlen

private theorem liveExprIn_heap_exists {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o :=
  (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.2

private theorem liveExprIn_mdata_chain {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ L : List (BitVec 64), L.Nodup ∧ L.length = lkMDataDepth e ∧
        ∀ q ∈ L, ∃ e', LiveExprIn H q e' ∧ lkExprSize e' ≤ lkExprSize e
  | p, .mdata md e', he => by
    rcases he with ⟨mdp, ep, hc, hmd, he'⟩
    have heFull : LiveExprIn H p (.mdata md e') := ⟨mdp, ep, hc, hmd, he'⟩
    obtain ⟨L', hnd', hlen', hall'⟩ := liveExprIn_mdata_chain hwf he'
    have hpNot : p ∉ L' := fun hmem => by
      obtain ⟨e0, he0, hsz0⟩ := hall' p hmem
      have hEq := liveExprIn_func hwf he0 heFull
      subst hEq; simp only [lkExprSize] at hsz0; omega
    refine ⟨p :: L', List.nodup_cons.mpr ⟨hpNot, hnd'⟩, by simp [lkMDataDepth, hlen'],
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨.mdata md e', heFull, Nat.le_refl _⟩
    · obtain ⟨e0, he0, hsz0⟩ := hall' q htl
      exact ⟨e0, he0, by simp only [lkExprSize]; omega⟩
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const _ _, _
  | _, .app _ _, _ | _, .lam _ _ _ _, _ | _, .forallE _ _ _ _, _ | _, .letE _ _ _ _ _, _
  | _, .lit _, _ | _, .proj _ _ _, _ =>
    ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩

private theorem liveExprIn_mdata_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (he : LiveExprIn H p e) : lkMDataDepth e ≤ 2 ^ 60 := by
  obtain ⟨addrs, hdom, hlen⟩ := lkTwoZoneExt_addrs_le hm
  obtain ⟨L, hnd, hLlen, hall⟩ := liveExprIn_mdata_chain hwf he
  have hsub : ∀ q ∈ L, q ∈ addrs := fun q hq =>
    let ⟨_, he'⟩ := hall q hq; hdom q (liveExprIn_heap_exists he'.1)
  have hle := nodup_subset_length_le hnd hsub
  omega

private theorem liveExprIn_maxSubMData_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ 2 ^ 60
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm hf,
      liveExprIn_maxSubMData_le_2p60 hwf hm ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm ht,
      liveExprIn_maxSubMData_le_2p60 hwf hm hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm ht,
      Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm hv,
        liveExprIn_maxSubMData_le_2p60 hwf hm hb⟩⟩
  | p, .mdata md e', he => by
    have h1 := liveExprIn_mdata_le_2p60 hwf hm he
    rcases he with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, liveExprIn_maxSubMData_le_2p60 hwf hm he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ =>
    liveExprIn_maxSubMData_le_2p60 (e := e') hwf hm he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem liveExprList_maxMData_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → lkListMaxMDataDepth es ≤ 2 ^ 60
  | [], [], _ => Nat.zero_le _
  | _ :: _, _ :: _, ⟨he, htl⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_mdata_le_2p60 hwf hm he, liveExprList_maxMData_le_2p60 hwf hm htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprIn_maxSubMData_le_M {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M hmd hf, liveExprIn_maxSubMData_le_M hmd ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M hmd ht, liveExprIn_maxSubMData_le_M hmd hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M hmd ht,
      Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M hmd hv, liveExprIn_maxSubMData_le_M hmd hb⟩⟩
  | _, .mdata _ _, he => by
    have h1 := hmd _ _ he
    rcases he with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, liveExprIn_maxSubMData_le_M hmd he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ =>
    liveExprIn_maxSubMData_le_M (e := e') hmd he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem liveExprList_maxMData_le_M {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → lkListMaxMDataDepth es ≤ M
  | [], [], _ => Nat.zero_le _
  | _ :: _, _ :: _, ⟨he, htl⟩ =>
    Nat.max_le.mpr ⟨hmd _ _ he, liveExprList_maxMData_le_M hmd htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprIn_app_chain {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ L : List (BitVec 64), L.Nodup ∧ L.length = lkExprAppNumArgs e ∧
        ∀ q ∈ L, ∃ e', LiveExprIn H q e' ∧ lkExprSize e' ≤ lkExprSize e
  | p, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    have heFull : LiveExprIn H p (.app f a) := ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨L', hnd', hlen', hall'⟩ := liveExprIn_app_chain hwf hf
    have hpNot : p ∉ L' := fun hmem => by
      obtain ⟨e0, he0, hsz0⟩ := hall' p hmem
      have hEq := liveExprIn_func hwf he0 heFull
      subst hEq; simp only [lkExprSize] at hsz0; omega
    refine ⟨p :: L', List.nodup_cons.mpr ⟨hpNot, hnd'⟩, by simp [lkExprAppNumArgs, hlen'],
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨.app f a, heFull, Nat.le_refl _⟩
    · obtain ⟨e0, he0, hsz0⟩ := hall' q htl
      exact ⟨e0, he0, by simp only [lkExprSize]; omega⟩
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const _ _, _
  | _, .lam _ _ _ _, _ | _, .forallE _ _ _ _, _ | _, .letE _ _ _ _ _, _
  | _, .lit _, _ | _, .mdata _ _, _ | _, .proj _ _ _, _ =>
    ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩

private theorem liveExprIn_appNumArgs_lt_2p61 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (he : LiveExprIn H p e) : lkExprAppNumArgs e < 2 ^ 61 := by
  obtain ⟨addrs, hdom, hlen⟩ := lkTwoZoneExt_addrs_le hm
  obtain ⟨L, hnd, hLlen, hall⟩ := liveExprIn_app_chain hwf he
  have hsub : ∀ q ∈ L, q ∈ addrs := fun q hq =>
    let ⟨_, he'⟩ := hall q hq; hdom q (liveExprIn_heap_exists he'.1)
  have hle := nodup_subset_length_le hnd hsub
  omega

private theorem array64_det_3b : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 p xs m1 → array64 p xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => by
    rw [array64_nil] at h1 h2; exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | p, x :: xs, m1, m2, h1, h2 => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    rw [ha1.symm.trans ha2, array64_det_3b hb1 hb2]

private theorem array64_extract_cell_3b {p : BitVec 64} {xs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ F) m) :
    ∃ R, (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ R) m := by
  induction xs generalizing p i F with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [array64_cons] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨_, by fperm hm⟩
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨R, hR⟩ := ih (p := p + 8#64) (F := cell64 p x ⋆ F) hj (by simp at hfit; omega)
        (by fperm hm)
      have haddr : p + 8#64 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr] at hR; exact ⟨R, hR⟩

private theorem array64_split_at_3b : ∀ (p : BitVec 64) (xs ys : List (BitVec 64)) (m : Mem 64),
    array64 p (xs ++ ys) m ↔
      (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) m
  | p, [], ys, m => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array64_nil,
      emp_sep]
  | p, x :: xs, ys, m => by
    simp only [List.cons_append, array64_cons, List.length_cons]
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        p + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    constructor
    · intro h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h
      have hmb' := (array64_split_at_3b (p + 8#64) xs ys mb).mp hmb
      rw [haddr] at hmb'
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m :=
        sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb'⟩
      fperm h0
    · intro h
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m := by fperm h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h0
      rw [← haddr] at hmb
      exact sep_iff.mpr ⟨ma, mb, hu, hd, hma, (array64_split_at_3b (p + 8#64) xs ys mb).mpr hmb⟩

private theorem array64_extract_slice_3b {data start cnt : BitVec 64} {ptrs : List (BitVec 64)}
    {m : Mem 64} (_hplen : ptrs.length ≤ 0x01000000)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length) (hm : array64 data ptrs m) :
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    ∃ mSlice mOut, m = mSlice ∪ mOut ∧ mSlice ∩ mOut = ∅ ∧
      array64 (data + start * 8#64) slice mSlice ∧
      ∀ mSlice', array64 (data + start * 8#64) slice mSlice' →
        mSlice' ∩ mOut = ∅ → array64 data ptrs (mSlice' ∪ mOut) := by
  intro slice
  have hdecomp : ptrs = ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat)) := by
    rw [← List.append_assoc]
    have h1 : ptrs.take start.toNat ++ slice = ptrs.take (start.toNat + cnt.toNat) := by
      dsimp only [slice]; rw [List.take_add]
    rw [h1, List.take_append_drop]
  have hm1 : array64 data (ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat))) m := hdecomp ▸ hm
  have hm2 := (array64_split_at_3b data _ _ m).mp hm1
  have hlenPref : (ptrs.take start.toNat).length = start.toNat :=
    List.length_take_of_le (by omega)
  have hmul : BitVec.ofNat 64 (8 * (ptrs.take start.toNat).length) = start * 8#64 := by
    rw [hlenPref]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [hmul] at hm2
  obtain ⟨mP, mRest, hu1, hd1, hmP, hmRest⟩ := sep_iff.mp hm2
  have hmRest2 := (array64_split_at_3b (data + start * 8#64) slice _ mRest).mp hmRest
  obtain ⟨mS, mSuf, hu2, hd2, hmS, hmSuf⟩ := sep_iff.mp hmRest2
  have h3 : (array64 (data + start * 8#64) slice ⋆ Eq (mP ∪ mSuf)) m := by
    have h0 : (Eq mP ⋆ (array64 (data + start * 8#64) slice ⋆ Eq mSuf)) m :=
      sep_iff.mpr ⟨mP, mRest, hu1, hd1, rfl, sep_iff.mpr ⟨mS, mSuf, hu2, hd2, hmS, rfl⟩⟩
    have h1 : (array64 (data + start * 8#64) slice ⋆ (Eq mP ⋆ Eq mSuf)) m := by fperm h0
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h1
    obtain ⟨_, _, hup, _, rfl, rfl⟩ := sep_iff.mp hmb
    subst hup
    exact sep_iff.mpr ⟨ma, mP ∪ mSuf, hu, hd, hma, rfl⟩
  obtain ⟨mSlice, mOut, huOut, hdOut, hmSlice, _⟩ := sep_iff.mp h3
  refine ⟨mSlice, mOut, huOut.symm, hdOut, hmSlice, fun mSlice' hmSlice' _ => ?_⟩
  have hEq' : mSlice' = mSlice := array64_det_3b hmSlice' hmSlice
  have huEq : mSlice ∪ mOut = m := huOut
  rw [hEq', huEq]; exact hm

private theorem liveExprList_of_all {H : LkHeapMap} {ptrs : List (BitVec 64)}
    (hall : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE) :
    ∃ es : List LkExpr, LkExprListLiveBvr H es ptrs ∧ es.length = ptrs.length := by
  induction ptrs with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons p ps ih =>
    obtain ⟨e, he⟩ := hall p List.mem_cons_self
    obtain ⟨es, hes, hlen⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    exact ⟨e :: es, ⟨he, hes⟩, congrArg Nat.succ hlen⟩

private theorem liveExprList_natsBound_3b {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → ∀ e ∈ es, LkExprNatsBound e
  | [], [], _, _, h => nomatch h
  | _ :: _, _ :: _, ⟨he, htl⟩, x, hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ liveExprIn_to_natsBound hmpzB he)
      (fun h => liveExprList_natsBound_3b hmpzB htl x h)
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => False.elim h

private theorem liveExprList_mono_3b {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H' es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨liveExprIn_mono hle h1, liveExprList_mono_3b hle h2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem msReach_liveFootprint_3b {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    LiveFootprint H (HeapReach H (rcSupp (rcFull cfg.R_env R))) := by
  rcases hm with ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, _, _, _, _, _, _, _, hSub,
    _, _, _, _, _, hnd, _, _, _, _, _, hLive, _⟩
  refine ⟨heapClosed_reach H _, fun q hq => ?_⟩
  have hrR : HeapReach H_real
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) q :=
    heapReach_mono_root (fun x hx => by unfold rcSupp at hx ⊢; dsimp only; omega) q
      (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hq)
  rcases (liveFootprint_reach hnd hLive).2 q hrR with h0 | hsc | ⟨oq, hoq⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨oq, hSub.2.2.2 q oq hrR hoq⟩)

private theorem msReach_msStep_trans_3b {cfg rawBase extInv H1 H2 H3 R A F d k m1}
    (hm1 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1 R A F d k m1)
    (h12 : MsStep cfg.R_env R H1 H2) (h23 : MsStep cfg.R_env R H2 H3) :
    MsStep cfg.R_env R H1 H3 := by
  have hfp := msReach_liveFootprint_3b hm1
  exact h12.trans (h23.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ h12
    (fun _ h => TwoZoneReach.root h)))

private theorem msReach_rcReach_step_3b {cfg rawBase extInv H1 H2 R A F d k m1 p}
    (hm1 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1 R A F d k m1)
    (hst : MsStep cfg.R_env R H1 H2) (hp : RcReachMs cfg.R_env R H1 p) :
    RcReachMs cfg.R_env R H2 p := by
  have hfp := msReach_liveFootprint_3b hm1
  exact heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst (fun _ h => TwoZoneReach.root h) p hp

private theorem lkExprGetAppFn_foldl_app (hd : LkExpr) :
    ∀ (args : List LkExpr), lkExprGetAppFn (args.foldl .app hd) = lkExprGetAppFn hd
  | [] => rfl
  | _ :: as => by rw [List.foldl_cons, lkExprGetAppFn_foldl_app]; rfl

private theorem msReach_cinfo_defn_val_lps {cfg rawBase extInv H R A F d k ci dv m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hci : LiveCInfoIn H ci (.defnInfo dv)) (hRci : RcReachMs cfg.R_env R H ci) :
    ∃ (valp lpsp : BitVec 64),
      LiveExprIn H valp dv.value ∧ RcReachMs cfg.R_env R H valp ∧
      LiveLpsIn H lpsp dv.toConstantVal.levelParams ∧ RcReachMs cfg.R_env R H lpsp ∧
      (∀ {Q : Post [i64]}, Q (valp, ()) m →
        lkCinfoValueOrNullSpec (ci, 0#32, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {Q : Post [i64]}, Q (lpsp, ()) m →
        lkCinfoCValFieldSpec 1 (ci, ()) m Q (fun _ _ _ _ => False)) := by
  have hinv := msReach_to_liveHeapInv hm
  rcases hci with ⟨vp, hcCi, hdv⟩
  rcases hdv with ⟨cvp, valp, hp, ap, hcDv, hcv, hval, _, _⟩
  rcases hcv with ⟨np, lpsp, tp, hcCv, _, hlps, _⟩
  have hRvp : RcReachMs cfg.R_env R H vp := rcReachMs_child_ctor hRci hcCi (by simp)
  have hRcvp : RcReachMs cfg.R_env R H cvp := rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRval : RcReachMs cfg.R_env R H valp := rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRlps : RcReachMs cfg.R_env R H lpsp := rcReachMs_child_ctor hRcvp hcCv (by simp)
  obtain ⟨hdr, _, htag, _, _, hmCi⟩ := liveCtor_sep hinv hcCi
  have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
  obtain ⟨_, _, _, _, _, hmDv⟩ := liveCtor_sep hinv hcDv
  obtain ⟨_, _, _, _, _, hmCv⟩ := liveCtor_sep hinv hcCv
  rw [array64_cons, array64_nil] at hmCi
  rw [array64_cons, array64_cons, show vp + 8#64 + 8 = vp + 16#64 by rw [BitVec.add_assoc]; rfl]
    at hmDv
  rw [array64_cons, array64_cons, show cvp + 8#64 + 8 = cvp + 16#64 by rw [BitVec.add_assoc]; rfl]
    at hmCv
  refine ⟨valp, lpsp, hval, hRval, hlps, hRlps, fun hQ => ?_, fun hQ => ?_⟩
  · dsimp only [lkCinfoValueOrNullSpec]
    refine ⟨hcCi.2.1, hdr, _, by fperm hmCi, ?_⟩
    rw [ite_eq_left (Or.inl htag1)]
    exact ⟨vp, valp, _, _, by fperm hmCi, by fperm hmDv, hQ⟩
  · dsimp only [lkCinfoCValFieldSpec]
    exact ⟨vp, cvp, lpsp, _, _, _, by fperm hmCi, by fperm hmDv, by fperm hmCv, hQ⟩

private theorem msReach_applyRevArgs_loop {cfg rawBase extInv H R A F d k fn fnE data capB ptrs m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) :
    ∀ (cnt : Nat), cnt ≤ ptrs.length →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt data cnt fn Q m := by
  intro cnt; induction cnt generalizing H fn fnE m with
  | zero =>
    intro _ hQ
    unfold lkApplyRevArgsLiveLoop
    have hfnNe : fn ≠ 0#64 := liveExprIn_ne_zero hfn
    exact hQ fn H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_right hfnNe]; exact hm)
      fun _ => ⟨fnE, hfn⟩
  | succ rem ih =>
    intro hle hQ
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hle
    obtain ⟨Rarr, hmArr⟩ := msReach_buf_array64 hm hdNe
    have hremLt : rem < ptrs.length := by omega
    have hfit : 8 * ptrs.length < 2 ^ 64 := by omega
    obtain ⟨Rcell, hcell⟩ := array64_extract_cell_3b hremLt hfit hmArr
    have hmul : BitVec.ofNat 64 (rem * 8) = BitVec.ofNat 64 (8 * rem) := by rw [Nat.mul_comm]
    unfold lkApplyRevArgsLiveLoop
    refine ⟨ptrs[rem]'hremLt, Rcell, by rw [hmul]; exact hcell, ?_⟩
    obtain ⟨aE, haLive, _⟩ := hptrs (ptrs[rem]'hremLt) (List.getElem_mem hremLt)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp (rcFull cfg.R_env R))) := by
      have hfp0 := msReach_liveFootprint_3b hm
      refine ⟨heapClosed_reach H _, fun q hq => hfp0.2 q (heapReach_mono_root (fun x hx => by
        unfold rcSupp rcFull at hx ⊢; unfold rcAdd1; omega) q hq)⟩
    refine msReach_algLe_consume (R_out := R) (fun q => by unfold rcAdd1; omega) hm
      (fun hle h => extMono hle h) (fun h => extFramed h)
      fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    have hfnNb := liveExprIn_to_natsBound hSub.2.1 hfn
    have haNb := liveExprIn_to_natsBound hSub.2.1 haLive
    have hfnR := liveExprIn_mono (lkHeapStrictSub_le hSub) hfn
    have haR := liveExprIn_mono (lkHeapStrictSub_le hSub) haLive
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
      have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
      exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
          unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
        hp hpay⟩
    have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
    have hIncEq : rcAdd1 (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R fn) p)
        (ptrs[rem]'hremLt) =
        rcAdd1 (rcAdd1 R_tot0 fn) (ptrs[rem]'hremLt) := by
      funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
    refine lkAlgLe_inc hSt (liveExprIn_liveObjAtH haR) hmTZ fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgLe_expr_mk_app (X := fun _ _ _ _ => False) hFr lkPinBase_empty
      (lkHeapPin_empty (H_real.incAtN (ptrs[rem]'hremLt) 1)) (fun _ => Nat.zero_le _)
      (hIncEq ▸ hSt1) (liveExprIn_mono hle1 hfnR) (liveExprIn_mono hle1 haR) hm1
      fun nxt H2 m2 _ hle2 _ hSt2 hm2 hres => ?_
    have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 := by
      have hfp := liveFootprint_reach hSt.2.1 hLive0
      have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
        (fun _ hq => TwoZoneReach.root hq)
      exact hle1.to_on.trans (hle2.anti hsub)
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle12
      hSt2.2.2.2.2.1
    dsimp only
    by_cases h0 : nxt = 0#64
    · rw [ite_eq_left h0]
      obtain ⟨H2_sub, hst, _, hm'⟩ := hRep 0#64 H2 m2 hle12
        (by rw [ite_eq_left rfl]; rw [ite_eq_left h0] at hSt2; exact hSt2)
        (by rw [ite_eq_left rfl]; exact hBbase) hm2
      exact hQ 0#64 H2_sub m2 hst hm' fun h => absurd rfl h
    · rw [ite_eq_right h0]
      obtain ⟨_, hnxtR⟩ := hres h0
      have hB2 : LkHeapMpzBoundWfOnReach H2
          (rcSupp (if nxt = 0#64 then R_tot0 else rcAdd1 R_tot0 nxt)) := by
        rw [ite_eq_right h0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt2.1 hSt2.2.2.2.2.1 hnxtR
            (hSt2.2.2.1 nxt _ hnxtR).2 ⟨hfnNb, haNb⟩)
      obtain ⟨H2_sub, hst, hSub2, hm'⟩ := hRep nxt H2 m2 hle12 hSt2 hB2 hm2
      rw [ite_eq_right h0] at hm' hSub2
      have hnxtLive : LiveExprIn H2_sub nxt (.app fnE aE) :=
        liveExprIn_of_strictSub hSub2 (TwoZoneReach.root (rcAdd1_self_pos _ nxt)) hnxtR
      have hptrs2 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2_sub p aE ∧ RcReachMs cfg.R_env R H2_sub p := by
        intro p hp
        obtain ⟨eP, heP, hRp⟩ := hptrs p hp
        exact ⟨eP, liveExprIn_msStep hst hRp heP,
          heapReach_of_heapLeOn ⟨hfpR.2, hfpR.1⟩ hst (fun _ h => TwoZoneReach.root h) p hRp⟩
      exact ih (hm := hm') (hfn := hnxtLive) (hptrs := hptrs2) (by omega)
        fun r H' m' hst' hm'' hr =>
          hQ r H' m' (hst.trans (hst'.anti (heapReach_of_heapLeOn ⟨hfpR.2, hfpR.1⟩ hst
            (fun _ h => TwoZoneReach.root h)))) hm'' hr

/-! ## 3. Public Reusable `isDelta` & Part 3b Discharge (`10` Ops) -/

public section

/-- Reusable reachable-MPZ `lk_tc_is_delta` spec over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isDelta_spec {cfg rawBase extInv H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ (dv : LkDefinitionVal) (nm : LkName) (us : List LkLevel),
      LiveCInfoIn H ci (.defnInfo dv) ∧ RcReachMs cfg.R_env R H ci ∧
      lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msReach_to_liveHeapInv hm
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs⟩ := hptrs
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hinv he fun hdP hhd => ?_
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hhd ?_
  dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : (BitVec.ofNat 32 (lkExprTag (LkExpr.const nm ls))) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨cfg.st, cfg.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.rt, cfg.pool, _, hptrs, ?_⟩
    refine liveExprIn_const_ctorGet0 hinv hhd fun nmP hnm => ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine msReach_envFindLocal_spec hm ⟨_, by fperm hptrs⟩ hnm fun ci hci => ?_
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#64 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hRci, _, _⟩ := hci hci0
      dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
      cases ciV with
      | defnInfo dv =>
        rcases hciLive with ⟨vp, hcCi, hdv⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
        rw [ite_eq_left ht1, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        refine liveExprIn_const_ctorGet1 hinv hhd fun usP hus => ?_
        refine ⟨ls.length, liveList_lkListChainAt hinv hus, ?_⟩
        refine liveCInfoIn_lkCinfoNumLParamsSpec hinv (ci := .defnInfo dv) ⟨vp, hcCi, hdv⟩ ?_
        by_cases hlen : BitVec.ofNat 64 ls.length ≠
            BitVec.ofNat 64 (LkConstInfo.defnInfo dv).toConstantVal.levelParams.length
        · rw [ite_eq_left hlen]; exact hQ 0#64 fun h => absurd rfl h
        · rw [ite_eq_right hlen]
          have hfnEq : lkExprGetAppFn eE = .const nm ls := by
            have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
              rw [← hdec, lkExprAppDecomp_eq]
            rw [heEq, lkExprGetAppFn_foldl_app]; rfl
          exact hQ ci fun _ => ⟨dv, nm, ls, ⟨vp, hcCi, hdv⟩, hRci, hfnEq⟩
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rcases hciLive with ⟨vp, hcCi, _⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have htNe : hdr.tag.setWidth 32 ≠ 1#32 := by
          intro h; have htn := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag] at htn
          cases htn
        simp only [htNe, ↓reduceIte, ne_eq, not_true_eq_false]
        split <;> exact hQ 0#64 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 fun h => absurd rfl h
    · rename_i hEq; dsimp only [lkExprTag] at hEq; exact absurd hEq (by decide)

/-- Part 3b (`instLParams_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_instLParams_ok {cfg rawBase extInv Ψ H R A F d k e eE ps psL vs vsL m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hps : LiveLpsIn H ps psL) (hRps : RcReachMs cfg.R_env R H ps)
    (hvs : LiveLevelsIn H vs vsL) (hvDb : ∀ v ∈ vsL, v.DepthBounded)
    (hRvs : RcReachMs cfg.R_env R H vs)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiateLParamsLeSpec) (by mem_extra_idx 16)
  refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hReach : ∀ p, RcReachMs cfg.R_env R H p → HeapReach H_real (rcSupp R_tot0) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot0]; omega) p
      (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hp)
  have hvsNb := liveLevelsIn_to_natsBound hSub.2.1 hvs
  refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, eE, psL, vsL, hFr, hSt, hB0,
    liveExprIn_mono (lkHeapStrictSub_le hSub) he, hReach _ hRe,
    liveLpsIn_mono (lkHeapStrictSub_le hSub) hps, hReach _ hRps,
    liveLevelsIn_mono (lkHeapStrictSub_le hSub) hvs,
    (fun v hv => ⟨hvDb v hv, hvsNb v hv⟩), hReach _ hRvs, hmTZ,
    fun r H' m' hle hSt' hm' hr => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      obtain ⟨rE, hrE, hrNb⟩ := hr hr0
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrE (hSt'.2.2.1 r rE hrE).2 hrNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    let ⟨rE, hrE, _⟩ := hr hr0
    ⟨rE, liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hrE⟩

/-- Part 3b (`inst1_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_inst1_ok {cfg rawBase extInv Ψ H R A F d k e eE s sE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hs : LiveExprIn H s sE) (_hRs : RcReachMs cfg.R_env R H s)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        (∀ fid, sE = .fvar fid → lkExprSize rE = lkExprSize eE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.rt, e, s, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiate1LeSpec) (by mem_extra_idx 23)
  refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have hsNb := liveExprIn_to_natsBound hSub.2.1 hs
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hsR := liveExprIn_mono (lkHeapStrictSub_le hSub) hs
  have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 hmTZ heR
  have hMdS := liveExprIn_mdata_le_2p60 hSt.1 hmTZ hsR
  have hMle : lkExprMaxSubMDataDepth eE + lkMDataDepth sE ≤ cfg.M := by
    rcases cfg.mGe with hM0 | hM64
    · have h1 := liveExprIn_maxSubMData_le_M (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR
      have h2 := (hSt.2.2.1 _ _ hsR).1; omega
    · omega
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, sE, F_rest, Nat.le_refl _, hMle, hFr, hSt, heR,
    hsR, hmTZ, fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      have hrNb := lkExprNatsBound_instantiatePure_live heNb
        (fun x hx => by simp at hx; subst hx; exact hsNb) (hres hr0)
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 r _ (hres hr0)).2 hrNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨eE.instantiatePure 0 [sE] false,
      liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0),
      fun fid hfv => by subst hfv; exact lkExprSize_instPure_fvar fid false eE 0⟩

end

private theorem msReach_instArr_buf_common (rev : Bool)
    {cfg rawBase extInv H R A F d k e eE data capB ptrs start cnt m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R (bufA A data capB)
      (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    LkInstArrLeSpec (fun e ss => e.instantiatePure 0 ss rev) cfg.rt e cnt (data + start * 8#64) m
      Q := by
  by_cases hcnt0 : cnt = 0#64
  · refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
      fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    have heNb := liveExprIn_to_natsBound hSub.2.1 he
    have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
    have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 hmTZ heR
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth [] ≤ cfg.M := by
      simp only [lkListMaxMDataDepth]
      rcases cfg.mGe with hM0 | hM64
      · have h1 := liveExprIn_maxSubMData_le_M (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR; omega
      · omega
    have hFr' : LkExtFramed ext (array64 (data + start * 8#64) [] ⋆ F_rest) := by
      rw [array64_nil]; exact fun p c hpc m0 hm0 => hFr p c hpc m0 (by fperm hm0)
    refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, [], [], F_rest, Nat.le_refl _, hMle, hFr', hSt,
      heR, trivial, by subst hcnt0; rfl, by decide, by rw [array64_nil]; fperm hmTZ,
      fun r H' m' hle hSt' hm' hres => ?_⟩
    rw [array64_nil] at hm'
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        have hrNb := lkExprNatsBound_instantiatePure_live heNb (fun _ h => by cases h) (hres hr0)
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
            (hSt'.2.2.1 r _ (hres hr0)).2 hrNb)
    obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' (by fperm hm')
    exact hQ r H'_sub m' hst hm' fun hr0 =>
      ⟨eE.instantiatePure 0 [] rev, liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0)⟩
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hbound; omega
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    have hsliceLen : slice.length = cnt.toNat := by
      dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
    have hsliceSub : ∀ p ∈ slice, p ∈ ptrs := fun p hp =>
      List.mem_of_mem_drop (List.mem_of_mem_take hp)
    obtain ⟨es, hesLive, hesLen⟩ :=
      liveExprList_of_all (fun p hp => let ⟨aE, ha, _⟩ := hptrs p (hsliceSub p hp); ⟨aE, ha⟩)
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hmem⟩
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
    have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have heNb := liveExprIn_to_natsBound hSub.2.1 he
    have hesNb := liveExprList_natsBound_3b hSub.2.1 hesLive
    have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
    have hesLiveR := liveExprList_mono_3b (lkHeapStrictSub_le hSub) hesLive
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    obtain ⟨mSlice, mOut, huArr, hdArr, hmSlice, _⟩ :=
      array64_extract_slice_3b hplen hbound hmArr
    have hmF_decomp : (array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) mF := by
      have h1 : (array64 (data + start * 8#64) slice ⋆ Eq mOut) mArr :=
        sep_iff.mpr ⟨mSlice, mOut, huArr.symm, hdArr, hmSlice, rfl⟩
      have h2 : ((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) mV :=
        sep_iff.mpr ⟨mArr, mTail, huV, hdV, h1, rfl⟩
      have h3 : (((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, h2, rfl⟩
      have h4 : (array64 (data + start * 8#64) slice ⋆ ((Eq mOut ⋆ Eq mTail) ⋆ Eq mB0)) mF := by
        fperm h3
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h4
      obtain ⟨m12, _, hu12, _, hm12, rfl⟩ := sep_iff.mp hmb
      obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm12
      subst hu1; subst hu12
      exact sep_iff.mpr ⟨ma, mOut ∪ mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
    let Core := Rest0 ⋆ Eq (mOut ∪ mTail ∪ mB0)
    have hmU : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base
        (bufA A data capB)) ⋆ array64 (data + start * 8#64) slice ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_base (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0, A_base]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_decomp) h0
      dsimp only [Core, Rest0] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 (data + start * 8#64) slice ⋆ Core) m0 →
        (Rest0 ⋆ Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mSlice := array64_det_3b hma hmSlice
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_decomp
        have hma0Eq : ma0 = mSlice := array64_det_3b hma0 hmSlice
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (array64 (data + start * 8#64) slice ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (by
        have h0 := hBackRest m0 hm0; dsimp only [Rest0] at h0; fperm h0)
    have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 (by fperm hmU) heR
    have hMdS := liveExprList_maxMData_le_2p60 hSt.1 (by fperm hmU) hesLiveR
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth es ≤ cfg.M := by
      rcases cfg.mGe with hM0 | hM64
      · have h1 := liveExprIn_maxSubMData_le_M (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR
        have h2 := liveExprList_maxMData_le_M (fun _ _ h => (hSt.2.2.1 _ _ h).1) hesLiveR
        omega
      · omega
    refine ⟨cfg.M, cfg.M, H_real, R_tot0, allocMapUnion A_base (bufA A data capB), eE, es,
      slice, Core, Nat.le_refl _, hMle, hFr', hSt, heR, hesLiveR, hesLen.trans hsliceLen, by omega,
      hmU, fun r H' m' hle hSt' hm' hres => ?_⟩
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion A_base (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
      have h0 := sep_mono_r hBackRest (by fperm hm')
      dsimp only [Rest0] at h0; fperm h0
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLive hB0 (fun _ h => h) hle.to_on
      hSt'.2.2.2.2.1
    let R_tot' := if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') := by
      dsimp only [R_tot']; by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        have hrNb := lkExprNatsBound_instantiatePure_live heNb hesNb (hres hr0)
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
            (hSt'.2.2.1 r _ (hres hr0)).2 hrNb)
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
    have hSub' := lkHeapReachPart_strictSub hB'
    have hEqR := ms_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R r
    have hst : MsStep cfg.R_env R H H'_sub :=
      lkHeapStrictSub_msStep hSub hle.to_on (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
        · dsimp only [R_tot0]; omega
        · unfold rcAdd1; dsimp only [R_tot0]; omega)
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r H'_sub m' hst
      (msReachEx_repack_le (fun hle0 h => extMono hle0 h) hmF' hAF hFr hmExt hmEnv hRaw
        hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle.to_on (by rw [hEqR]; exact hSt') (by rw [hEqR]; exact hSub') hm'Back)
      fun hr0 => ⟨eE.instantiatePure 0 es rev, liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by dsimp [R_tot']; rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r))
        (hres hr0)⟩

public section

/-- Part 3b (`inst_buf_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_inst_buf_ok {cfg rawBase extInv Ψ H R A F d k e eE data capB ptrs start cnt m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R (bufA A data capB)
      (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_extra (S := lkExprInstantiateLeSpec) (by mem_extra_idx 21) _ _ _ _
    (msReach_instArr_buf_common false hm (fun hle h => extMono hle h) (fun h => extFramed h)
      hd0 hplen he hptrs hbound hQ)

/-- Part 3b (`instRev_buf_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_instRev_buf_ok {cfg rawBase extInv Ψ H R A F d k e eE data capB ptrs start cnt m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R (bufA A data capB)
      (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_extra (S := lkExprInstantiateRevLeSpec) (by mem_extra_idx 22) _ _ _ _
    (msReach_instArr_buf_common true hm (fun hle h => extMono hle h) (fun h => extFramed h)
      hd0 hplen he hptrs hbound hQ)

/-- Part 3b (`instRev_objVec_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_instRev_objVec_ok {cfg rawBase extInv Ψ H R A_base F_base A F d k e eE data sz cap
    capB ptrs m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, sz, data, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf htok
  subst hA; subst hF
  have haddr : data + 0#64 * 8#64 = data := by simp
  rw [← haddr]
  exact msReach_instRev_buf_ok hm (fun hle h => extMono hle h) (fun h => extFramed h)
    hd0 hplen he hRe hptrs (by have := htok.1; simp [this]) hQ

/-- Part 3b (`cheapBeta_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_cheapBeta_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
      (cfg.rt, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprCheapBetaReduceLeSpec) (by mem_extra_idx 24)
  refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hAppLt := liveExprIn_appNumArgs_lt_2p61 hSt.1 hmTZ heR
  refine ⟨cfg.M, H_real, R_tot0, ext, eE, F_rest, hFr, hSt, heR, hAppLt, hmTZ,
    fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 r _ (hres hr0)).2 (lkExprNatsBound_cheapBetaReduce heNb))
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨lkExprCheapBetaReduce eE, liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0)⟩

/-- Part 3b (`applyRevArgs_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_applyRevArgs_ok {cfg rawBase extInv Ψ H R A F d k fn fnE data capB ptrs cnt m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hcnt : cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_applyRevArgs Ψ)
  exact ⟨by omega, msReach_applyRevArgs_loop hm (fun hle h => extMono hle h)
    (fun h => extFramed h) hd0 hplen hfn hptrs cnt.toNat hcnt hQ⟩

/-- Part 3b (`mkAppSlice_buf_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_mkAppSlice_buf_ok {cfg rawBase extInv Ψ H R A F d k fn fnE data capB ptrs start
    cnt m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkAppSlice
  by_cases hcnt0 : cnt = 0#64
  · subst hcnt0
    dsimp only [lkTcMkAppSliceExtSpec, lkTcMkAppSliceExtLoop]
    refine ⟨by omega, ?_⟩
    exact hQ fn H m (msStep_refl cfg.R_env R H)
      (by rw [ite_eq_right (liveExprIn_ne_zero hfn)]; exact hm) fun _ => ⟨fnE, hfn⟩
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hbound; omega
    obtain ⟨argEs, hargLive, hargLen⟩ :=
      liveExprList_of_all (fun p hp => let ⟨aE, ha, _⟩ := hptrs p hp; ⟨aE, ha⟩)
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hmem⟩
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
    have hSt : LkAlgHeapInvLe cfg.M H_real
        (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R fn) p) :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hfnNb := liveExprIn_to_natsBound hSub.2.1 hfn
    have hargNb := liveExprList_natsBound_3b hSub.2.1 hargLive
    have hfnR := liveExprIn_mono (lkHeapStrictSub_le hSub) hfn
    have hargLiveR := liveExprList_mono_3b (lkHeapStrictSub_le hSub) hargLive
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
      have hBi := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
          unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
        hp hpay⟩
    have hSubOut : LkHeapStrictSub H H_real (rcSupp R_tot0) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
          unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp⟩
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    have hLiveSub : ∀ p, rcSupp R_tot0 p → LkLiveObjAtH H_real p := fun p hp =>
      hLive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot0] at hp
        unfold rcFull at hp ⊢; simp only [rcAdd1]; omega)
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    have hmF_eq : (array64 data ptrs ⋆ Eq (mTail ∪ mB0)) mF := by
      have h1 : ((array64 data ptrs ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
      have h2 : (array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) mF := by fperm h1
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h2
      obtain ⟨_, _, hut, _, rfl, rfl⟩ := sep_iff.mp hmb
      subst hut
      exact sep_iff.mpr ⟨ma, mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
    let Core := Rest0 ⋆ Eq (mTail ∪ mB0)
    have hmU : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base
        (bufA A data capB)) ⋆ array64 data ptrs ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_base (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0, A_base]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_eq) h0
      dsimp only [Core, Rest0] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 data ptrs ⋆ Core) m0 → (Rest0 ⋆ Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 data ptrs ⋆ Eq (mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mArr := array64_det_3b hma hmArr
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_eq
        have hma0Eq : ma0 = mArr := array64_det_3b hma0 hmArr
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (array64 data ptrs ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (by
        have h0 := hBackRest m0 hm0; dsimp only [Rest0] at h0; fperm h0)
    have hEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R fn) p) =
        rcAdd1 R_tot0 fn := by funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
    have hargs : ∀ (i : Nat) (hi : i < ptrs.length),
        LiveExprIn H_real ptrs[i] (argEs[i]'(hargLen.symm ▸ hi)) := by
      suffices ∀ (ps : List (BitVec 64)) (es : List LkExpr),
          LkExprListLiveBvr H_real es ps → (hl : es.length = ps.length) →
          ∀ (i : Nat) (hi : i < ps.length), LiveExprIn H_real ps[i] (es[i]'(hl.symm ▸ hi)) from
        this ptrs argEs hargLiveR hargLen
      intro ps; induction ps with
      | nil => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons p ps ih =>
        intro es hlive hl i hi
        cases es with
        | nil => simp at hl
        | cons e es =>
          cases i with
          | zero => exact hlive.1
          | succ j => exact ih es hlive.2 (Nat.succ.inj hl) j (Nat.lt_of_succ_lt_succ hi)
    refine lkAlgLe_tc_mk_app_slice (X := fun _ _ _ _ => False) hFr' (hEq ▸ hSt) hfnR
      hargLen.symm hargs hbound (by omega) hmU fun r H' m' hle hSt' hm' hres => ?_
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion A_base (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
      have h0 := sep_mono_r hBackRest (by fperm hm')
      dsimp only [Rest0] at h0; fperm h0
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLiveSub hB0 (fun _ h => h) hle
      hSt'.2.2.2.2.1
    let R_tot' := if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') := by
      dsimp only [R_tot']; by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        have hrNb : LkExprNatsBound (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat)) :=
          lkExprNatsBound_mkAppSpine hfnNb fun x hx =>
            hargNb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
            (hSt'.2.2.1 r _ (hres hr0).2).2 hrNb)
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
    have hSub' := lkHeapReachPart_strictSub hB'
    have hEqR := ms_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R r
    have hst : MsStep cfg.R_env R H H'_sub :=
      lkHeapStrictSub_msStep hSubOut hle (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
        · dsimp only [R_tot0]; omega
        · unfold rcAdd1; dsimp only [R_tot0]; omega)
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r H'_sub m' hst
      (msReachEx_repack_le (fun hle0 h => extMono hle0 h) hmF' hAF hFr hmExt hmEnv hRaw
        hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle (by rw [hEqR]; exact hSt') (by rw [hEqR]; exact hSub') hm'Back)
      fun hr0 => ⟨_, liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by dsimp [R_tot']; rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r))
        (hres hr0).2⟩

/-- Part 3b (`mkAppSlice_objVec_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_mkAppSlice_objVec_ok {cfg rawBase extInv Ψ H R A_base F_base A F d k fn fnE data sz
    cap capB ptrs m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R fn) A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf htok
  subst hA; subst hF
  exact msReach_mkAppSlice_buf_ok hm (fun hle h => extMono hle h) (fun h => extFramed h)
    hd0 hplen hfn hptrs (by have := htok.1; simp [this]) hQ

end

/-! ## 4. Unfold Definition Helpers & Public Discharge (`unfoldDef_ok`) -/

private theorem msReach_unfoldCore_spec {cfg rawBase extInv H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMsUnfoldCoreLe2Spec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [sfMsUnfoldCoreLe2Spec, lkTcUnfoldCoreLiveSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_
  dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine msReach_isDelta_spec hm he fun ci hci => ?_
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨dv, _, _, hciLive, hRci, _⟩ := hci hci0
      have hptrs : ∃ Rp, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
          cell64 (cfg.st + 8#64) cfg.pool ⋆ Rp) m := by
        rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rp, hptrs⟩ := hptrs
      refine ⟨cfg.st, cfg.rt, cfg.pool, Rp, hptrs, ?_⟩
      rcases he with ⟨nmp, usp, hcE, hnmE, husE, husDb⟩
      have heBack : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hcE, hnmE, husE, husDb⟩
      have hRus : RcReachMs cfg.R_env R H usp := rcReachMs_child_ctor hRe hcE (by simp)
      refine liveCtor_ctorGetSpec hinv hcE (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      obtain ⟨valp, lpsp, hval, hRval, hlps, hRlps, hValSpec, hLpsSpec⟩ :=
        msReach_cinfo_defn_val_lps hm hciLive hRci
      by_cases husSc : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left husSc]
        refine msReach_syncEnv_spec hm ?_
        have hslot : SfCacheSlot.unfold.addr cfg.st = cfg.st + 136#64 := rfl
        rw [← hslot]
        refine msReach_mapFind_spec hm heBack fun hit m4 hm4 hhit => ?_
        dsimp only
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2]
          exact msReach_setErr0_sameH hm4 (by decide) fun m5 hm5 =>
            hQ 0#64 H m5 (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm5)
              fun h => absurd rfl h
        · rw [ite_eq_right hh2]
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0]
            obtain ⟨rE, hrLive⟩ := hhit hh0 hh2
            refine msReach_lk_inc_spec hm4 (fun hle h => extMono hle h)
              (liveExprIn_liveObjAtH hrLive) fun H5 m5 hext hm5 =>
              hQ hit H5 m5 (msStep_of_heapExt hext) (by rw [ite_eq_right hh0]; exact hm5)
                fun _ => ⟨rE, liveExprIn_mono hext.1 hrLive⟩
          · rw [ite_eq_right hh0]
            obtain ⟨valp4, lpsp4, hval4, hRval4, hlps4, hRlps4, hValSpec4, hLpsSpec4⟩ :=
              msReach_cinfo_defn_val_lps hm4 hciLive hRci
            refine hValSpec4 (hLpsSpec4 ?_)
            refine msReach_algLe_add1 hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
              fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
            let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
            have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
            have hReach : ∀ p, RcReachMs cfg.R_env R H p → HeapReach H_real (rcSupp R_tot0) p :=
              fun p hp => heapReach_mono_root
                (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot0]; omega) p
                (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hp)
            have husNb := liveLevelsIn_to_natsBound hSub.2.1 husE
            refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, dv.value, dv.toConstantVal.levelParams, us,
              hFr, hSt, hB0, liveExprIn_mono (lkHeapStrictSub_le hSub) hval4, hReach _ hRval4,
              liveLpsIn_mono (lkHeapStrictSub_le hSub) hlps4, hReach _ hRlps4,
              liveLevelsIn_mono (lkHeapStrictSub_le hSub) husE,
              (fun v hv => ⟨husDb v hv, husNb v hv⟩), hReach _ hRus, hmTZ,
              fun res H7 m7 hle7 hSt7 hm7 hres7 => ?_⟩
            have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt7.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
              (fun _ h => h) hle7 hSt7.2.2.2.2.1
            have hB7 : LkHeapMpzBoundWfOnReach H7
                (rcSupp (if res = 0#64 then R_tot0 else rcAdd1 R_tot0 res)) := by
              by_cases hr0 : res = 0#64
              · rw [ite_eq_left hr0]; exact hBbase
              · rw [ite_eq_right hr0]
                obtain ⟨rE, hrE, hrNb⟩ := hres7 hr0
                exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
                  (liveExprIn_natsBound_mpzOnReach hSt7.1 hSt7.2.2.2.2.1 hrE
                    (hSt7.2.2.1 res rE hrE).2 hrNb)
            obtain ⟨H7_sub, hst7, hSub7, hm7Mem⟩ := hRep res H7 m7 hle7 hSt7 hB7 hm7
            dsimp only
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0] at hm7Mem
              exact msReach_setErr0_sameH hm7Mem (by decide) fun m8 hm8 =>
                hQ 0#64 H7_sub m8 hst7 (by rw [ite_eq_left rfl]; exact hm8) fun h => absurd rfl h
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0] at hm7Mem hSub7
              obtain ⟨resE, hresLiveR, _⟩ := hres7 hres0
              have hresLive : LiveExprIn H7_sub res resE :=
                liveExprIn_of_strictSub hSub7 (TwoZoneReach.root (rcAdd1_self_pos _ res)) hresLiveR
              have he7 : LiveExprIn H7_sub e (.const nm us) := liveExprIn_msStep hst7 hRe heBack
              refine msReach_mapInsert_spec hm7Mem (fun hle h => extMono hle h)
                (fun h => extFramed h) he7 hresLive fun ins H8 m8 hst8 hm8Mem => ?_
              have hst78 : MsStep cfg.R_env R H H8 :=
                msReach_msStep_trans_3b hm4 hst7 (msStep_weaken_add1 hst8)
              dsimp only
              by_cases hins2 : ins = 2#32
              · rw [ite_eq_left hins2]
                refine msReach_lk_dec_spec hm8Mem (fun hle h => extMono hle h)
                  (fun h => extFramed h) fun _ H9 m9 hst9 hm9Mem => ?_
                exact msReach_setErr0_sameH hm9Mem (by decide) fun m10 hm10 =>
                  hQ 0#64 H9 m10 (msReach_msStep_trans_3b hm4 hst78 hst9)
                    (by rw [ite_eq_left rfl]; exact hm10) fun h => absurd rfl h
              · rw [ite_eq_right hins2]
                have hresLive8 : LiveExprIn H8 res resE :=
                  liveExprIn_msStep hst8 (rcReachMs_self_add1 cfg.R_env R H7_sub res) hresLive
                exact hQ res H8 m8 hst78 (by rw [ite_eq_right hres0]; exact hm8Mem)
                  fun _ => ⟨resE, hresLive8⟩
      · rw [ite_eq_right husSc]
        refine hValSpec ?_
        have hvalNe : valp ≠ 0#64 := liveExprIn_ne_zero hval
        refine msReach_lk_inc_spec hm (fun hle h => extMono hle h)
          (liveExprIn_liveObjAtH hval) fun H5 m5 hext hm5 =>
          hQ valp H5 m5 (msStep_of_heapExt hext) (by rw [ite_eq_right hvalNe]; exact hm5)
            fun _ => ⟨dv.value, liveExprIn_mono hext.1 hval⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    · rename_i hEq; dsimp only [lkExprTag] at hEq; exact absurd hEq (by decide)

private theorem liveExpr_appSpine_revArgs_3b {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (revArgs : List (BitVec 64)),
        revArgs.length = lkExprAppNumArgs eE ∧
        lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd hdE ∧ RcReachMs R_env R H hd ∧
        (∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
  | e, .app fE aE, ⟨fp, ap, hc, hf, ha⟩, hRe => by
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R H ap := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, hdE, rest, hlen, hsp, hhd, hRhd, hall⟩ :=
      liveExpr_appSpine_revArgs_3b hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    refine ⟨hd, hdE, ap :: rest, by simp [lkExprAppNumArgs, hlen],
      ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar i, he, hRe => ⟨e, .bvar i, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .fvar id, he, hRe => ⟨e, .fvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mvar id, he, hRe => ⟨e, .mvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .sort u, he, hRe => ⟨e, .sort u, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .const nm us, he, hRe => ⟨e, .const nm us, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lam nm d b bi, he, hRe => ⟨e, .lam nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .forallE nm d b bi, he, hRe =>
    ⟨e, .forallE nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .letE nm t v b nd, he, hRe =>
    ⟨e, .letE nm t v b nd, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lit l, he, hRe => ⟨e, .lit l, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mdata md c, he, hRe => ⟨e, .mdata md c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .proj sn idx c, he, hRe => ⟨e, .proj sn idx c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩

private theorem mem_union_3b {a b : Mem 64} {q : BitVec 64} :
    q ∈ a.union b ↔ q ∈ a ∨ q ∈ b := Std.ExtHashMap.mem_union_iff

private theorem array64_dom_eq_3b {p : BitVec 64} :
    ∀ {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
      xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | [], [], _, _, _, h1, h2, q => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | _ :: xs, _ :: ys, _, _, hlen, h1, h2, q => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdomA : ∀ z, z ∈ a1 ↔ z ∈ a2 := fun z => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdomB := array64_dom_eq_3b (by simp at hlen; omega) hb1 hb2
    rw [mem_union_3b, mem_union_3b, hdomA q, hdomB q]
  | [], _ :: _, _, _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by cases hlen

private theorem msReach_u64VecFillRev_reach_3b {cfg rawBase extInv H R R_src A F d k e eE data capB
    old n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R_src H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R_src H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R (bufA A data capB)
        (bufF data capB ptrs F) d k m' →
      Q (hd, ()) m') :
    lkTcU64VecFillRevSpec (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base (bufA A data capB)) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core, A_base]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp)
      hcsSz) hSub.1
  obtain ⟨hd, hdE, revArgs, hrevLen, hsp, hhd, hRhd, hall⟩ :=
    liveExpr_appSpine_revArgs_3b hinvSp he hRe
  have hmSplit : (array64 data old ⋆ Eq mSp) m :=
    sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  dsimp only [lkTcU64VecFillRevSpec]
  refine ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
    trivial, hmSplit, fun m' hm' => ?_⟩
  obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
  have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
  have hdomArr := array64_dom_eq_3b (hold.trans (hrevLen.trans hnApp.symm).symm) hmArr hmArr'
  have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
    have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
      sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
    fperm h0
  obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
  obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
  have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
  obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
  have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
  have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
  have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
    have h1 : mV ∪ mB0' = mF := huF; have h2 : mArr0 ∪ mTail' = mV := huV
    have h3 : mVNew ∪ mB0' = mFNew := huF'; have h4 : mArr'' ∪ mTail' = mVNew := huV'
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [Std.ExtHashMap.mem_union_iff, hdomArr q]
  have hAF' : AllocFramedIn (bufA A data capB) mFNew := fun p c hpc =>
    let ⟨h1, h2, h3, h4⟩ := hAF p c hpc
    ⟨h1, h2, fun j hj => (hdomF _).mp (h3 j hj), h4⟩
  have hlenEq : revArgs.length = old.length := (hrevLen.trans hnApp.symm).trans hold.symm
  have hmFNewV : bufF data capB revArgs F mFNew := by
    rw [bufF, ite_eq_right hd0]
    exact sep_iff.mpr ⟨mVNew, mB0', huF', hdF',
      sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', by rw [hlenEq]; exact hmTail⟩, hmB0⟩
  have hmNew : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
  exact hQ hd hdE revArgs m' (hrevLen.trans hnApp.symm) hhd hRhd hall
    ⟨mFNew, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes, hmFNewV,
      hAF', allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, by dsimp only [Core, A_base] at hmNew; fperm hmNew⟩

private theorem liveExprIn_getAppFn_reach {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ f0 f0E, LiveExprIn H f0 f0E → RcReachMs R_env R H f0 → Q (f0, ()) m) →
      lkExprGetAppFnSpec (e, ()) m Q (fun _ _ _ _ => False)
  | e, .app _ _, _, ⟨fp, _, hc, hf, _⟩, hRe, hQ => by
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hdr, _, htag5, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons] at hmC
    have htagEq : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq htag5
    obtain ⟨hd, k, hsp, hQhd⟩ := liveExprIn_getAppFn_reach hinv hf hRf hQ
    exact ⟨hd, k + 1, ⟨hc.2.1, hdr, fp, _, htagEq, by fperm hmC, hsp⟩, hQhd⟩
  | e, .bvar _, _, he, hRe, hQ | e, .fvar _, _, he, hRe, hQ | e, .mvar _, _, he, hRe, hQ
  | e, .sort _, _, he, hRe, hQ | e, .const _ _, _, he, hRe, hQ | e, .lam _ _ _ _, _, he, hRe, hQ
  | e, .forallE _ _ _ _, _, he, hRe, hQ | e, .letE _ _ _ _ _, _, he, hRe, hQ
  | e, .lit _, _, he, hRe, hQ | e, .mdata _ _, _, he, hRe, hQ | e, .proj _ _ _, _, he, hRe, hQ => by
    obtain ⟨hd, hsp, _⟩ := liveExprIn_appSpine hinv he
    dsimp only [lkExprAppDecomp, List.length_nil] at hsp
    have hEq : e = hd := hsp.1
    subst hEq
    exact ⟨e, 0, hsp, hQ e _ he hRe⟩

private theorem lkExprAppDecomp_len_eq : ∀ e : LkExpr,
    (lkExprAppDecomp e).2.length = lkExprAppNumArgs e
  | .app f _ => by
    simp only [lkExprAppDecomp, List.length_append, List.length_singleton, lkExprAppNumArgs,
      lkExprAppDecomp_len_eq f]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _ | .forallE _ _ _ _
  | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

private theorem msReach_unfoldDef_afterCore {cfg rawBase extInv H R A F d k e fnE argE f H2 m m2}
    {Q : Post [i64]}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e (.app fnE argE)) (hRe : RcReachMs cfg.R_env R H e)
    (hst2 : MsStep cfg.R_env R H H2)
    (hm2 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H2
      (if f = 0#64 then R else rcAdd1 R f) A F d k m2)
    (hf2 : f ≠ 0#64 → ∃ fE, LiveExprIn H2 f fE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    if f = 0#64 then Q (0#64, ()) m2
    else ∃ st rt R0, (cell64 cfg.tc st ⋆ cell64 st rt ⋆ R0) m2 ∧
      lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
        let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
          if ret = 0#64 then
            lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
            lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
            lkCps lkDecExtCoreSpec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
          else
            lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (rt, f, data, sz, ())
              (fun (out, ()) m5 =>
                if out = 0#64 then
                  lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                else
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
        if n = 0#64 then cont 0#64 0#64 e m3
        else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
          if raw = 0#64 then cont 0#64 0#64 0#64 m4
          else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
            cont raw n hd m5) m4) m3) m2 := by
  by_cases hf0' : f = 0#64
  · subst hf0'; rw [ite_eq_left rfl]
    exact hQ 0#64 H2 m2 hst2 hm2 fun h => absurd rfl h
  · rw [ite_eq_right hf0']; rw [ite_eq_right hf0'] at hm2
    obtain ⟨fE, hfLive⟩ := hf2 hf0'
    have hptrs2 : ∃ Rp2, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆ Rp2) m2 := by
      rcases hm2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem2⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem2; exact ⟨_, by fperm hmem2⟩
    obtain ⟨Rp2, hptrs2⟩ := hptrs2
    refine ⟨cfg.st, cfg.rt, Rp2, hptrs2, ?_⟩
    have he2 : LiveExprIn H2 e (.app fnE argE) := liveExprIn_msStep hst2 hRe he
    have hReR2 : RcReachMs cfg.R_env R H2 e := msReach_rcReach_step_3b hm0 hst2 hRe
    have hinv2 := msReach_to_liveHeapInv hm2
    have hAppLt2 : lkExprAppNumArgs (.app fnE argE) < 2 ^ 61 :=
      msReach_algLe_sameR hm2 (fun hle h => extMono hle h) (fun h => extFramed h)
        fun _ _ _ _ hSub2 _ hSt2 hmTZ2 _ =>
        liveExprIn_appNumArgs_lt_2p61 hSt2.1 hmTZ2 (liveExprIn_mono (lkHeapStrictSub_le hSub2) he2)
    obtain ⟨hdP, hspMem, _⟩ := liveExprIn_appSpine hinv2 he2
    have hspLen : (lkExprAppDecomp (.app fnE argE)).2.length = lkExprAppNumArgs (.app fnE argE) :=
      lkExprAppDecomp_len_eq (.app fnE argE)
    let kSp := (lkExprAppDecomp (.app fnE argE)).2.length
    dsimp only [lkCps]
    refine ⟨hdP, kSp, hspMem, ?_⟩
    dsimp only
    have hnPos : BitVec.ofNat 64 kSp ≠ 0#64 := by
      intro h0; have ht := congrArg BitVec.toNat h0; dsimp only [kSp] at ht
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hspLen]; omega), hspLen] at ht
      simp [lkExprAppNumArgs] at ht
    rw [ite_eq_right hnPos]
    refine msReach_u64VecAlloc_fresh_spec_pub hm2 hnPos fun raw m4 hres4 => ?_
    dsimp only
    rcases hres4 with ⟨rfl, hm4⟩ | ⟨capB, oldPtrs, hraw0, holdLen, hnLe, htok, hm4⟩
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      refine msReach_setErr0_sameH hm4 (by decide) fun m5 hm5 => ?_
      refine msReach_u64VecFree_spec_pub (A := A) (F := F) (data := 0#64) (capB := 0) (ptrs := [])
        (fun h => absurd rfl h) (by rw [bufA, ite_eq_left rfl, bufF, ite_eq_left rfl]; exact hm5)
        (fun h => extFramed h) fun m6 hm6 => ?_
      refine msReach_lk_dec_spec hm6 (fun hle h => extMono hle h) (fun h => extFramed h)
        fun _ H7 m7 hst7 hm7 => ?_
      exact hQ 0#64 H7 m7 (msReach_msStep_trans_3b hm0 hst2 hst7) hm7 fun h => absurd rfl h
    · rw [ite_eq_right hraw0]
      have hnApp : (BitVec.ofNat 64 kSp).toNat = lkExprAppNumArgs (.app fnE argE) := by
        dsimp only [kSp]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hspLen]; omega), hspLen]
      refine msReach_u64VecFillRev_reach_3b (R_src := R) hm4 he2 hReR2 hraw0 holdLen hnApp hnLe
        fun hd hdE ptrs m5 hptrsLen hhd _ hptrsR hm5 => ?_
      have hhdNe : hd ≠ 0#64 := liveExprIn_ne_zero hhd
      have htokPtrs : BufTok A raw capB ptrs := fun h =>
        let ⟨h1, h2, h3, h4⟩ := htok h; ⟨h1, h2, by rw [hptrsLen, ← holdLen]; exact h3, h4⟩
      dsimp only; rw [ite_eq_right hhdNe]
      refine ⟨by rw [hnApp]; omega,
        msReach_applyRevArgs_loop hm5 (fun hle h => extMono hle h) (fun h => extFramed h)
          (fun h => absurd h hraw0) (by omega) hfLive hptrsR
          (BitVec.ofNat 64 kSp).toNat (by omega) fun out H6 m6 hst6 hm6 hout => ?_⟩
      dsimp only
      by_cases hout0 : out = 0#64
      · rw [ite_eq_left hout0]; rw [ite_eq_left hout0] at hm6
        refine msReach_setErr0_sameH hm6 (by decide) fun m7 hm7 => ?_
        refine msReach_u64VecFree_spec_pub htokPtrs hm7 (fun h => extFramed h) fun m8 hm8 => ?_
        left; right; dsimp only [lkDecNonFreeSpec]
        rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
        exact hQ 0#64 H6 m8 (msReach_msStep_trans_3b hm0 hst2 hst6)
          (by rw [ite_eq_left rfl]; exact hm8) fun h => absurd rfl h
      · rw [ite_eq_right hout0]
        refine msReach_u64VecFree_spec_pub htokPtrs hm6 (fun h => extFramed h) fun m7 hm7 => ?_
        left; right; dsimp only [lkDecNonFreeSpec]
        rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
        exact hQ out H6 m7 (msReach_msStep_trans_3b hm0 hst2 hst6) hm7 hout

public section

/-- Part 3b (`unfoldDef_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_unfoldDef_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsUnfoldDefLe2Spec) (by mem_extra_idx 38)
  have hinv := msReach_to_liveHeapInv hm
  change lkTcUnfoldDefinitionLiveSpec sfMsUnfoldCoreLe2Spec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  unfold lkTcUnfoldDefinitionLiveSpec
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_
  dsimp only
  by_cases htag5 : BitVec.ofNat 32 (lkExprTag eE) = 5#32
  · rw [ite_eq_left htag5]
    obtain ⟨fnE, argE, rfl⟩ : ∃ f a, eE = .app f a := by
      cases eE <;> simp [lkExprTag] at htag5; exact ⟨_, _, rfl⟩
    refine liveExprIn_getAppFn_reach hinv he hRe fun f0 _ hf0 hRf0 => ?_
    exact msReach_unfoldCore_spec (Q := fun (f, ()) m2 =>
      if f = 0#64 then Q (0#64, ()) m2
      else ∃ st rt R0, (cell64 cfg.tc st ⋆ cell64 st rt ⋆ R0) m2 ∧
        lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
          let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
            if ret = 0#64 then
              lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (rt, f, data, sz, ())
                (fun (out, ()) m5 =>
                  if out = 0#64 then
                    lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                  else
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
          if n = 0#64 then cont 0#64 0#64 e m3
          else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
            if raw = 0#64 then cont 0#64 0#64 0#64 m4
            else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
              cont raw n hd m5) m4) m3) m2)
      hm (fun hle h => extMono hle h) (fun h => extFramed h) hf0 hRf0 fun f H2 m2 hst2 hm2 hf2 =>
      msReach_unfoldDef_afterCore hm (fun hle h => extMono hle h) (fun h => extFramed h)
        he hRe hst2 hm2 hf2 hQ
  · rw [ite_eq_right htag5]
    exact msReach_unfoldCore_spec hm (fun hle h => extMono hle h) (fun h => extFramed h) he hRe hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprNatsBound_liftLooseBVarsPure_live
#assert_std3 lkExprNatsBound_instantiatePure_live
#assert_std3 lkExprNatsBound_cheapBetaReduce
#assert_std3 msReach_isDelta_spec
#assert_std3 msReach_instLParams_ok
#assert_std3 msReach_inst1_ok
#assert_std3 msReach_inst_buf_ok
#assert_std3 msReach_instRev_buf_ok
#assert_std3 msReach_instRev_objVec_ok
#assert_std3 msReach_cheapBeta_ok
#assert_std3 msReach_applyRevArgs_ok
#assert_std3 msReach_mkAppSlice_buf_ok
#assert_std3 msReach_mkAppSlice_objVec_ok
#assert_std3 msReach_unfoldDef_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
