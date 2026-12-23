/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 4/4 `TcMsEnvOps` (`SingleFile/UnivMpzBoundLePart4`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) complete discharge of ALL
`41/41` fields of Part 4/4 (`TcMsEnvOps`) over `SfTcMemSafeInvAtMemReachClean cfg Ψ` inside closed
zero-mock `sfMpzBoundLeCompiledEnv Ψ`, plus reusable `msReach_envFindLocal_spec` and Env-type
`*_mask_iff` lemmas!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
  (liveHeap_cinfoIsUnsafe_d liveHeap_ctor_sc_u8_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec (lkAlg_getRecRuleFor_live)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivMpzBoundLePart4 must remain arch-free; found {bad}"
end

/-! ## 1. Env Realization Mask Equivalences -/

public section

/-- Two-zone payload masking preserves `LkReducibilityHints.Realizes`. -/
theorem lkRedHintsRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {rh : LkReducibilityHints} :
    rh.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      rh.Realizes H LkPersistMap.empty p := by
  cases rh <;> simp [LkReducibilityHints.Realizes, lkTwoZoneCtor_mask_iff]

/-- Two-zone payload masking preserves `LkConstantVal.Realizes`. -/
theorem lkConstantValRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {cv : LkConstantVal} :
    cv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      cv.Realizes H LkPersistMap.empty p := by
  rcases cv with ⟨nm, lps, ty⟩
  simp only [LkConstantVal.Realizes, lkTwoZoneCtor_mask_iff]
  have hN : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  have hL : ∀ q, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
      (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) lps q ↔
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) lps q :=
    fun _ => liveLpsIn_mask_iff
  have hE : ∀ q, ty.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ty.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [hN, hL, hE]

/-- Two-zone payload masking preserves `LkDefinitionVal.Realizes`. -/
theorem lkDefinitionValRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {dv : LkDefinitionVal} :
    dv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      dv.Realizes H LkPersistMap.empty p := by
  rcases dv with ⟨cv, val, hints, safety, all⟩
  simp only [LkDefinitionVal.Realizes, lkTwoZoneCtor_mask_iff, lkConstantValRealizes_mask_iff,
    lkRedHintsRealizes_mask_iff]
  have hE : ∀ q, val.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      val.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  have hL : ∀ q, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
      (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) all q ↔
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) all q :=
    fun _ => liveLpsIn_mask_iff
  simp only [hE, hL]

/-- Two-zone payload masking preserves `LkInductiveVal.Realizes`. -/
theorem lkInductiveValRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {iv : LkInductiveVal} :
    iv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      iv.Realizes H LkPersistMap.empty p := by
  rcases iv with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  simp only [LkInductiveVal.Realizes, lkTwoZoneCtor_mask_iff, lkConstantValRealizes_mask_iff]
  have hN : ∀ q n, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  have hL : ∀ q xs, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
      (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) xs q ↔
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) xs q :=
    fun _ _ => liveLpsIn_mask_iff
  simp only [hN, hL]

/-- Two-zone payload masking preserves `LkConstructorVal.Realizes`. -/
theorem lkConstructorValRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {cv : LkConstructorVal} :
    cv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      cv.Realizes H LkPersistMap.empty p := by
  rcases cv with ⟨cval, ind, cidx, np, nf, iu⟩
  simp only [LkConstructorVal.Realizes, lkTwoZoneCtor_mask_iff, lkConstantValRealizes_mask_iff]
  have hNm : ∀ q, ind.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ind.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  have hN : ∀ q n, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  simp only [hNm, hN]

/-- Two-zone payload masking preserves `LkRecursorRule.Realizes`. -/
theorem lkRecursorRuleRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {rl : LkRecursorRule} :
    rl.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      rl.Realizes H LkPersistMap.empty p := by
  rcases rl with ⟨ctor, nf, rhs⟩
  simp only [LkRecursorRule.Realizes, lkTwoZoneCtor_mask_iff]
  have hNm : ∀ q, ctor.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ctor.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  have hN : ∀ q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q nf ↔
      LkNatTwoZone H LkPersistMap.empty q nf := fun _ => liveNatIn_mask_iff
  have hE : ∀ q, rhs.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      rhs.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [hNm, hN, hE]

/-- Two-zone payload masking preserves `LkListRealizes` of `LkRecursorRule`. -/
theorem lkRecRuleListRealizes_mask_iff {H : LkHeapMap} :
    ∀ {rls : List LkRecursorRule} {p : BitVec 64},
      LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
        (LkRecursorRule.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) rls p ↔
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rls p
  | [], _ => Iff.rfl
  | r :: rs, p => by
    simp only [LkListRealizes, lkTwoZoneCtor_mask_iff, lkRecursorRuleRealizes_mask_iff,
      lkRecRuleListRealizes_mask_iff]

/-- Two-zone payload masking preserves `LkRecursorVal.Realizes`. -/
theorem lkRecursorValRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {rv : LkRecursorVal} :
    rv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      rv.Realizes H LkPersistMap.empty p := by
  rcases rv with ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩
  simp only [LkRecursorVal.Realizes, lkTwoZoneCtor_mask_iff, lkConstantValRealizes_mask_iff,
    lkRecRuleListRealizes_mask_iff]
  have hL : ∀ q, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
      (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) all q ↔
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) all q :=
    fun _ => liveLpsIn_mask_iff
  have hN : ∀ q n, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  simp only [hL, hN]

/-- Two-zone payload masking preserves `LiveCInfoIn`. -/
theorem liveCInfoIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo} :
    LiveCInfoIn (lkHeapMaskTwoZone H) p ci ↔ LiveCInfoIn H p ci := by
  unfold LiveCInfoIn
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, isu⟩
    simp only [LkConstInfo.Realizes, LkAxiomVal.Realizes, lkTwoZoneCtor_mask_iff,
      lkConstantValRealizes_mask_iff]
  | defnInfo v =>
    simp only [LkConstInfo.Realizes, lkTwoZoneCtor_mask_iff, lkDefinitionValRealizes_mask_iff]
  | thmInfo v =>
    rcases v with ⟨cv, val, all⟩
    simp only [LkConstInfo.Realizes, LkTheoremVal.Realizes, lkTwoZoneCtor_mask_iff,
      lkConstantValRealizes_mask_iff]
    have hE : ∀ q, val.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        val.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
    have hL : ∀ q, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
        (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) all q ↔
        LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) all q :=
      fun _ => liveLpsIn_mask_iff
    simp only [hE, hL]
  | opaqueInfo v =>
    rcases v with ⟨cv, val, isu, all⟩
    simp only [LkConstInfo.Realizes, LkOpaqueVal.Realizes, lkTwoZoneCtor_mask_iff,
      lkConstantValRealizes_mask_iff]
    have hE : ∀ q, val.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        val.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
    have hL : ∀ q, LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
        (LkName.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) all q ↔
        LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) all q :=
      fun _ => liveLpsIn_mask_iff
    simp only [hE, hL]
  | quotInfo v =>
    rcases v with ⟨cv, kind⟩
    simp only [LkConstInfo.Realizes, LkQuotVal.Realizes, lkTwoZoneCtor_mask_iff,
      lkConstantValRealizes_mask_iff]
  | inductInfo v =>
    simp only [LkConstInfo.Realizes, lkTwoZoneCtor_mask_iff, lkInductiveValRealizes_mask_iff]
  | ctorInfo v =>
    simp only [LkConstInfo.Realizes, lkTwoZoneCtor_mask_iff, lkConstructorValRealizes_mask_iff]
  | recInfo v =>
    simp only [LkConstInfo.Realizes, lkTwoZoneCtor_mask_iff, lkRecursorValRealizes_mask_iff]

end

/-! ## 2. Compact Read-Only Projection & `envFindLocal` Helpers -/

private theorem lkEnvLiveMemCov_of_strictSub {H0 H_real : LkHeapMap}
    {R_env R_tot : BitVec 64 → Nat} {envP : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hSub : LkHeapStrictSub H0 H_real (rcSupp R_tot))
    (hRsub : ∀ p, rcSupp R_env p → rcSupp R_tot p)
    (hEnv : lkEnvLiveMemCov H_real R_env envP lkenv m) :
    lkEnvLiveMemCov H0 R_env envP lkenv m := by
  have hleBack : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H0 :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hcl := heapClosed_reach H_real (rcSupp R_tot)
  have hreachBack : ∀ p, HeapReach H_real (rcSupp R_env) p → HeapReach H0 (rcSupp R_env) p := by
    intro p hr
    induction hr with
    | root h => exact TwoZoneReach.root h
    | step hr0 he ih =>
      have hr0T : HeapReach H_real (rcSupp R_tot) _ := heapReach_mono_root hRsub _ hr0
      refine TwoZoneReach.step ih ?_
      rcases he with ⟨tag, objs, sc, hc, hmem⟩ | ⟨es, hc, hmem⟩
      · rcases hc with ⟨h0, hns, ⟨o, ho, htag, hpay, hcs⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inl ⟨tag, objs, sc,
            ⟨h0, hns, Or.inl ⟨o, hSub.2.2.2 _ o hr0T ho, htag, hpay, hcs⟩⟩, hmem⟩
        · cases hp
      · rcases hc with ⟨h0, hns, ⟨o, cap, ho, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
        · exact Or.inr ⟨es, ⟨h0, hns, Or.inl ⟨o, cap, hSub.2.2.2 _ o hr0T ho, hpay⟩⟩, hmem⟩
        · cases hp
  rcases hEnv with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hcn, hsnd, hcmp, hmE⟩
  refine ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
    fun ent hent hocc => ?_, fun nm ci hfind => ?_, hmE⟩
  · obtain ⟨hRn, hRc, nm, ci, hnm, hh, hci, hcnm, hfind⟩ := hsnd ent hent hocc
    exact ⟨hreachBack _ hRn, hreachBack _ hRc, nm, ci,
      liveNameIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRn) hnm, hh,
      liveCInfoIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRc) hci, hcnm, hfind⟩
  · obtain ⟨ent, hent, hocc, hnm, hh, hci⟩ := hcmp nm ci hfind
    obtain ⟨hRn, hRc, _⟩ := hsnd ent hent hocc
    exact ⟨ent, hent, hocc,
      liveNameIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRn) hnm, hh,
      liveCInfoIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRc) hci⟩

private theorem lkEnvLiveMemCov_to_sfEnvFindLocal_p4 {rt : BitVec 64} {H : LkHeapMap}
    {R_env : BitVec 64 → Nat} {pool envP nameP : BitVec 64} {lkenv : LkEnv} {qnm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBounded H) (hnm : LiveNameIn H nameP qnm)
    (hEnv : (lkEnvLiveMemCov H R_env envP lkenv ⋆ F) m)
    (hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hQ : ∀ ciP, (ciP ≠ 0#64 → ∃ ci, LiveCInfoIn H ciP ci ∧
      HeapReach H (rcSupp R_env) ciP ∧ ci.name = qnm ∧ lkenv.find? qnm = some ci) →
      Q (ciP, ()) m) :
    lkSfEnvFindLocalSpec (pool, envP, nameP, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  obtain ⟨m1, m2, hu, hd, ⟨hEnvNe, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hsl, _, hsnd, _, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hUpQ := liveNameIn_to_upNameAt hinv hlimb hnm
  have hNmNe : nameP ≠ 0#64 := hUpQ.ne_zero
  rw [ite_eq_right (fun h => h.elim hEnvNe hNmNe)]
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  refine ⟨entries, cap, _, by fperm hm, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ entries ≠ 0#64
  · rw [ite_eq_left hloc]
    obtain ⟨hpow, hclt⟩ := hPow cap _ (by fperm hm) hloc.1
    rw [ite_eq_right hloc.1, lkEnvEntriesMem_eq_slots] at hm
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hst
      have hspec := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
      obtain ⟨ci, hnmI, _, _, _, _⟩ := hspec
      have hUpI := liveNameIn_to_upNameAt hinv hlimb hnmI
      refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, ?_,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
      simp [kns, hi', hst']
    refine ⟨mslots, kns, qnm, _, hpow, hclt, by simp [mslots, hsl], by fperm hm, hUpQ, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | none => exact hQ 0#64 fun hc => (hc rfl).elim
    | some j =>
      obtain ⟨hj, hstJ, _, hkJ⟩ := lkEnvFindSlot_some_props mslots kns qnm.hash qnm _ _ _ j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstJ' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstJ
      have hkEq : (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose = qnm := by
        simp only [kns, hj', hstJ', ↓reduceDIte, Option.some.injEq] at hkJ; exact hkJ
      have hRci : HeapReach H (rcSupp R_env) slots[j].cinfo :=
        (hsnd slots[j] (List.getElem_mem hj') hstJ').2.1
      obtain ⟨ci, _, _, hci, hciNm, hfind⟩ :=
        (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose_spec
      rw [hkEq] at hciNm hfind
      have hciEq : (mslots[j]!).cinfo = slots[j].cinfo := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        simp [mslots, lkEnvEntryToSlot]
      dsimp only; rw [hciEq]
      exact hQ slots[j].cinfo fun _ => ⟨ci, hci, hRci, hciNm, hfind⟩
  · rw [ite_eq_right hloc]
    exact hQ 0#64 fun hc => (hc rfl).elim

public section

/-- Reusable `lkSfEnvFindLocalSpec` discharge over `SfTcMemSafeInvAtMemReach` (strict subheap `H`),
reused by both Part 4 (`envFind_ok`) and Part 3 (`isDelta_ok`)! -/
theorem msReach_envFindLocal_spec {cfg rawBase extInv H R A F d k envP nm nmN m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci ∧
      cinfo.name = nmN ∧ cfg.lkenv.find? nmN = some cinfo) → Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (cfg.pool, envP, nm, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msReach_to_liveHeapInv hm
  have hmpzB : LkHeapMpzBounded H := msReach_to_mpzBound hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  obtain ⟨R4, hR4⟩ := henvP
  have henvEq : envP = cfg.envP := by
    unfold msTcFixedMem at hmem
    exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst henvEq
  let Fe : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b A) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mExt ⋆ Eq mF
  have hCovM : (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmEnv.1) (by dsimp only [Fe, A_b]; fperm hmem)
  have hRsub : ∀ p, rcSupp cfg.R_env p →
      rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) p := by
    intro p hp; simp only [rcSupp, rcFull] at hp ⊢; omega
  have hEnvM : (lkEnvLiveMemCov H cfg.R_env cfg.envP cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => lkEnvLiveMemCov_of_strictSub hSub hRsub h.1) hCovM
  have hPow : ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mR, huE, hdE, hCov, _⟩ := sep_iff.mp hCovM
    rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cE, len, tomb, ver, up, qi, tl, sl,
      _, _, _, _, _, _, hmE⟩
    unfold lkEnvStructMem at hmE
    obtain ⟨Re, hcapE⟩ : ∃ Re, (cell64 (cfg.envP + 8#64) cE ⋆ Re) mE := ⟨_, by fperm hmE⟩
    have hcapM : (cell64 (cfg.envP + 8#64) cE ⋆ (Re ⋆ Eq mR)) m := by
      have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, hcapE, rfl⟩; fperm h0
    have heq : cap = cE :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 hcapM))
    subst heq; exact hCov.2.2 cap Re hcapE hc0
  refine lkEnvLiveMemCov_to_sfEnvFindLocal_p4 hinv hmpzB hnm hEnvM hPow fun ci hci =>
    hQ ci fun hci0 => ?_
  obtain ⟨cinfo, hlive, hRenv, hciNm, hfind⟩ := hci hci0
  exact ⟨cinfo, hlive,
    heapReach_mono_root (fun p hp => by simp only [rcSupp, rcFull] at hp ⊢; omega) _ hRenv,
    hciNm, hfind⟩

end

private theorem liveCtor_fieldGet_p4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {idx : Nat} {Q : Post [i64]}
    {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hi : idx < objs.length) (_hfit : 8 + idx * 8 < 2 ^ 64)
    (hQ : Q (objs[idx]'hi, ()) m) :
    lkFieldGetSpec idx (p, ()) m Q X := by
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
  obtain ⟨R, hR⟩ := hfld idx hi
  have haddr : p + 8#64 + BitVec.ofNat 64 (8 * idx) = p + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr] at hR
  exact ⟨objs[idx]'hi, R, hR, hQ⟩

private theorem liveCtor_scalarU8Get_p4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {k off : Nat}
    {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hk : k < sc.length) (hoff : off = objs.length * 8 + k)
    (hfit : 8 + objs.length * 8 + sc.length < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkScalarU8GetSpec off (p, ()) m Q X := by
  obtain ⟨R, hR⟩ := liveHeap_ctor_sc_u8_d hinv hc hk hfit
  rw [← show 8 + off = 8 + objs.length * 8 + k by omega] at hR
  exact ⟨(sc[k]'hk).toBitVec, R, hR, hQ _⟩

private theorem liveCInfo_to_cval_p4 {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {ci : BitVec 64} {cinfo : LkConstInfo}
    (hci : LiveCInfoIn H ci cinfo) (hRci : RcReachMs R_env R H ci) :
    ∃ (tag : Nat) (vp cvp np lpp typ : BitVec 64) (vobjs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vobjs) vsc ∧
      LkTwoZoneCtor H LkPersistMap.empty cvp 0 [np, lpp, typ] [] ∧
      LiveNameIn H np cinfo.toConstantVal.name ∧ RcReachMs R_env R H np ∧
      LiveLpsIn H lpp cinfo.toConstantVal.levelParams ∧ RcReachMs R_env R H lpp ∧
      LiveExprIn H typ cinfo.toConstantVal.type ∧ RcReachMs R_env R H typ := by
  have mk : ∀ {tag : Nat} {vp cvp : BitVec 64} {vobjs : List (BitVec 64)} {vsc : List UInt8}
      {cv : LkConstantVal},
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] →
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vobjs) vsc →
      cv.Realizes H LkPersistMap.empty cvp →
      ∃ (tag' : Nat) (vp' cvp' np lpp typ : BitVec 64) (vo : List (BitVec 64)) (vs : List UInt8),
        LkTwoZoneCtor H LkPersistMap.empty ci tag' [vp'] [] ∧
        LkTwoZoneCtor H LkPersistMap.empty vp' 0 (cvp' :: vo) vs ∧
        LkTwoZoneCtor H LkPersistMap.empty cvp' 0 [np, lpp, typ] [] ∧
        LiveNameIn H np cv.name ∧ RcReachMs R_env R H np ∧
        LiveLpsIn H lpp cv.levelParams ∧ RcReachMs R_env R H lpp ∧
        LiveExprIn H typ cv.type ∧ RcReachMs R_env R H typ := by
    intro tag vp cvp vobjs vsc cv hcCi hcVp hcv
    rcases hcv with ⟨np, lpp, typ, hcCv, hnm, hlps, hty⟩
    have hRvp : RcReachMs R_env R H vp := rcReachMs_child_ctor hRci hcCi (by simp)
    have hRcvp : RcReachMs R_env R H cvp := rcReachMs_child_ctor hRvp hcVp (by simp)
    exact ⟨tag, vp, cvp, np, lpp, typ, vobjs, vsc, hcCi, hcVp, hcCv,
      hnm, rcReachMs_child_ctor hRcvp hcCv (by simp),
      hlps, rcReachMs_child_ctor hRcvp hcCv (by simp),
      hty, rcReachMs_child_ctor hRcvp hcCv (by simp)⟩
  cases cinfo with
  | axInfo v => rcases hci with ⟨vp, hcCi, cvp, hcVp, hcv⟩; exact mk hcCi hcVp hcv
  | defnInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | thmInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | opaqueInfo v => rcases hci with ⟨vp, hcCi, cvp, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | quotInfo v => rcases hci with ⟨vp, hcCi, cvp, hcVp, hcv⟩; exact mk hcCi hcVp hcv
  | inductInfo v =>
    rcases hci with ⟨vp, hcCi, _, cvp, _, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | ctorInfo v =>
    rcases hci with ⟨vp, hcCi, cvp, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv
  | recInfo v =>
    rcases hci with ⟨vp, hcCi, cvp, _, _, _, _, _, _, hcVp, hcv, _⟩; exact mk hcCi hcVp hcv

private theorem liveCInfo_isKind_p4 {rt : BitVec 64} {H : LkHeapMap} {ci : BitVec 64}
    {cinfo : LkConstInfo} {k : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ci cinfo)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → match k.toNat with
        | 1 => ∃ dv, cinfo = .defnInfo dv
        | 5 => ∃ iv, cinfo = .inductInfo iv
        | 6 => ∃ cv, cinfo = .ctorInfo cv
        | 7 => ∃ rv, cinfo = .recInfo rv
        | _ => True) → Q (r, ()) m) :
    lkCinfoIsKindSpec k (ci, ()) m Q X := by
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  have go : ∀ {tag : Nat} {vp : BitVec 64},
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] →
      (tag = k.toNat → match k.toNat with
        | 1 => ∃ dv, cinfo = .defnInfo dv
        | 5 => ∃ iv, cinfo = .inductInfo iv
        | 6 => ∃ cv, cinfo = .ctorInfo cv
        | 7 => ∃ rv, cinfo = .recInfo rv
        | _ => True) →
      if isTaggedScalar ci then Q (if (ci >>> 1#64).setWidth 32 == k then 1#32 else 0#32, ()) m
      else ∃ hdr R, (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
        Q (if hdr.tag.setWidth 32 == k then 1#32 else 0#32, ()) m := by
    intro tag vp hc hmatch
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by simp [hc.2.1])]
    refine ⟨hdr, _, by fperm hmC, hQ _ fun hr0 => ?_⟩
    by_cases heq : (hdr.tag.setWidth 32 == k) = true
    · have hEqBv : hdr.tag.setWidth 32 = k := beq_iff_eq.mp heq
      have hEqNat : tag = k.toNat := by
        rw [← htag, ← hEqBv, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]
      exact hmatch hEqNat
    · rw [ite_eq_right heq] at hr0; exact absurd rfl hr0
  cases cinfo with
  | axInfo _ => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; trivial
  | defnInfo dv => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; exact ⟨dv, rfl⟩
  | thmInfo _ => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; trivial
  | opaqueInfo _ => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; trivial
  | quotInfo _ => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; trivial
  | inductInfo iv => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; exact ⟨iv, rfl⟩
  | ctorInfo cv => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; exact ⟨cv, rfl⟩
  | recInfo rv => rcases hci with ⟨vp, hc, _⟩; exact go hc fun h => by rw [← h]; exact ⟨rv, rfl⟩

private theorem liveNatIn_to_lkNatSatValAt_p4 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {n : Nat} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n) :
    lkNatSatValAt p (lkNatToU64Sat n) m := by
  intro Q X hQ
  dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hle, rfl⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp', _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := isTaggedScalar_lkBox _
    rw [ite_eq_left hsc]
    have hMod : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
    have hUn : lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
      lkBox_unbox_small _ (by rw [hMod]; exact hle)
    have hSat : lkNatToU64Sat n = BitVec.ofNat 64 n := by
      unfold lkNatToU64Sat; rw [ite_eq_left (by unfold lkMaxSmallNat at hle; omega)]
    rw [hUn, ← hSat]; exact hQ
  · obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar p = false := by
      rcases hinv with ⟨F0, hsep⟩
      obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
      rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
      have ho := hobj p e hHp; exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
    rw [ite_eq_right (by simp [hns])]
    obtain ⟨R0, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
    exact ⟨e, mpA, mpS, mpD, ls, lc, R0, hpay, hpayWf, hmd, hms, hpos, htop, hmE, hval ▸ hQ⟩
  · cases hp'

private theorem heapReach_trans_eq_p4 {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (ha : HeapReach H S a) (hb : HeapReach H (fun p => p = a) b) : HeapReach H S b := by
  induction hb with
  | root hr => subst hr; exact ha
  | step _ hedge ih => exact TwoZoneReach.step ih hedge

private theorem lkBinderPeelAt_of_liveExpr_p4 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (k : Nat) (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ out : Option (BitVec 64), lkBinderPeelAt k p out m ∧
        (out = none ↔ lkPeelBindersPure k e = none) ∧
        ∀ ep, out = some ep → ∃ e', lkPeelBindersPure k e = some e' ∧
          LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep
  | 0, p, e, he =>
    ⟨some p, rfl, by simp [lkPeelBindersPure], fun ep h => by
      injection h with hEq; subst hEq; exact ⟨e, rfl, he, TwoZoneReach.root rfl⟩⟩
  | k + 1, p, e, he => by
    have hnon : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
        tag ≠ 7 → tag ≠ 6 → lkPeelBindersPure (k + 1) e = none →
        ∃ out : Option (BitVec 64), lkBinderPeelAt (k + 1) p out m ∧
          (out = none ↔ lkPeelBindersPure (k + 1) e = none) ∧
          ∀ ep, out = some ep → ∃ e', lkPeelBindersPure (k + 1) e = some e' ∧
            LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep := by
      intro tag objs sc hc h7 h6 hnone
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      refine ⟨none, ?_, by simp [hnone], fun _ h => by cases h⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun ha => h7 (by rw [← htag, ha]; rfl))
        (fun hb => h6 (by rw [← htag, hb]; rfl)))]
    cases e with
    | forallE _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_p4 hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨7, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_eq_p4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | lam _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_p4 hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨6, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_eq_p4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | bvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | sort _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | lit _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl

private theorem lkAppHeadConstAt_of_liveExpr_p4 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k p out m ∧
        LiveNameIn H out (lkAppHeadConstNamePure e) ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = p) out) := by
  have go : ∀ {dom : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty dom tag objs sc → tag ≠ 5 → tag ≠ 4 →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k dom out m ∧
        LiveNameIn H out .anonymous ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = dom) out) := by
    intro dom tag objs sc hc h5 h4
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    refine ⟨0, 1#64, ?_, rfl, Or.inl (by decide)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, fun ha => h5 (by rw [← htag, ha]; rfl), ?_⟩
    rw [ite_eq_right (fun ha => h4 (by rw [← htag, ha]; rfl))]
  intro p e; induction e generalizing p with
  | app f _ ihf _ =>
    rintro ⟨fp, ap, hc, hf, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    obtain ⟨k, out, hat, hnm, hsc⟩ := ihf fp hf
    have hEdge : TwoZoneEdge H LkPersistMap.empty p fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    exact ⟨k + 1, out, ⟨h0, hns, hdr, fp, R0, R1, BitVec.eq_of_toNat_eq htag, hhdr,
      by simpa using h1, hat⟩,
      hnm, hsc.imp id (heapReach_trans_eq_p4 (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge))⟩
  | const nm _ =>
    rintro ⟨nmp, usp, hc, hnm, _, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    have htag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq htag
    have hEdge : TwoZoneEdge H LkPersistMap.empty p nmp :=
      Or.inl ⟨4, [nmp, usp], _, hc, List.mem_cons_self⟩
    refine ⟨0, nmp, ?_, hnm, Or.inr (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, by rw [htag4]; decide, ?_⟩
    rw [ite_eq_left htag4]; exact ⟨nmp, R1, by simpa using h1, rfl⟩
  | bvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | fvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | sort _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | lam _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | forallE _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | letE _ _ _ _ _ => rintro ⟨_, _, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | lit _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mdata _ _ => rintro ⟨_, _, hc, _⟩; exact go hc (by decide) (by decide)
  | proj _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)

private theorem msReachClean_recValMajorInduct_ok {cfg : SfTcMemSafeCfg}
    {rawBase extInv Ψ H R A F d k rvP m} {rv : LkRecursorVal} {Q : Post [i64]}
    (hMI : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_rec_val_get_major_induct" lkRecValMajorInductSpec)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m)
    (hrv : rv.Realizes H LkPersistMap.empty rvP)
    (hQ : ∀ nmP nm, LiveNameIn H nmP nm → Q (nmP, ()) m) :
    (sfMpzBoundLeCompiledEnv Ψ) "lk_rec_val_get_major_induct" [i64] [i64] (rvP, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H0, hm0, rfl⟩
  apply hMI
  have hLH := msReach_to_liveHeapInv hm0
  rcases lkRecursorValRealizes_mask_iff.mp hrv with
    ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, hcv, _, hnpp, hnip, hnmp, hnminp, _⟩
  rcases hcv with ⟨cvNm, cvLp, tyP, hcCv, _, _, hty⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨_, _, _, hfldCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
  obtain ⟨Rc, hRc⟩ := hfld 0 (by simp)
  obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp)
  obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp)
  obtain ⟨Rt, hRt⟩ := hfldCv 2 (by simp)
  have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
  have oCv24 : cvp + 8#64 + BitVec.ofNat 64 (8 * 2) = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := lkNatToU64Sat rv.numParams
  let u2 := lkNatToU64Sat rv.numMotives
  let u3 := lkNatToU64Sat rv.numMinors
  let u4 := lkNatToU64Sat rv.numIndices
  obtain ⟨peeled, hpeel, _, hsome⟩ :=
    lkBinderPeelAt_of_liveExpr_p4 hLH (u1 + u2 + u3 + u4).toNat tyP rv.toConstantVal.type hty
  refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cvp, tyP, R1, R2, R3, R4, Rc, Rt,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4,
    liveNatIn_to_lkNatSatValAt_p4 hLH hnpp, liveNatIn_to_lkNatSatValAt_p4 hLH hnmp,
    liveNatIn_to_lkNatSatValAt_p4 hLH hnminp, liveNatIn_to_lkNatSatValAt_p4 hLH hnip,
    by simpa using hRc, by simpa [oCv24] using hRt, peeled, hpeel, ?_⟩
  cases peeled with
  | none => exact hQ 1#64 .anonymous rfl
  | some ep =>
    dsimp only
    obtain ⟨eE, _, hep, _⟩ := hsome ep rfl
    have hnonBind : ∀ {tag objs sc}, LkTwoZoneCtor H0 LkPersistMap.empty ep tag objs sc →
        tag ≠ 7 → tag ≠ 6 →
        if ep = 0#64 ∨ isTaggedScalar ep = true then Q (1#64, ()) m
        else ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr ep hdr ⋆ Re) m ∧
          if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
            ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
              (cell64 (ep + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧ Q (out, ()) m
          else Q (1#64, ()) m := by
      intro tag objs sc hce h7 h6
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
        (fun h' => h6 (by rw [← htag, h']; rfl)))]
      exact hQ 1#64 .anonymous rfl
    cases eE with
    | forallE _ dom _ _ =>
      rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, _⟩ := lkAppHeadConstAt_of_liveExpr_p4 hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat,
        hQ out _ (liveNameIn_mask_iff.mpr hnmOut)⟩
    | lam _ dom _ _ =>
      rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, _⟩ := lkAppHeadConstAt_of_liveExpr_p4 hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat,
        hQ out _ (liveNameIn_mask_iff.mpr hnmOut)⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | const _ _ | app _ _ | mdata _ _ =>
      rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | proj _ _ _ => rcases hep with ⟨_, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | letE _ _ _ _ _ =>
      rcases hep with ⟨_, _, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)

private theorem msReachClean_recValMajorIdx_ok {cfg : SfTcMemSafeCfg}
    {rawBase extInv Ψ H R A F d k rvP m} {rv : LkRecursorVal} {Q : Post [i64]}
    (hIdx : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_rec_val_get_major_idx" lkRecValMajorIdxSpec)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m)
    (hrv : rv.Realizes H LkPersistMap.empty rvP)
    (hQ : ∀ idx : BitVec 64,
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 →
        idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices) → Q (idx, ()) m) :
    (sfMpzBoundLeCompiledEnv Ψ) "lk_rec_val_get_major_idx" [i64] [i64] (rvP, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H0, hm0, rfl⟩
  apply hIdx
  have hLH := msReach_to_liveHeapInv hm0
  rcases lkRecursorValRealizes_mask_iff.mp hrv with
    ⟨_, _, npp, nip, nmp, nminp, _, hc, _, _, hnpp, hnip, hnmp, hnminp, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp)
  have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := lkNatToU64Sat rv.numParams
  let u2 := lkNatToU64Sat rv.numMotives
  let u3 := lkNatToU64Sat rv.numMinors
  let u4 := lkNatToU64Sat rv.numIndices
  refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4,
    liveNatIn_to_lkNatSatValAt_p4 hLH hnpp, liveNatIn_to_lkNatSatValAt_p4 hLH hnmp,
    liveNatIn_to_lkNatSatValAt_p4 hLH hnminp, liveNatIn_to_lkNatSatValAt_p4 hLH hnip,
    hQ (u1 + u2 + u3 + u4) fun hlt => ?_⟩
  have h1e : u1.toNat = rv.numParams := by
    dsimp only [u1, lkNatToU64Sat]
    rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2e : u2.toNat = rv.numMotives := by
    dsimp only [u2, lkNatToU64Sat]
    rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h3e : u3.toNat = rv.numMinors := by
    dsimp only [u3, lkNatToU64Sat]
    rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h4e : u4.toNat = rv.numIndices := by
    dsimp only [u4, lkNatToU64Sat]
    rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
    rw [BitVec.toNat_add, h1e, h2e, Nat.mod_eq_of_lt (by omega)]
  have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
    rw [BitVec.toNat_add, h12, h3e, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h123, h4e, Nat.mod_eq_of_lt (by omega)]

public section

/-! ## 3. Complete Part 4/4 (`TcMsEnvOps`) Discharge (`41/41` Fields) -/

/-- **Parametric Part 4/4 (`TcMsEnvOps`, ALL `41/41` Fields)** on closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` over `SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv`! -/
theorem sfMpzBoundLe_envOps_compiled_rawExt (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop) (Ψ : CodeSpecEnv) :
    TcMsEnvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv) (sfMpzBoundLeCompiledEnv Ψ) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hW := sfAssemblyCore_whnfRecCompiledSpecs Ψ
  have hE := sfAssemblyCore_extraCompiledSpecs Ψ
  have hNR := sfFullCompiledTcEnv_algNatRec Ψ
  refine
    { envFind_ok := fun hm henvP hnm hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_envFindRt
        dsimp only [lkSfEnvFindRtLocalSpec]
        exact msReach_envFindLocal_spec hm0 henvP (liveNameIn_mask_iff.mp hnm) fun ci hci =>
          hQ ci fun hci0 =>
            let ⟨cinfo, hlive, hRci, _, hfind⟩ := hci hci0
            ⟨cinfo, liveCInfoIn_mask_iff.mpr hlive, rcReachMs_mask_iff.mpr hRci,
              fun rv hEq => cfg.recArityLt _ rv (hEq ▸ hfind)⟩
      isQuotInit_ok := fun {H R A F d k envP m Q} hm henvP hQ => by
        rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, _, _, _, ngPfx, ngIdx, _, _, _, _, _,
          _, hmEnv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hmem⟩, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hLower.hQuot
        obtain ⟨R4, hR4⟩ := henvP
        have henvEq : envP = cfg.envP := by
          unfold msTcFixedMem at hmem
          exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
        subst henvEq
        obtain ⟨Fe, hEqM⟩ : ∃ Fe, (Eq mEnv ⋆ Fe) m := ⟨_, by fperm hmem⟩
        have hCovM : (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
          sep_mono (fun _ h => h ▸ hmEnv.1) hEqM
        have hEnvM : (lkEnvLiveMem H_real cfg.envP cfg.lkenv ⋆ Fe) m :=
          sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
        exact lkEnvLiveMem_to_isQuotInit hEnvM fun qi _ => hQ qi
      listLength_lps_ok := fun hm hlps hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hW.has_listLength _ _ _ _
          ⟨_, liveList_lkListChainAt (msReach_to_liveHeapInv hm0) (liveLpsIn_mask_iff.mp hlps),
            hQ _⟩
      listLength_lvls_ok := fun hm hlvls hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hW.has_listLength _ _ _ _
          ⟨_, liveList_lkListChainAt (msReach_to_liveHeapInv hm0) (liveLvlsIn_mask_iff.mp hlvls),
            hQ _⟩
      listHead_lps_ok := fun {H R A F d k p nm rest m Q} hm hcons hRp hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hRtCore.listHead_has
        rcases liveLpsIn_mask_iff.mp hcons with ⟨hp, tp, hc, hh, _⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
        obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
        exact ⟨hp, R0, by simpa using hR0, hQ hp (liveNameIn_mask_iff.mpr hh)
          (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRp) hc (by simp)))⟩
      listTail_lps_ok := fun {H R A F d k p nm rest m Q} hm hcons hRp hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hRtCore.listTail_has
        rcases liveLpsIn_mask_iff.mp hcons with ⟨hp, tp, hc, _, htl⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
        obtain ⟨R0, hR0⟩ := hfld 1 (by simp)
        have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨tp, R0, by simpa [h16] using hR0, hQ tp (liveLpsIn_mask_iff.mpr htl)
          (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRp) hc (by simp)))⟩
      listHead_lvls_ok := fun {H R A F d k p u rest m Q} hm hcons hRp hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hRtCore.listHead_has
        rcases liveLvlsIn_mask_iff.mp hcons with ⟨hp, tp, hc, hh, _⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
        obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
        exact ⟨hp, R0, by simpa using hR0, hQ hp (liveLevelIn_mask_iff.mpr hh)
          (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRp) hc (by simp)))⟩
      listTail_lvls_ok := fun {H R A F d k p u rest m Q} hm hcons hRp hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hRtCore.listTail_has
        rcases liveLvlsIn_mask_iff.mp hcons with ⟨hp, tp, hc, _, htl⟩
        obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
        obtain ⟨R0, hR0⟩ := hfld 1 (by simp)
        have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨tp, R0, by simpa [h16] using hR0, hQ tp (liveLvlsIn_mask_iff.mpr htl)
          (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRp) hc (by simp)))⟩
      cinfoLparams_ok := fun hm hci hRci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_cinfoLparams
        have hinv := msReach_to_liveHeapInv hm0
        obtain ⟨_, vp, cvp, _, lpp, _, _, _, hcCi, hcVp, hcCv, _, _, hlps, hRlps, _, _⟩ :=
          liveCInfo_to_cval_p4 (liveCInfoIn_mask_iff.mp hci) (rcReachMs_mask_iff.mp hRci)
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 1 (by simp)
        have h16 : cvp + 8#64 + 8#64 = cvp + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨vp, cvp, lpp, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa [h16] using h3,
          hQ lpp (liveLpsIn_mask_iff.mpr hlps) (rcReachMs_mask_iff.mpr hRlps)⟩
      cinfoType_ok := fun hm hci hRci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_cinfoType
        have hinv := msReach_to_liveHeapInv hm0
        obtain ⟨_, vp, cvp, _, _, typ, _, _, hcCi, hcVp, hcCv, _, _, _, _, hty, hRty⟩ :=
          liveCInfo_to_cval_p4 (liveCInfoIn_mask_iff.mp hci) (rcReachMs_mask_iff.mp hRci)
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 2 (by simp)
        have h24 : cvp + 8#64 + 16#64 = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨vp, cvp, typ, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa [h24] using h3,
          hQ typ (liveExprIn_mask_iff.mpr hty) (rcReachMs_mask_iff.mpr hRty)⟩
      cinfoName_ok := fun hm hci hRci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_cinfoName
        have hinv := msReach_to_liveHeapInv hm0
        obtain ⟨_, vp, cvp, np, _, _, _, _, hcCi, hcVp, hcCv, hnm, hRnm, _, _, _, _⟩ :=
          liveCInfo_to_cval_p4 (liveCInfoIn_mask_iff.mp hci) (rcReachMs_mask_iff.mp hRci)
        obtain ⟨R1, h1⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCi).2.2.2 0 (by simp)
        obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcVp).2.2.2 0 (by simp)
        obtain ⟨R3, h3⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcCv).2.2.2 0 (by simp)
        exact ⟨vp, cvp, np, R1, R2, R3, by simpa using h1, by simpa using h2,
          by simpa using h3, hQ np (liveNameIn_mask_iff.mpr hnm) (rcReachMs_mask_iff.mpr hRnm)⟩
      cinfoHints_ok := fun {H R A F d k ci cinfo m Q} hm hci _ hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_cinfoHints
        have hinv := msReach_to_liveHeapInv hm0
        have hci0 := liveCInfoIn_mask_iff.mp hci
        dsimp only [lkCinfoHintsSpec]
        cases cinfo with
        | defnInfo dv =>
          rcases hci0 with ⟨vp, hcCi, cvp, valp, hp, ap, hcDv, _, _, hhints, _⟩
          obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hinv hcCi
          obtain ⟨R1, h1⟩ := hfCi 0 (by simp)
          obtain ⟨R2, h2⟩ := (lkLiveHeapInv_ctor_hdr_field hinv hcDv).2.2.2 2 (by simp)
          have h24 : vp + 8#64 + 16#64 = vp + 24#64 := by rw [BitVec.add_assoc]; rfl
          refine ⟨hns, hdr, R0, hhdr, ?_⟩
          rw [ite_eq_left (BitVec.eq_of_toNat_eq htag)]
          exact ⟨vp, hp, R1, R2, by simpa using h1, by simpa [h24] using h2,
            hQ hp dv.hints (lkRedHintsRealizes_mask_iff.mpr hhints)⟩
        | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _
        | recInfo _ =>
          rcases hci0 with ⟨vp, hcCi, _⟩
          obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hcCi
          refine ⟨hns, hdr, R0, hhdr, ?_⟩
          rw [ite_eq_right (fun h => by
            have htn := congrArg BitVec.toNat h; rw [htag] at htn; cases htn)]
          exact hQ 1#64 .opaqueHint rfl
      cinfoIsUnsafe_ok := fun hm hci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hE.has_cinfoIsUnsafe _ _ _ _
          (liveHeap_cinfoIsUnsafe_d (msReach_to_liveHeapInv hm0) (liveCInfoIn_mask_iff.mp hci) hQ)
      cinfoIsDefn_ok := fun hm hci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hE.has_cinfoIsDefn _ _ _ _
          (liveCInfo_isKind_p4 (msReach_to_liveHeapInv hm0) (liveCInfoIn_mask_iff.mp hci) hQ)
      cinfoIsInduct_ok := fun hm hci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hW.has_cinfoIsInduct _ _ _ _
          (liveCInfo_isKind_p4 (msReach_to_liveHeapInv hm0) (liveCInfoIn_mask_iff.mp hci) hQ)
      cinfoIsCtor_ok := fun hm hci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hW.has_cinfoIsCtor _ _ _ _
          (liveCInfo_isKind_p4 (msReach_to_liveHeapInv hm0) (liveCInfoIn_mask_iff.mp hci) hQ)
      cinfoIsRec_ok := fun hm hci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hW.has_cinfoIsRec _ _ _ _
          (liveCInfo_isKind_p4 (msReach_to_liveHeapInv hm0) (liveCInfoIn_mask_iff.mp hci) hQ)
      cinfoVal_ok := fun {H R A F d k ci cinfo m Q} hm hci hRci hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_cinfoVal
        have hinv := msReach_to_liveHeapInv hm0
        have hci0 := liveCInfoIn_mask_iff.mp hci
        have hRci0 := rcReachMs_mask_iff.mp hRci
        cases cinfo with
        | defnInfo dv =>
          rcases hci0 with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_p4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor hRci0 hc (by simp)))
              (fun _ h => by cases h; exact lkDefinitionValRealizes_mask_iff.mpr hv)
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
        | inductInfo iv =>
          rcases hci0 with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_p4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor hRci0 hc (by simp)))
              (fun _ h => by cases h)
              (fun _ h => by cases h; exact lkInductiveValRealizes_mask_iff.mpr hv)
              (fun _ h => by cases h) (fun _ h => by cases h))
        | ctorInfo cv =>
          rcases hci0 with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_p4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor hRci0 hc (by simp)))
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h; exact lkConstructorValRealizes_mask_iff.mpr hv)
              (fun _ h => by cases h))
        | recInfo rv =>
          rcases hci0 with ⟨vp, hc, hv⟩
          exact liveCtor_fieldGet_p4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor hRci0 hc (by simp)))
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h; exact lkRecursorValRealizes_mask_iff.mpr hv))
        | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ =>
          rcases hci0 with ⟨vp, hc, _⟩
          exact liveCtor_fieldGet_p4 hinv hc (idx := 0) (by simp) (by decide)
            (hQ vp (rcReachMs_mask_iff.mpr (rcReachMs_child_ctor hRci0 hc (by simp)))
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h))
      defnValSafety_ok := fun hm hdv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_defnValSafety
        rcases lkDefinitionValRealizes_mask_iff.mp hdv with ⟨_, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_p4 (msReach_to_liveHeapInv hm0) hc (k := 0) (by simp) (by simp)
          (by simp) hQ
      inductValCtors_ok := fun hm hiv hRiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_inductValCtors
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, _, _, _, _, cp, _, hc, _, _, _, _,
          hctors, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 4) (by simp) (by decide)
          (hQ cp (liveLpsIn_mask_iff.mpr hctors)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRiv) hc (by simp))))
      inductValHasProj_ok := fun hm hiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_indHasProjs
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_p4 (msReach_to_liveHeapInv hm0) hc (k := 4) (by simp) (by simp)
          (by simp) hQ
      inductValNparams_ok := fun hm hiv hRiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_indNparams
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, _, npp, _, _, _, _, hc, _, hnp, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 1) (by simp) (by decide)
          (hQ npp (liveNatIn_mask_iff.mpr hnp)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRiv) hc (by simp))))
      inductValHasEta_ok := fun hm hiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_inductValHasEta
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_p4 (msReach_to_liveHeapInv hm0) hc (k := 5) (by simp) (by simp)
          (by simp) hQ
      inductValHasLargeElim_ok := fun hm hiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_inductValHasLargeElim
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_p4 (msReach_to_liveHeapInv hm0) hc (k := 6) (by simp) (by simp)
          (by simp) hQ
      ctorValInduct_ok := fun hm hcv hRcv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_ctorValInduct
        rcases lkConstructorValRealizes_mask_iff.mp hcv with ⟨_, ip, _, _, _, hc, _, hind, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 1) (by simp) (by decide)
          (hQ ip (liveNameIn_mask_iff.mpr hind)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRcv) hc (by simp))))
      ctorValNparams_ok := fun hm hcv hRcv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_ctorValNparams
        rcases lkConstructorValRealizes_mask_iff.mp hcv with ⟨_, _, _, npp, _, hc, _, _, _, hnp, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 3) (by simp) (by decide)
          (hQ npp (liveNatIn_mask_iff.mpr hnp)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRcv) hc (by simp))))
      ctorValNfields_ok := fun hm hcv hRcv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_ctorValNfields
        rcases lkConstructorValRealizes_mask_iff.mp hcv with ⟨_, _, _, _, nfp, hc, _, _, _, _, hnf⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 4) (by simp) (by decide)
          (hQ nfp (liveNatIn_mask_iff.mpr hnf)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRcv) hc (by simp))))
      ctorGet_inductCval_ok := fun hm hiv hRiv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has
        rcases lkInductiveValRealizes_mask_iff.mp hiv with ⟨_, cvp, _, _, _, _, _, hc, hcv, _⟩
        exact liveCtor_ctorGetSpec (msReach_to_liveHeapInv hm0) hc (i := 0) (by simp) (by decide)
          (hQ cvp (lkConstantValRealizes_mask_iff.mpr hcv)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRiv) hc (by simp))))
      cvalName_ok := fun hm hcv hRcv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_cvalName
        rcases lkConstantValRealizes_mask_iff.mp hcv with ⟨np, _, _, hc, hnm, _, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 0) (by simp) (by decide)
          (hQ np (liveNameIn_mask_iff.mpr hnm)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRcv) hc (by simp))))
      recValRules_ok := fun hm hrv hRrv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recValRules
        rcases lkRecursorValRealizes_mask_iff.mp hrv with ⟨_, _, _, _, _, _, rp, hc, _, _, _, _, _,
          _, hrs⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 6) (by simp) (by decide)
          (hQ rp (lkRecRuleListRealizes_mask_iff.mpr hrs)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrv) hc (by simp))))
      recValMajorInduct_ok := fun hm hrv _ hQ =>
        msReachClean_recValMajorInduct_ok (sfMpzBoundLe_lift_asm hW.has_recValMajorInduct) hm hrv hQ
      recValMajorIdx_ok := fun hm hrv hQ =>
        msReachClean_recValMajorIdx_ok (sfMpzBoundLe_lift_asm hW.has_recValMajorIdx) hm hrv hQ
      recValK_ok := fun hm hrv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recValK
        rcases lkRecursorValRealizes_mask_iff.mp hrv with ⟨_, _, _, _, _, _, _, hc, _⟩
        exact liveCtor_scalarU8Get_p4 (msReach_to_liveHeapInv hm0) hc (k := 0) (by simp) (by simp)
          (by simp) hQ
      recValNparams_ok := fun hm hrv hRrv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recValNparams
        rcases lkRecursorValRealizes_mask_iff.mp hrv with ⟨_, _, npp, _, _, _, _, hc, _, _, hnp, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 2) (by simp) (by decide)
          (hQ npp (liveNatIn_mask_iff.mpr hnp)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrv) hc (by simp))))
      recValNmotives_ok := fun hm hrv hRrv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recValNmotives
        rcases lkRecursorValRealizes_mask_iff.mp hrv with ⟨_, _, _, _, nmp, _, _, hc, _, _, _, _,
          hnm, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 4) (by simp) (by decide)
          (hQ nmp (liveNatIn_mask_iff.mpr hnm)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrv) hc (by simp))))
      recValNminors_ok := fun hm hrv hRrv hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recValNminors
        rcases lkRecursorValRealizes_mask_iff.mp hrv with ⟨_, _, _, _, _, nminp, _, hc, _, _, _, _,
          _, hnmin, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 5) (by simp) (by decide)
          (hQ nminp (liveNatIn_mask_iff.mpr hnmin)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrv) hc (by simp))))
      getRecRuleFor_ok := fun {H R A F d k rvP rv major majorE m Q} hm hrv hRrv hmaj hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_full hNR.2.2.2.2.1
        have hTcPool : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
          rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
          unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
        exact lkAlg_getRecRuleFor_live (msReach_to_liveHeapInv hm0) (msReach_to_mpzBound hm0)
          hTcPool (lkRecursorValRealizes_mask_iff.mp hrv) (liveExprIn_mask_iff.mp hmaj)
          fun rP hrP _ => hQ rP fun hr0 =>
            let ⟨rV, _, _, hrl, _, hreach, _⟩ := hrP hr0
            ⟨rV, lkRecursorRuleRealizes_mask_iff.mpr hrl,
              rcReachMs_mask_iff.mpr (heapReach_trans_eq_p4 (rcReachMs_mask_iff.mp hRrv) hreach)⟩
      recRuleNfields_ok := fun hm hrl hRrl hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recRuleNfields
        rcases lkRecursorRuleRealizes_mask_iff.mp hrl with ⟨_, nfp, _, hc, _, hnf, _⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 1) (by simp) (by decide)
          (hQ nfp (liveNatIn_mask_iff.mpr hnf)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrl) hc (by simp))))
      recRuleRhs_ok := fun hm hrl hRrl hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hW.has_recRuleRhs
        rcases lkRecursorRuleRealizes_mask_iff.mp hrl with ⟨_, _, rp, hc, _, _, hrhs⟩
        exact liveCtor_fieldGet_p4 (msReach_to_liveHeapInv hm0) hc (idx := 2) (by simp) (by decide)
          (hQ rp (liveExprIn_mask_iff.mpr hrhs)
            (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRrl) hc (by simp))))
      rhCompare_ok := fun hm ha hb hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_rhCompare
        have hinv := msReach_to_liveHeapInv hm0
        exact ⟨_, _, liveRh_lkRhValAt hinv (lkRedHintsRealizes_mask_iff.mp ha),
          liveRh_lkRhValAt hinv (lkRedHintsRealizes_mask_iff.mp hb), hQ _⟩
      rhIsRegular_ok := fun {H R A F d k a rhA m Q} hm ha hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        apply sfMpzBoundLe_lift_asm hE.has_rhIsRegular
        have hinv := msReach_to_liveHeapInv hm0
        have ha0 := lkRedHintsRealizes_mask_iff.mp ha
        dsimp only [lkRhIsTagSpec, lkObjTagSpec]
        match rhA, ha0 with
        | .opaqueHint, ha1 =>
          have ha1' : a = 1#64 := ha1; subst ha1'
          rw [ite_eq_left (by decide)]; exact hQ _
        | .abbrevHint, ha3 =>
          have ha3' : a = 3#64 := ha3; subst ha3'
          rw [ite_eq_left (by decide)]; exact hQ _
        | .regularHint _, hc =>
          obtain ⟨_, hns, ⟨hdr, Re, hhdr, _⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
          rw [ite_eq_right (by rw [hns]; decide)]
          exact ⟨hdr, Re, hhdr, hQ _⟩ }

/-- **Complete Part 4/4 (`TcMsEnvOps`, ALL `36/36` Fields)** on closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` over `SfTcMemSafeInvAtMemReachClean cfg Ψ`! -/
theorem sfMpzBoundLe_envOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMsEnvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) :=
  sfMpzBoundLe_envOps_compiled_rawExt cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ) Ψ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkRedHintsRealizes_mask_iff
#assert_std3 lkConstantValRealizes_mask_iff
#assert_std3 lkDefinitionValRealizes_mask_iff
#assert_std3 lkInductiveValRealizes_mask_iff
#assert_std3 lkConstructorValRealizes_mask_iff
#assert_std3 lkRecursorRuleRealizes_mask_iff
#assert_std3 lkRecRuleListRealizes_mask_iff
#assert_std3 lkRecursorValRealizes_mask_iff
#assert_std3 liveCInfoIn_mask_iff
#assert_std3 msReach_envFindLocal_spec
#assert_std3 sfMpzBoundLe_envOps_compiled_rawExt
#assert_std3 sfMpzBoundLe_envOps_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
