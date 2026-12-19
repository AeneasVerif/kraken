/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Structural `DefEq` Base (`UnivTcDefEqStructCastBWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for Wave-D Worker `SF-D5a`
lifting ALL `8/8` structural/binding/app/args/unit-like/eta `DefEq` WPs directly onto `SF-C2`'s
19-rule `IsDefEqCastB` + `TcDefEqPairCastB` + `TcCastMeta` + `LkExprLevelsBound` + polymorphic
`Frame : Type` + heap-indexed `BorrowStepH` / `FreshOwnedH` / `LkLctxScopeExtH` / `LkRcAcc`:

1. **Polymorphic Frame Lens (`TcFrameOps`), Scratch Framing, & `FreshOwnedBagH` / `LkRcAcc`**:
   - `TcFrameOps Frame` (`tcFrameOps_id`, `tcFrameOps_prod_fst`, `tcFrameOps_prod_snd`) lifts
     `SF-2c`'s `u64VecFrame` / `objVecFrame` (`u64VecFrameF` / `objVecFrameF`) to arbitrary
     polymorphic `Frame : Type`!
   - `ListBagSub`, `FreshOwnedBagH H0 Hcur S own`, & `ConsumingStepListH S H H' consumed r`:
     multiset-based handle-bag algebra closing arbitrary-order `lk_dec`, `objVecFree`, consuming
     constructors (`mk_app`, `mk_lam`, `mk_proj`, `mk_app_slice`), and `mScopedLctxExit`
     (`LkLctxScopeExtH`) cleanly back to `BorrowStepH` / `FreshOwnedH`!
   - `lkRcAcc_drop_to_decDropSafe`: directly connects `UnivTcWhnfDeepWpBase.LkRcAcc` +
     `lkRcAcc_drop_oom_safe` into `LkDecDropSafe`!
2. **19-Rule `IsDefEqCastB` Structural Metatheory (`TcDefEqStructCastBMeta`)**:
   - Reuses `TcEnvMetaCastInv`'s both-endpoint `λ`-inversion (`DefEqsLamInvCastB`,
     `isDefEqCastB_lam_inv_both`, `isDefEqCastB_lam_inv`) across all 19 rules of `IsDefEqCastB`,
   - Lifts `IsUnitLikeCastB.of_forall_eq`, `PiSpineBoundCastB`, `WhnfPiExposedCastB`,
     `UnitFieldTeleCastB`, `vExpr_app_bvar0_hasTypeCastB`, `vExpr_eta_step_castB`,
     `vExpr_eta_symm_step_castB`, `apps_hasTypeCastB_inv`, `trExprCohSub_foldl_app`,
     `trExprS_stripMData_sort`, `trExprS_noProj_of_empty`, and `trExprCohSub_of_all_coh`,
   - Defines `TcDefEqStructCastBMeta` extending `TcCastMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcAcc rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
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
    throwError "SingleFile.UnivTcDefEqStructCastBWpBase leaked arch imports: {arch.toList}"

private theorem heapReach_idem_sub_cb {H : LkHeapMap} {S0 S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hsub : ∀ p, S0 p → S p) {q : BitVec 64}
    (hq : HeapReach H S0 q) : S q := by
  induction hq with
  | root h0 => exact hsub _ h0
  | step _ hch ih => exact hcl _ _ ih hch

private theorem lkDecStep_anti_cb {S1 S2 : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S1 p → S2 p) (h : LkDecStep S2 o H H') : LkDecStep S1 o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

private theorem inst_bvar0_liftN1_cb (e : VExpr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    by_cases h1 : i < k
    · have h2 : ¬ (k + 1 ≤ i) := by omega
      simp [VExpr.liftN, VExpr.inst, h1, h2]
    · by_cases h2 : i = k
      · subst h2; have h3 : ¬ (i + 1 ≤ i) := by omega
        simp [VExpr.liftN, VExpr.inst, h3]
      · have h3 : k + 1 ≤ i := by omega
        have h4 : ¬ (i + 1 < k) := by omega
        have h5 : i + 1 ≠ k := by omega
        simp [VExpr.liftN, VExpr.inst, h3, h4, h5]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.inst, ihf, iha]
  | lam ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]
  | forallE ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]

private theorem list_count_split_cb {xs : List (BitVec 64)} {r : BitVec 64}
    (hpos : 0 < xs.count r) :
    ∃ a b, xs = a ++ r :: b ∧ ∀ x, (a ++ b).count x + (if x = r then 1 else 0) = xs.count x := by
  have hmem : r ∈ xs := List.count_pos_iff.mp hpos
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
  refine ⟨a, b, rfl, fun x => ?_⟩
  by_cases hxr : x = r
  · subst hxr; simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
  · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
    simp only [List.count_append, List.count_cons, hne, hxr, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem lkDecChildOomPost_untouched {H0 : LkHeapMap} {o : BitVec 64}
    {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hsub : ∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H_heap p = some obj)
    (hcR : c ≠ 0#64 → isTaggedScalar c = false → HeapReach H0 (fun q => q = o) c)
    (himp : ∀ H' Q' Hq',
      (∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H' p = some obj) →
      (∀ q ∈ Q', HeapReach H0 (fun x => x = o) q) →
      (∀ q oq, Hq' q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay) →
      P1 H' Q' Hq' → P2 H' Q' Hq')
    (hQ : ∀ q ∈ Q, HeapReach H0 (fun x => x = o) q)
    (hHq : ∀ q oq, Hq q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay)
    (hHp0 : ∀ p op, H_heap p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay)
    (h : LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c P1) :
    LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ _ hsub hQ hHq h
  · rw [ite_eq_right hsc] at h ⊢
    have hc0 : c ≠ 0#64 := fun heq => hsc (Or.inl heq)
    have hcns : isTaggedScalar c = false := by
      cases ht : isTaggedScalar c with
      | false => rfl
      | true => exact False.elim (hsc (Or.inr ht))
    have hcReach : HeapReach H0 (fun q => q = o) c := hcR hc0 hcns
    dsimp only [LkPersistMap.empty] at h ⊢
    cases hmap : H_heap c with
    | none => rw [hmap] at h; exact False.elim h
    | some eo =>
      rw [hmap] at h; dsimp only at h ⊢
      obtain ⟨o0, ho0, hpay0⟩ := hHp0 c eo hmap
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        refine ⟨himp _ _ _ (fun p obj hp hnr => ?_) (fun q hq => ?_) (fun q oq hoq => ?_) h.1,
          himp _ _ _ (fun p obj hp hnr => ?_) hQ hHq h.2⟩
        · have hne : p ≠ c := fun heq => hnr (heq ▸ hcReach)
          simp [LkHeapMap.erase, hne, hsub p obj hp hnr]
        · rcases List.mem_append.mp hq with hqm | hqc
          · exact hQ q hqm
          · simp only [List.mem_singleton] at hqc; subst hqc; exact hcReach
        · by_cases hqc : q = c
          · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoq
            subst hoq; exact ⟨o0, ho0, hpay0⟩
          · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hoq; exact hHq q oq hoq
        · have hne : p ≠ c := fun heq => hnr (heq ▸ hcReach)
          simp [LkHeapMap.insert, hne, hsub p obj hp hnr]
      · rw [ite_eq_right hlast] at h ⊢
        refine himp _ _ _ (fun p obj hp hnr => ?_) hQ hHq h
        have hne : p ≠ c := fun heq => hnr (heq ▸ hcReach)
        unfold LkHeapMap.decSharedAt; rw [hmap]
        simp [LkHeapMap.insert, hne, hsub p obj hp hnr]

private theorem lkDecChildrenOomPost_untouched {H0 : LkHeapMap} {o : BitVec 64} :
    ∀ (cs : List (BitVec 64)) {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H_heap p = some obj) →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → HeapReach H0 (fun q => q = o) c) →
      (∀ q ∈ Q, HeapReach H0 (fun x => x = o) q) →
      (∀ q oq, Hq q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay) →
      (∀ p op, H_heap p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay) →
      (∀ H' Q' Hq',
        (∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H' p = some obj) →
        (∀ q ∈ Q', HeapReach H0 (fun x => x = o) q) →
        (∀ q oq, Hq' q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay) →
        (∀ p op, H' p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay) →
        P1 H' Q' Hq' → P2 H' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H_heap Q Hq cs P1 →
      LkDecChildrenOomPost LkPersistMap.empty H_heap Q Hq cs P2
  | [], _, _, _, _, _, hsub, _, hQ, hHq, hHp0, himp, h => himp _ _ _ hsub hQ hHq hHp0 h
  | c :: cs, H_heap, Hq, Q, P1, P2, hsub, hcs, hQ, hHq, hHp0, himp, h => by
    have hHpStep : LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c
        (fun H1 _ _ => ∀ p op, H1 p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay) := by
      unfold LkDecChildOomPost
      by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hsc]; exact hHp0
      · rw [ite_eq_right hsc]; dsimp only [LkPersistMap.empty]
        cases hmap : H_heap c with
        | none =>
          exfalso; dsimp only [LkDecChildrenOomPost] at h; unfold LkDecChildOomPost at h
          rw [ite_eq_right hsc] at h; dsimp only [LkPersistMap.empty] at h
          rw [hmap] at h; exact h
        | some eo =>
          dsimp only; by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hlast]
            refine ⟨fun p op hp => ?_, fun p op hp => ?_⟩
            · by_cases hpc : p = c
              · subst hpc; simp [LkHeapMap.erase] at hp
              · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hHp0 p op hp
            · by_cases hpc : p = c
              · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
                subst hp; exact hHp0 p eo hmap
              · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hHp0 p op hp
          · rw [ite_eq_right hlast]
            intro p op hp; unfold LkHeapMap.decSharedAt at hp; rw [hmap] at hp
            by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
              subst hp; exact hHp0 p eo hmap
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hHp0 p op hp
    have hcomb : LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c
        (fun H1 Q1 Hq1 =>
          (∀ p op, H1 p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay) ∧
          LkDecChildrenOomPost LkPersistMap.empty H1 Q1 Hq1 cs P1) := by
      dsimp only [LkDecChildrenOomPost] at h; unfold LkDecChildOomPost at h hHpStep ⊢
      by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hsc] at h hHpStep ⊢; exact ⟨hHpStep, h⟩
      · rw [ite_eq_right hsc] at h hHpStep ⊢; dsimp only [LkPersistMap.empty] at h hHpStep ⊢
        cases hmap : H_heap c with
        | none => rw [hmap] at h; exact False.elim h
        | some eo =>
          rw [hmap] at h hHpStep; dsimp only at h hHpStep ⊢
          by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hlast] at h hHpStep ⊢
            exact ⟨⟨hHpStep.1, h.1⟩, ⟨hHpStep.2, h.2⟩⟩
          · rw [ite_eq_right hlast] at h hHpStep ⊢; exact ⟨hHpStep, h⟩
    exact lkDecChildOomPost_untouched hsub (hcs c List.mem_cons_self)
      (fun H1 Q1 Hq1 hsub1 hQ1 hHq1 ⟨hHp1, h1⟩ =>
        lkDecChildrenOomPost_untouched cs hsub1
          (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hQ1 hHq1 hHp1 himp h1)
      hQ hHq hHp0 hcomb

private theorem reach_child_of_pay {H0 : LkHeapMap} {o cur : BitVec 64} {eo : LkHeapObj}
    (hwf0 : LkHeapWf H0)
    (hpayWf : ∀ p obj, H0 p = some obj → obj.pay.Wf obj.hdr obj.cap ∧
      (∀ c ∈ obj.pay.children,
        (∃ objs sc, obj.pay = .ctor objs sc) ∨ (∃ arrCap elems, obj.pay = .array arrCap elems)))
    (hcurR : HeapReach H0 (fun q => q = o) cur)
    (hcur0 : H0 cur = some eo) {c : BitVec 64} (hc : c ∈ eo.pay.children) :
    HeapReach H0 (fun q => q = o) c := by
  obtain ⟨hc0, hcns⟩ := hwf0 cur eo hcur0
  obtain ⟨hwfP, hkind⟩ := hpayWf cur eo hcur0
  rcases hkind c hc with ⟨objs, sc, hpay⟩ | ⟨arrCap, elems, hpay⟩
  · rw [hpay] at hc hwfP; dsimp only [LkObjPayload.children, LkObjPayload.Wf] at hc hwfP
    exact TwoZoneReach.step hcurR
      (Or.inl ⟨eo.hdr.tag.toNat, objs, sc,
        ⟨hc0, hcns, Or.inl ⟨eo, hcur0, rfl, hwfP.2.1, hpay⟩⟩, hc⟩)
  · rw [hpay] at hc hwfP; dsimp only [LkObjPayload.children, LkObjPayload.Wf] at hc hwfP
    exact TwoZoneReach.step hcurR
      (Or.inr ⟨elems, ⟨hc0, hcns, Or.inl ⟨eo, arrCap, hcur0, hwfP.1, hpay⟩⟩, hc⟩)

private theorem lkWorklistDropOomSafe_untouched {H0 : LkHeapMap} {o : BitVec 64}
    {Post1 Post2 : LkHeapMap → Prop} (hwf0 : LkHeapWf H0)
    (hpayWf : ∀ p obj, H0 p = some obj → obj.pay.Wf obj.hdr obj.cap ∧
      (∀ c ∈ obj.pay.children,
        (∃ objs sc, obj.pay = .ctor objs sc) ∨ (∃ arrCap elems, obj.pay = .array arrCap elems)))
    (hPost : ∀ H',
      (∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H' p = some obj) →
      Post1 H' → Post2 H') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)},
      HeapReach H0 (fun q => q = o) cur →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      (∀ p obj, H0 p = some obj → ¬ HeapReach H0 (fun q => q = o) p → H_heap p = some obj) →
      (∀ q ∈ Q, HeapReach H0 (fun x => x = o) q) →
      (∀ q oq, Hq q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay) →
      (∀ p op, H_heap p = some op → ∃ o0, H0 p = some o0 ∧ op.pay = o0.pay) →
      LkWorklistDropOomSafe LkPersistMap.empty Post1 steps cur o_cur H_heap Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty Post2 steps cur o_cur H_heap Q Hq
  | 0, cur, o_cur, H_heap, Hq, Q, hcurR, ⟨o0, ho0, hpay0⟩, hsub, hQ, hHq, hHp0, h =>
    lkDecChildrenOomPost_untouched o_cur.pay.children hsub
      (fun c hc _ _ => reach_child_of_pay hwf0 hpayWf hcurR ho0 (hpay0 ▸ hc))
      hQ hHq hHp0
      (fun _ _ _ hsub1 _ _ _ ⟨h1, h2, hp⟩ => ⟨h1, h2, hPost _ hsub1 hp⟩) h
  | k + 1, cur, o_cur, H_heap, Hq, Q, hcurR, ⟨o0, ho0, hpay0⟩, hsub, hQ, hHq, hHp0, h =>
    lkDecChildrenOomPost_untouched o_cur.pay.children hsub
      (fun c hc _ _ => reach_child_of_pay hwf0 hpayWf hcurR ho0 (hpay0 ▸ hc))
      hQ hHq hHp0
      (fun H1 Q1 Hq1 hsub1 hQ1 hHq1 hHp1 h1 => h1.elim
        (fun ⟨hQnil, hHqnil, hp⟩ => Or.inl ⟨hQnil, hHqnil, hPost _ hsub1 hp⟩)
        (fun ⟨Q1', nxt, onxt, hQeq, hHqNxt, hrec⟩ =>
          have hnxtR : HeapReach H0 (fun q => q = o) nxt :=
            hQ1 nxt (by rw [hQeq]; exact List.mem_append_right _ List.mem_cons_self)
          have hQ1' : ∀ q ∈ Q1', HeapReach H0 (fun x => x = o) q := fun q hq =>
            hQ1 q (by rw [hQeq]; exact List.mem_append_left _ hq)
          have hHq1' : ∀ q oq, (Hq1.erase nxt) q = some oq → ∃ o0, H0 q = some o0 ∧ oq.pay = o0.pay
              := fun q oq hoq => by
            by_cases hqn : q = nxt
            · subst hqn; simp [LkHeapMap.erase] at hoq
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hoq; exact hHq1 q oq hoq
          Or.inr ⟨Q1', nxt, onxt, hQeq, hHqNxt,
            lkWorklistDropOomSafe_untouched hwf0 hpayWf hPost k hnxtR (hHq1 nxt onxt hHqNxt)
              hsub1 hQ1' hHq1' hHp1 hrec⟩)) h

private theorem lkDecChildOomPost_stuck {H0 H_heap Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c : BitVec 64} {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hst : ∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H_heap p = some obj)
    (himp : ∀ H' Q' Hq',
      (∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj) →
      P1 H' Q' Hq' → P2 H' Q' Hq')
    (h : LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c P1) :
    LkDecChildOomPost H_heap Hq LkPersistMap.empty Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ _ hst h
  · rw [ite_eq_right hsc] at h ⊢; dsimp only [LkPersistMap.empty] at h ⊢
    cases hmap : H_heap c with
    | none => rw [hmap] at h; exact False.elim h
    | some eo =>
      rw [hmap] at h; dsimp only at h ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        have hne : ∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → p ≠ c := by
          intro p obj hp hsk heq; subst heq
          have h1 := hst p obj hp hsk; rw [hmap] at h1; cases h1
          rw [hsk] at hlast; exact absurd hlast (by decide)
        exact ⟨himp _ _ _ (fun p obj hp hsk => by
            simp [LkHeapMap.erase, hne p obj hp hsk, hst p obj hp hsk]) h.1,
          himp _ _ _ (fun p obj hp hsk => by
            simp [LkHeapMap.insert, hne p obj hp hsk, hst p obj hp hsk]) h.2⟩
      · rw [ite_eq_right hlast] at h ⊢
        refine himp _ _ _ (fun p obj hp hsk => ?_) h
        unfold LkHeapMap.decSharedAt; rw [hmap]
        by_cases hpc : p = c
        · subst p
          have h1 := hst c obj hp hsk; rw [hmap] at h1; cases h1
          have hnoop : lkDecRc1 eo.hdr = eo.hdr := by
            unfold lkDecRc1; rw [hsk, ite_eq_right (by decide), ite_eq_right (by decide)]
          simp [LkHeapMap.insert, hnoop]
        · simp [LkHeapMap.insert, hpc, hst p obj hp hsk]

private theorem lkDecChildrenOomPost_stuck {H0 : LkHeapMap} :
    ∀ (cs : List (BitVec 64)) {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H_heap p = some obj) →
      (∀ H' Q' Hq',
        (∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj) →
        P1 H' Q' Hq' → P2 H' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H_heap Q Hq cs P1 →
      LkDecChildrenOomPost LkPersistMap.empty H_heap Q Hq cs P2
  | [], _, _, _, _, _, hst, himp, h => himp _ _ _ hst h
  | _ :: cs, _, _, _, _, _, hst, himp, h =>
    lkDecChildOomPost_stuck hst
      (fun _ _ _ hst1 h1 => lkDecChildrenOomPost_stuck cs hst1 himp h1) h

private theorem lkWorklistDropOomSafe_stuck {H0 : LkHeapMap} {Post1 Post2 : LkHeapMap → Prop}
    (hPost : ∀ H',
      (∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj) →
      Post1 H' → Post2 H') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)},
      (∀ p obj, H0 p = some obj → obj.hdr.rc = lkRcStuckSt → H_heap p = some obj) →
      LkWorklistDropOomSafe LkPersistMap.empty Post1 steps cur o_cur H_heap Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty Post2 steps cur o_cur H_heap Q Hq
  | 0, _, _, _, _, _, hst, h =>
    lkDecChildrenOomPost_stuck _ hst (fun _ _ _ hst1 ⟨h1, h2, hp⟩ => ⟨h1, h2, hPost _ hst1 hp⟩) h
  | k + 1, _, _, _, _, _, hst, h =>
    lkDecChildrenOomPost_stuck _ hst (fun _ _ _ hst1 h1 => h1.elim
      (fun ⟨hQnil, hHqnil, hp⟩ => Or.inl ⟨hQnil, hHqnil, hPost _ hst1 hp⟩)
      (fun ⟨Q1', nxt, onxt, hQeq, hHqNxt, hrec⟩ =>
        Or.inr ⟨Q1', nxt, onxt, hQeq, hHqNxt, lkWorklistDropOomSafe_stuck hPost k hst1 hrec⟩)) h

public section

/-! ## 1. Polymorphic Frame Lens (`TcFrameOps`), Scratch Framing, & `FreshOwnedBagH` / `LkRcAcc` -/

/-- Lawful lens exposing a `TcFrame` (`allocs`, `mem`) inside any polymorphic `Frame : Type`,
enabling `SF-2c`'s real `u64VecFrame`/`objVecFrame` scratch-vector framing inside `SF-C2`'s
frame-polymorphic `TcLowerDefEqInvH Frame ...`! -/
structure TcFrameOps (Frame : Type) where
  getTc : Frame → TcFrame
  setTc : Frame → TcFrame → Frame
  get_set : ∀ fr tc, getTc (setTc fr tc) = tc
  set_get : ∀ fr, setTc fr (getTc fr) = fr
  set_set : ∀ fr tc1 tc2, setTc (setTc fr tc1) tc2 = setTc fr tc2

@[expose] def tcFrameOps_id : TcFrameOps TcFrame where
  getTc := id
  setTc := fun _ tc => tc
  get_set := fun _ _ => rfl
  set_get := fun _ => rfl
  set_set := fun _ _ _ => rfl

@[expose] def tcFrameOps_prod_fst {E : Type} : TcFrameOps (TcFrame × E) where
  getTc := Prod.fst
  setTc := fun fr tc => (tc, fr.2)
  get_set := fun _ _ => rfl
  set_get := fun ⟨_, _⟩ => rfl
  set_set := fun _ _ _ => rfl

@[expose] def tcFrameOps_prod_snd {E : Type} : TcFrameOps (E × TcFrame) where
  getTc := Prod.snd
  setTc := fun fr tc => (fr.1, tc)
  get_set := fun _ _ => rfl
  set_get := fun ⟨_, _⟩ => rfl
  set_set := fun _ _ _ => rfl

/-- Push a fresh scratch allocation `(p, cap, P)` into any `Frame` via `TcFrameOps`. -/
@[expose] def TcFrameOps.pushAlloc {Frame : Type} (fops : TcFrameOps Frame) (fr : Frame)
    (p : BitVec 64) (cap : Nat) (P : Mem 64 → Prop) : Frame :=
  fops.setTc fr ((fops.getTc fr).pushAlloc p cap P)

/-- Polymorphic-frame `u64VecFrame` lifting `SF-2c`'s `u64VecFrame` through `TcFrameOps Frame`. -/
@[expose] def u64VecFrameF {Frame : Type} (fops : TcFrameOps Frame)
    (frBase : Frame) (data : BitVec 64) (xs : List (BitVec 64)) (fr : Frame) : Prop :=
  u64VecFrame (fops.getTc frBase) data xs (fops.getTc fr) ∧
  fr = fops.setTc frBase (fops.getTc fr)

/-- Polymorphic-frame `objVecFrame` lifting `SF-2c`'s `objVecFrame` through `TcFrameOps Frame`. -/
@[expose] def objVecFrameF {Frame : Type} (fops : TcFrameOps Frame)
    (frBase : Frame) (data cap : BitVec 64) (xs : List (BitVec 64)) (fr : Frame) : Prop :=
  objVecFrame (fops.getTc frBase) data cap xs (fops.getTc fr) ∧
  fr = fops.setTc frBase (fops.getTc fr)

theorem u64VecFrameF_nil {Frame : Type} (fops : TcFrameOps Frame) (frBase : Frame) :
    u64VecFrameF fops frBase 0#64 [] frBase :=
  ⟨by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩, (fops.set_get frBase).symm⟩

theorem objVecFrameF_nil {Frame : Type} (fops : TcFrameOps Frame) (frBase : Frame) :
    objVecFrameF fops frBase 0#64 0#64 [] frBase :=
  ⟨by dsimp [objVecFrame]; exact ⟨rfl, rfl, rfl⟩, (fops.set_get frBase).symm⟩

theorem objVecFrameF_fit {Frame : Type} {fops : TcFrameOps Frame}
    {frBase fr : Frame} {d cap : BitVec 64} {xs : List (BitVec 64)}
    (hof : objVecFrameF fops frBase d cap xs fr) : 8 * xs.length < 2 ^ 64 := by
  have h := hof.1
  dsimp only [objVecFrame] at h
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at h; rcases h with ⟨rfl, _, _⟩; decide
  · rw [ite_eq_right hd0] at h; rcases h with ⟨_, capB, h1, h2, h3, _⟩; omega

/-- Multiset sub-bag predicate (`∀ x, sub.count x ≤ full.count x`). -/
@[expose] def ListBagSub (sub full : List (BitVec 64)) : Prop :=
  ∀ x, sub.count x ≤ full.count x

theorem listBagSub_refl (xs : List (BitVec 64)) : ListBagSub xs xs :=
  fun _ => Nat.le_refl _

theorem listBagSub_trans {a b c : List (BitVec 64)}
    (h1 : ListBagSub a b) (h2 : ListBagSub b c) : ListBagSub a c :=
  fun x => Nat.le_trans (h1 x) (h2 x)

theorem listBagSub_mem {sub full : List (BitVec 64)} (h : ListBagSub sub full)
    {x : BitVec 64} (hx : x ∈ sub) : x ∈ full :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hx) (h x))

/-- Multiset-invariant handle-bag ownership invariant (`FreshOwnedBagH H0 Hcur S own`):
tracks an arbitrary bag `own` of freshly owned handles allocated since `H0` alongside
footprint preservation `LkHeapLeOn S H0 Hcur`, supporting arbitrary-order `lk_dec`, `objVecFree`,
`mScopedLctxExit` (`LkLctxScopeExtH`), and consuming constructors while recovering BOTH
`BorrowStepH S H0 Hcur` (at `pre = [], mid = []`) and `FreshOwnedH H0 Hcur S r` (at `own = [r]`)! -/
@[expose] def FreshOwnedBagH (H0 Hcur : LkHeapMap) (S : BitVec 64 → Prop)
    (own : List (BitVec 64)) : Prop :=
  LkHeapLeOn S H0 Hcur ∧
  ∀ (pre mid : List (BitVec 64)), ListBagSub (pre ++ mid) own →
    ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      LiveFootprint H0 S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe Hcur S0 (pre ++ hs1 ++ mid ++ hs2)

theorem freshOwnedBagH_of_borrow {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hbr : BorrowStepH S H0 H1) : FreshOwnedBagH H0 H1 S [] := by
  refine ⟨hbr.1, fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
  have hnil : pre ++ mid = [] := by
    cases hpm : pre ++ mid with
    | nil => rfl
    | cons y _ =>
      have := hsub y; rw [hpm] at this; simp at this
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
  simpa using hbr.2 S0 (hs1 ++ hs2) hfp0 hS0 hhs hSafe

theorem freshOwnedBagH_refl (S : BitVec 64 → Prop) (H : LkHeapMap) :
    FreshOwnedBagH H H S [] :=
  freshOwnedBagH_of_borrow (borrowStepH_refl S H)

theorem freshOwnedBagH_to_borrow {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop}
    {own : List (BitVec 64)} (h : FreshOwnedBagH H0 Hcur S own) :
    BorrowStepH S H0 Hcur :=
  ⟨h.1, fun S0 hs hfp0 hS0 hhs hSafe => by
    simpa using h.2 [] [] (fun _ => Nat.zero_le _) S0 [] hs hfp0 hS0 hhs hSafe⟩

theorem freshOwnedBagH_anti {H0 Hcur : LkHeapMap} {S S' : BitVec 64 → Prop}
    {own : List (BitVec 64)} (hsub : ∀ p, S' p → S p)
    (h : FreshOwnedBagH H0 Hcur S own) : FreshOwnedBagH H0 Hcur S' own :=
  ⟨LkHeapLeOn.anti hsub h.1, fun pre mid hsl S0 hs1 hs2 hfp0 hS0 hhs hSafe =>
    h.2 pre mid hsl S0 hs1 hs2 hfp0
      (fun p h0 => hsub p (hS0 p h0)) (fun x hx => hsub x (hhs x hx)) hSafe⟩

theorem freshOwnedBagH_sub {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop}
    {own1 own2 : List (BitVec 64)} (hs : ListBagSub own1 own2)
    (h : FreshOwnedBagH H0 Hcur S own2) : FreshOwnedBagH H0 Hcur S own1 :=
  ⟨h.1, fun pre mid hsl => h.2 pre mid (listBagSub_trans hsl hs)⟩

theorem freshOwnedBagH_perm {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop}
    {own1 own2 : List (BitVec 64)} (hp : own1.Perm own2)
    (h : FreshOwnedBagH H0 Hcur S own1) : FreshOwnedBagH H0 Hcur S own2 :=
  freshOwnedBagH_sub (fun x => by rw [hp.count_eq]; exact Nat.le_refl _) h

theorem freshOwnedBagH_push_fresh {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {own : List (BitVec 64)} {r : BitVec 64}
    (hSsub : ∀ p, S p → S' p) (hownS : ∀ x ∈ own, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S own) (hfr : FreshOwnedH Hcur Hnext S' r) :
    FreshOwnedBagH H0 Hnext S (r :: own) := by
  refine ⟨LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hSsub hfr.1.1),
    fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
  have hfpS0 : LiveFootprint Hcur S0 :=
    liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbag.1)
  have hS0' : ∀ p, S0 p → S' p := fun p hp => hSsub p (hS0 p hp)
  by_cases hleR : pre.count r + mid.count r ≤ own.count r
  · have hsubO : ListBagSub (pre ++ mid) own := fun x => by
      have hx := hsub x
      by_cases hxr : x = r
      · subst hxr; rw [List.count_append]; exact hleR
      · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
        rw [List.count_cons, hne] at hx; simpa using hx
    have hcurSafe := hbag.2 pre mid hsubO S0 hs1 hs2 hfp0 hS0 hhs hSafe
    exact hfr.1.2 S0 (pre ++ hs1 ++ mid ++ hs2) hfpS0 hS0' (fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · exact hownS x (listBagSub_mem hsubO (List.mem_append_left _ h1))
      · exact hSsub x (hhs x (List.mem_append_left _ h2))
      · exact hownS x (listBagSub_mem hsubO (List.mem_append_right _ h3))
      · exact hSsub x (hhs x (List.mem_append_right _ h4))) hcurSafe
  · have hpos : 0 < pre.count r ∨ 0 < mid.count r := by omega
    rcases hpos with hprePos | hmidPos
    · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hprePos
      have hsubO : ListBagSub ((a ++ b) ++ mid) own := fun x => by
        have hx := hsub x; have hc := hcnt x
        by_cases hxr : x = r
        · subst hxr
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hx hc ⊢
          omega
        · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
          simp only [List.count_append, List.count_cons, hne, hxr, Bool.false_eq_true,
            ↓reduceIte] at hx hc ⊢
          omega
      have hcurSafe := hbag.2 (a ++ b) mid hsubO S0 hs1 hs2 hfp0 hS0 hhs hSafe
      have hcurSafe' : LkHandlesSafe Hcur S0 (a ++ (b ++ hs1 ++ mid ++ hs2)) := by
        simpa [List.append_assoc] using hcurSafe
      have hnext := hfr.2.2 S0 a (b ++ hs1 ++ mid ++ hs2) hfpS0 hS0' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with h1 | ((h2 | h3) | h4) | h5
        · exact hownS x (listBagSub_mem hsubO (List.mem_append_left _ (List.mem_append_left _ h1)))
        · exact hownS x (listBagSub_mem hsubO (List.mem_append_left _ (List.mem_append_right _ h2)))
        · exact hSsub x (hhs x (List.mem_append_left _ h3))
        · exact hownS x (listBagSub_mem hsubO (List.mem_append_right _ h4))
        · exact hSsub x (hhs x (List.mem_append_right _ h5))) hcurSafe'
      simpa [List.append_assoc] using hnext
    · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hmidPos
      have hsubO : ListBagSub (pre ++ (a ++ b)) own := fun x => by
        have hx := hsub x; have hc := hcnt x
        by_cases hxr : x = r
        · subst hxr
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hx hc ⊢
          omega
        · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
          simp only [List.count_append, List.count_cons, hne, hxr, Bool.false_eq_true,
            ↓reduceIte] at hx hc ⊢
          omega
      have hcurSafe := hbag.2 pre (a ++ b) hsubO S0 hs1 hs2 hfp0 hS0 hhs hSafe
      have hcurSafe' : LkHandlesSafe Hcur S0 ((pre ++ hs1 ++ a) ++ (b ++ hs2)) := by
        simpa [List.append_assoc] using hcurSafe
      have hnext := hfr.2.2 S0 (pre ++ hs1 ++ a) (b ++ hs2) hfpS0 hS0' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with ((h1 | h2) | h3) | (h4 | h5)
        · exact hownS x (listBagSub_mem hsubO (List.mem_append_left _ h1))
        · exact hSsub x (hhs x (List.mem_append_left _ h2))
        · exact hownS x (listBagSub_mem hsubO (List.mem_append_right _ (List.mem_append_left _ h3)))
        · exact hownS x (listBagSub_mem hsubO
            (List.mem_append_right _ (List.mem_append_right _ h4)))
        · exact hSsub x (hhs x (List.mem_append_right _ h5))) hcurSafe'
      simpa [List.append_assoc] using hnext

/-- Arbitrary-position lctx scope-extension handle swap (`cur ↦ cur'` inside `LkHandlesSafe`):
generalizes `LkLctxScopeExtH` from head to any position `hs1 ++ cur :: hs2`, matching real C0
`lk_lctx_mk_cdecl_fresh` allocating a fresh `rc = 1` cons-node `cur'` pointing to `cur` outside
`S'`. -/
@[expose] def LkLctxScopeExtPosH (H' : LkHeapMap) (S' : BitVec 64 → Prop)
    (cur cur' : BitVec 64) : Prop :=
  ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    (∀ p, S0 p → S' p) → (∀ x ∈ hs1 ++ hs2, S' x) →
    LkHandlesSafe H' S0 (hs1 ++ cur :: hs2) →
    LkHandlesSafe H' S0 (hs1 ++ cur' :: hs2)

/-- Real-C0-provable joint-bag lctx scope-extension contract (`LkLctxPushBagSafeH H' S' cur cur'
fv`): tightens the provably-false over-wide scope
`LkLctxScopeExtPosH H' (HeapReach H' (fun p => S' p ∨ p = fv)) cur cur'` to the exact three
drop-safety transitions needed when `fv` (`rc = 1`) and `cur'` (`rc = 1`) share a fresh `rc = 2`
`fidp` outside pre-call `S'`:
1. `LkLctxScopeExtPosH H' S' cur cur'` (swapping `cur ↦ cur'` when `fv` is absent),
2. Joint drop with `fv` before `cur'`: `l1 ++ l2 ++ cur :: l3 ↦ l1 ++ fv :: l2 ++ cur' :: l3`,
3. Joint drop with `cur'` before `fv`: `l1 ++ cur :: l2 ++ l3 ↦ l1 ++ cur' :: l2 ++ fv :: l3`,
all with `S0 ⊆ S'` and `l1, l2, l3 ⊆ S'`! -/
@[expose] def LkLctxPushBagSafeH (H' : LkHeapMap) (S' : BitVec 64 → Prop)
    (cur cur' fv : BitVec 64) : Prop :=
  LkLctxScopeExtPosH H' S' cur cur' ∧
  (∀ (S0 : BitVec 64 → Prop) (l1 l2 l3 : List (BitVec 64)),
    (∀ p, S0 p → S' p) → (∀ x ∈ l1 ++ l2 ++ l3, S' x) →
    LkHandlesSafe H' S0 (l1 ++ l2 ++ cur :: l3) →
    LkHandlesSafe H' S0 (l1 ++ fv :: l2 ++ cur' :: l3)) ∧
  (∀ (S0 : BitVec 64 → Prop) (l1 l2 l3 : List (BitVec 64)),
    (∀ p, S0 p → S' p) → (∀ x ∈ l1 ++ l2 ++ l3, S' x) →
    LkHandlesSafe H' S0 (l1 ++ cur :: l2 ++ l3) →
    LkHandlesSafe H' S0 (l1 ++ cur' :: l2 ++ fv :: l3))

theorem freshOwnedBagH_push_lctx {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {rest : List (BitVec 64)} {cur fv cur' : BitVec 64}
    (hSsub : ∀ p, S p → S' p) (hownS : ∀ x ∈ cur :: rest, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (cur :: rest))
    (hfr : FreshOwnedH Hcur Hnext S' fv)
    (hfresh : cur' = cur ∨ ¬ HeapReach Hnext (fun p => S' p ∨ p = fv) cur')
    (hExt : LkLctxPushBagSafeH Hnext S' cur cur' fv) :
    FreshOwnedBagH H0 Hnext S (fv :: cur' :: rest) := by
  have hbag1 : FreshOwnedBagH H0 Hnext S (fv :: cur :: rest) :=
    freshOwnedBagH_push_fresh hSsub hownS hbag hfr
  rcases hfresh with rfl | hNotR
  · exact hbag1
  · have hSubSr : ∀ p, S' p → HeapReach Hnext (fun q => S' q ∨ q = fv) p :=
      fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hNeFv : cur' ≠ fv := fun h => by
      subst h; exact hNotR (TwoZoneReach.root (Or.inr rfl))
    have hNotRest : cur' ∉ rest := fun h =>
      hNotR (hSubSr cur' (hownS cur' (List.mem_cons_of_mem cur h)))
    have hCntRest : rest.count cur' = 0 := List.count_eq_zero.mpr hNotRest
    refine ⟨hbag1.1, fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
    have hfpS0 : LiveFootprint Hcur S0 :=
      liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbag.1)
    have hS0' : ∀ p, S0 p → S' p := fun p hp => hSsub p (hS0 p hp)
    have hhs' : ∀ x ∈ hs1 ++ hs2, S' x := fun x hx => hSsub x (hhs x hx)
    have hRestS' : ∀ x ∈ rest, S' x := fun x hx => hownS x (List.mem_cons_of_mem cur hx)
    have hLift : ∀ (p' m' : List (BitVec 64)), ListBagSub (p' ++ m') (cur :: rest) →
        LkHandlesSafe Hnext S0 (p' ++ hs1 ++ m' ++ hs2) := fun p' m' hsubC =>
      hfr.1.2 S0 (p' ++ hs1 ++ m' ++ hs2) hfpS0 hS0' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with ((h1 | h2) | h3) | h4
        · exact hownS x (listBagSub_mem hsubC (List.mem_append_left _ h1))
        · exact hhs' x (List.mem_append_left _ h2)
        · exact hownS x (listBagSub_mem hsubC (List.mem_append_right _ h3))
        · exact hhs' x (List.mem_append_right _ h4))
        (hbag.2 p' m' hsubC S0 hs1 hs2 hfp0 hS0 hhs hSafe)
    have hAddCur : ∀ {xs : List (BitVec 64)}, ListBagSub xs rest →
        ∀ {p' m' : List (BitVec 64)},
          (∀ x, (p' ++ m').count x = xs.count x + if cur = x then 1 else 0) →
          ListBagSub (p' ++ m') (cur :: rest) := fun {xs} hxs {p' m'} heq x => by
      have hx := hxs x; have hc := heq x
      by_cases hxc : x = cur
      · subst hxc; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hc ⊢; omega
      · have hne : (cur == x) = false := beq_false_of_ne (Ne.symm hxc)
        have hne' : cur ≠ x := Ne.symm hxc
        simp only [List.count_cons, hne, hne', Bool.false_eq_true, ↓reduceIte] at hc ⊢; omega
    have hDropFv : ∀ {xs ys : List (BitVec 64)}, ListBagSub xs (fv :: rest) →
        (∀ x, xs.count x = ys.count x + if fv = x then 1 else 0) →
        ListBagSub ys rest := fun {xs ys} hxs heq x => by
      have hx := hxs x; have hc := heq x
      by_cases hxf : x = fv
      · subst hxf; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hx hc; omega
      · have hne : (fv == x) = false := beq_false_of_ne (Ne.symm hxf)
        have hne' : fv ≠ x := Ne.symm hxf
        simp only [List.count_cons, hne, hne', Bool.false_eq_true, ↓reduceIte] at hx hc; omega
    by_cases h0 : (pre ++ mid).count cur' = 0
    · have hsubO : ListBagSub (pre ++ mid) (fv :: cur :: rest) := fun x => by
        have hx := hsub x
        by_cases hxc : x = cur'
        · subst hxc; omega
        · have hne1 : (cur' == x) = false := beq_false_of_ne (Ne.symm hxc)
          simp only [List.count_cons, hne1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx ⊢
          omega
      exact hbag1.2 pre mid hsubO S0 hs1 hs2 hfp0 hS0 hhs hSafe
    · have hle1 : (pre ++ mid).count cur' ≤ 1 := by
        have hx := hsub cur'
        have hneF : (fv == cur') = false := beq_false_of_ne (Ne.symm hNeFv)
        simp only [List.count_cons, hneF, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          hCntRest] at hx
        omega
      have hpos : 0 < pre.count cur' ∨ 0 < mid.count cur' := by
        rw [List.count_append] at h0; omega
      rcases hpos with hprePos | hmidPos
      · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hprePos
        have hsubFv : ListBagSub ((a ++ b) ++ mid) (fv :: rest) := fun x => by
          have hx := hsub x; have hc := hcnt x
          by_cases hxc : x = cur'
          · subst hxc; rw [List.count_append] at hle1
            simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]
              at hc hle1 ⊢
            omega
          · have hne1 : (cur' == x) = false := beq_false_of_ne (Ne.symm hxc)
            simp only [List.count_append, List.count_cons, hne1, hxc, Bool.false_eq_true,
              ↓reduceIte] at hx hc ⊢
            omega
        by_cases hleFv : ((a ++ b) ++ mid).count fv ≤ rest.count fv
        · have hsubR : ListBagSub ((a ++ b) ++ mid) rest := fun x => by
            have hx := hsubFv x
            by_cases hxf : x = fv
            · subst hxf; exact hleFv
            · have hne : (fv == x) = false := beq_false_of_ne (Ne.symm hxf)
              simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx
              exact hx
          have hsubC : ListBagSub ((a ++ cur :: b) ++ mid) (cur :: rest) :=
            hAddCur hsubR fun x => by
              simp only [List.count_append, List.count_cons]
              by_cases hxc : cur = x <;> simp [hxc] <;> omega
          have hSafeC : LkHandlesSafe Hnext S0 (a ++ cur :: (b ++ hs1 ++ mid ++ hs2)) := by
            simpa [List.append_assoc] using hLift (a ++ cur :: b) mid hsubC
          have hOut := hExt.1 S0 a (b ++ hs1 ++ mid ++ hs2) hS0' (fun x hx => by
            simp only [List.mem_append] at hx
            rcases hx with h1 | ((h2 | h3) | h4) | h5
            · exact hRestS' x (listBagSub_mem hsubR
                (List.mem_append_left _ (List.mem_append_left _ h1)))
            · exact hRestS' x (listBagSub_mem hsubR
                (List.mem_append_left _ (List.mem_append_right _ h2)))
            · exact hhs' x (List.mem_append_left _ h3)
            · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_right _ h4))
            · exact hhs' x (List.mem_append_right _ h5)) hSafeC
          simpa [List.append_assoc] using hOut
        · have hfvPos : 0 < a.count fv ∨ 0 < b.count fv ∨ 0 < mid.count fv := by
            simp only [List.count_append] at hleFv; omega
          rcases hfvPos with haPos | hbPos | hmPos
          · obtain ⟨a1, a2, rfl, hca⟩ := list_count_split_cb haPos
            have hsubR : ListBagSub (((a1 ++ a2) ++ b) ++ mid) rest := hDropFv hsubFv fun x => by
              have hc := hca x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub ((a1 ++ a2 ++ cur :: b) ++ mid) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                (a1 ++ a2 ++ cur :: (b ++ hs1 ++ mid ++ hs2)) := by
              simpa [List.append_assoc] using hLift (a1 ++ a2 ++ cur :: b) mid hsubC
            have hOut := hExt.2.1 S0 a1 a2 (b ++ hs1 ++ mid ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (h1 | h2) | ((h3 | h4) | h5) | h6
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_right _ h3)))
              · exact hhs' x (List.mem_append_left _ h4)
              · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_right _ h5))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut
          · obtain ⟨b1, b2, rfl, hcb⟩ := list_count_split_cb hbPos
            have hsubR : ListBagSub ((a ++ (b1 ++ b2)) ++ mid) rest := hDropFv hsubFv fun x => by
              have hc := hcb x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub ((a ++ cur :: (b1 ++ b2)) ++ mid) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                (a ++ cur :: b1 ++ (b2 ++ hs1 ++ mid ++ hs2)) := by
              simpa [List.append_assoc] using hLift (a ++ cur :: (b1 ++ b2)) mid hsubC
            have hOut := hExt.2.2 S0 a b1 (b2 ++ hs1 ++ mid ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (h1 | h2) | ((h3 | h4) | h5) | h6
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_left _ h1)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h2))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h3))))
              · exact hhs' x (List.mem_append_left _ h4)
              · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_right _ h5))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut
          · obtain ⟨m1, m2, rfl, hcm⟩ := list_count_split_cb hmPos
            have hsubR : ListBagSub ((a ++ b) ++ (m1 ++ m2)) rest := hDropFv hsubFv fun x => by
              have hc := hcm x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub ((a ++ cur :: b) ++ (m1 ++ m2)) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                (a ++ cur :: (b ++ hs1 ++ m1) ++ (m2 ++ hs2)) := by
              simpa [List.append_assoc] using hLift (a ++ cur :: b) (m1 ++ m2) hsubC
            have hOut := hExt.2.2 S0 a (b ++ hs1 ++ m1) (m2 ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (h1 | ((h2 | h3) | h4)) | (h5 | h6)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_left _ h1)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_right _ h2)))
              · exact hhs' x (List.mem_append_left _ h3)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_left _ h4)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_right _ h5)))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut
      · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hmidPos
        have hsubFv : ListBagSub (pre ++ (a ++ b)) (fv :: rest) := fun x => by
          have hx := hsub x; have hc := hcnt x
          by_cases hxc : x = cur'
          · subst hxc; rw [List.count_append] at hle1
            simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]
              at hc hle1 ⊢
            omega
          · have hne1 : (cur' == x) = false := beq_false_of_ne (Ne.symm hxc)
            simp only [List.count_append, List.count_cons, hne1, hxc, Bool.false_eq_true,
              ↓reduceIte] at hx hc ⊢
            omega
        by_cases hleFv : (pre ++ (a ++ b)).count fv ≤ rest.count fv
        · have hsubR : ListBagSub (pre ++ (a ++ b)) rest := fun x => by
            have hx := hsubFv x
            by_cases hxf : x = fv
            · subst hxf; exact hleFv
            · have hne : (fv == x) = false := beq_false_of_ne (Ne.symm hxf)
              simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx
              exact hx
          have hsubC : ListBagSub (pre ++ (a ++ cur :: b)) (cur :: rest) :=
            hAddCur hsubR fun x => by
              simp only [List.count_append, List.count_cons]
              by_cases hxc : cur = x <;> simp [hxc] <;> omega
          have hSafeC : LkHandlesSafe Hnext S0 ((pre ++ hs1 ++ a) ++ cur :: (b ++ hs2)) := by
            simpa [List.append_assoc] using hLift pre (a ++ cur :: b) hsubC
          have hOut := hExt.1 S0 (pre ++ hs1 ++ a) (b ++ hs2) hS0' (fun x hx => by
            simp only [List.mem_append] at hx
            rcases hx with ((h1 | h2) | h3) | (h4 | h5)
            · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_left _ h1))
            · exact hhs' x (List.mem_append_left _ h2)
            · exact hRestS' x (listBagSub_mem hsubR
                (List.mem_append_right _ (List.mem_append_left _ h3)))
            · exact hRestS' x (listBagSub_mem hsubR
                (List.mem_append_right _ (List.mem_append_right _ h4)))
            · exact hhs' x (List.mem_append_right _ h5)) hSafeC
          simpa [List.append_assoc] using hOut
        · have hfvPos : 0 < pre.count fv ∨ 0 < a.count fv ∨ 0 < b.count fv := by
            simp only [List.count_append] at hleFv; omega
          rcases hfvPos with hpPos | haPos | hbPos
          · obtain ⟨p1, p2, rfl, hcp⟩ := list_count_split_cb hpPos
            have hsubR : ListBagSub ((p1 ++ p2) ++ (a ++ b)) rest := hDropFv hsubFv fun x => by
              have hc := hcp x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub ((p1 ++ p2) ++ (a ++ cur :: b)) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                (p1 ++ (p2 ++ hs1 ++ a) ++ cur :: (b ++ hs2)) := by
              simpa [List.append_assoc] using hLift (p1 ++ p2) (a ++ cur :: b) hsubC
            have hOut := hExt.2.1 S0 p1 (p2 ++ hs1 ++ a) (b ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (h1 | ((h2 | h3) | h4)) | (h5 | h6)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_left _ h1)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_left _ (List.mem_append_right _ h2)))
              · exact hhs' x (List.mem_append_left _ h3)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_left _ h4)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_right _ h5)))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut
          · obtain ⟨a1, a2, rfl, hca⟩ := list_count_split_cb haPos
            have hsubR : ListBagSub (pre ++ ((a1 ++ a2) ++ b)) rest := hDropFv hsubFv fun x => by
              have hc := hca x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub (pre ++ (a1 ++ a2 ++ cur :: b)) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                ((pre ++ hs1 ++ a1) ++ a2 ++ cur :: (b ++ hs2)) := by
              simpa [List.append_assoc] using hLift pre (a1 ++ a2 ++ cur :: b) hsubC
            have hOut := hExt.2.1 S0 (pre ++ hs1 ++ a1) a2 (b ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (((h1 | h2) | h3) | h4) | (h5 | h6)
              · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_left _ h1))
              · exact hhs' x (List.mem_append_left _ h2)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h3))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h4))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_right _ h5)))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut
          · obtain ⟨b1, b2, rfl, hcb⟩ := list_count_split_cb hbPos
            have hsubR : ListBagSub (pre ++ (a ++ (b1 ++ b2))) rest := hDropFv hsubFv fun x => by
              have hc := hcb x; simp only [List.count_append] at hc ⊢
              by_cases hxf : fv = x <;> simp [hxf, Ne.symm] at hc ⊢ <;> omega
            have hsubC : ListBagSub (pre ++ (a ++ cur :: (b1 ++ b2))) (cur :: rest) :=
              hAddCur hsubR fun x => by
                simp only [List.count_append, List.count_cons]
                by_cases hxc : cur = x <;> simp [hxc] <;> omega
            have hSafeC : LkHandlesSafe Hnext S0
                ((pre ++ hs1 ++ a) ++ cur :: b1 ++ (b2 ++ hs2)) := by
              simpa [List.append_assoc] using hLift pre (a ++ cur :: (b1 ++ b2)) hsubC
            have hOut := hExt.2.2 S0 (pre ++ hs1 ++ a) b1 (b2 ++ hs2) hS0' (fun x hx => by
              simp only [List.mem_append] at hx
              rcases hx with (((h1 | h2) | h3) | h4) | (h5 | h6)
              · exact hRestS' x (listBagSub_mem hsubR (List.mem_append_left _ h1))
              · exact hhs' x (List.mem_append_left _ h2)
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_left _ h3)))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h4))))
              · exact hRestS' x (listBagSub_mem hsubR
                  (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h5))))
              · exact hhs' x (List.mem_append_right _ h6)) hSafeC
            simpa [List.append_assoc] using hOut

theorem freshOwnedBagH_push_lctx_mid {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {l1 l2 : List (BitVec 64)} {cur fv cur' : BitVec 64}
    (hSsub : ∀ p, S p → S' p) (hownS : ∀ x ∈ l1 ++ cur :: l2, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (l1 ++ cur :: l2))
    (hfr : FreshOwnedH Hcur Hnext S' fv)
    (hfresh : cur' = cur ∨ ¬ HeapReach Hnext (fun p => S' p ∨ p = fv) cur')
    (hExt : LkLctxPushBagSafeH Hnext S' cur cur' fv) :
    FreshOwnedBagH H0 Hnext S (fv :: (l1 ++ cur' :: l2)) := by
  have hp1 : (l1 ++ cur :: l2).Perm (cur :: (l1 ++ l2)) := List.perm_middle
  have hown1 : ∀ x ∈ cur :: (l1 ++ l2), S' x := fun x hx => hownS x (hp1.mem_iff.mpr hx)
  have h1 := freshOwnedBagH_push_lctx hSsub hown1 (freshOwnedBagH_perm hp1 hbag) hfr hfresh hExt
  exact freshOwnedBagH_perm (.cons fv (List.perm_middle (l₁ := l1) (a := cur') (l₂ := l2)).symm) h1

theorem freshOwnedBagH_comp_borrow {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {own : List (BitVec 64)} (hSsub : ∀ p, S p → S' p) (hownS : ∀ x ∈ own, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S own) (hbr : BorrowStepH S' Hcur Hnext) :
    FreshOwnedBagH H0 Hnext S own := by
  refine ⟨LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hSsub hbr.1),
    fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
  have hfpS0 : LiveFootprint Hcur S0 :=
    liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbag.1)
  have hcurSafe := hbag.2 pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe
  exact hbr.2 S0 (pre ++ hs1 ++ mid ++ hs2) hfpS0 (fun p hp => hSsub p (hS0 p hp)) (fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · exact hownS x (listBagSub_mem hsub (List.mem_append_left _ h1))
    · exact hSsub x (hhs x (List.mem_append_left _ h2))
    · exact hownS x (listBagSub_mem hsub (List.mem_append_right _ h3))
    · exact hSsub x (hhs x (List.mem_append_right _ h4))) hcurSafe

theorem freshOwnedBagH_of_fresh {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hfr : FreshOwnedH H0 H1 S r) : FreshOwnedBagH H0 H1 S [r] :=
  freshOwnedBagH_push_fresh (fun _ h => h) (fun _ h => nomatch h) (freshOwnedBagH_refl S H0) hfr

theorem freshOwnedBagH_to_fresh {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hfp0 : LiveFootprint H0 S) (hwf : LkHeapWf Hcur) (hnd : LkHeapNoDanglingH Hcur)
    (hbag : FreshOwnedBagH H0 Hcur S [r]) : FreshOwnedH H0 Hcur S r := by
  refine ⟨freshOwnedBagH_to_borrow hbag, ?_, fun S0 hs1 hs2 hfpS0 hS0 hhs hSafe => ?_⟩
  · have hSafeR : LkHandlesSafe Hcur S [r] := by
      simpa using hbag.2 [r] [] (listBagSub_refl [r]) S [] [] hfp0 (fun _ h => h)
        (fun _ h => nomatch h) trivial
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hSafeR Hcur hwf hnd (LkHeapExt.refl Hcur)).1
  · simpa using hbag.2 [] [r] (listBagSub_refl [r]) S0 hs1 hs2 hfpS0 hS0 hhs hSafe

/-- Extract `LkDecDropSafe Hcur S' o` for the head element `o` of
`FreshOwnedBagH H0 Hcur S (o :: rest)`
relative to `S' := HeapReach Hcur (fun p => S p ∨ ∃ x ∈ rest, p = x)`! -/
theorem freshOwnedBagH_drop_safe_head {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} {rest : List (BitVec 64)}
    (hfp0 : LiveFootprint H0 S) (hwf : LkHeapWf Hcur) (hnd : LkHeapNoDanglingH Hcur)
    (hbag : FreshOwnedBagH H0 Hcur S (o :: rest)) :
    LkDecDropSafe Hcur (HeapReach Hcur (fun p => S p ∨ ∃ x ∈ rest, p = x)) o := by
  have hSafe : LkHandlesSafe Hcur S (o :: rest) := by
    simpa using hbag.2 (o :: rest) [] (by simpa using listBagSub_refl (o :: rest))
      S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
  exact (hSafe Hcur hwf hnd (LkHeapExt.refl Hcur)).1

/-- Drop head handle `o` from `FreshOwnedBagH H0 Hcur S (o :: rest)` via `LkDecStep S' o Hcur Hnext`
where `S'` protects `S` and every element of `rest` (`HeapClosed Hcur S'`, `S ⊆ S'`, `rest ⊆ S'`),
producing `FreshOwnedBagH H0 Hnext S rest`! -/
theorem freshOwnedBagH_drop_head {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {o : BitVec 64} {rest : List (BitVec 64)}
    (hwfC : LkHeapWf Hcur) (hndC : LkHeapNoDanglingH Hcur)
    (hwfN : LkHeapWf Hnext) (hndN : LkHeapNoDanglingH Hnext)
    (hcl' : HeapClosed Hcur S') (hSsub : ∀ p, S p → S' p) (hrestS : ∀ x ∈ rest, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (o :: rest))
    (hst : LkDecStep S' o Hcur Hnext) :
    FreshOwnedBagH H0 Hnext S rest := by
  refine ⟨LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hSsub hst.1),
    fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
  have hsubO : ListBagSub ((o :: pre) ++ mid) (o :: rest) := fun x => by
    have hx := hsub x; simp only [List.cons_append, List.count_cons, List.count_append] at hx ⊢
    omega
  have hSafeO : LkHandlesSafe Hcur S0 (o :: (pre ++ hs1 ++ mid ++ hs2)) := by
    simpa [List.cons_append, List.append_assoc] using hbag.2 (o :: pre) mid hsubO S0 hs1 hs2
      hfp0 hS0 hhs hSafe
  have hstep := (hSafeO Hcur hwfC hndC (LkHeapExt.refl Hcur)).2
  have hsubR : ∀ q, HeapReach Hcur (fun p => S0 p ∨ ∃ x ∈ pre ++ hs1 ++ mid ++ hs2, p = x) q →
      S' q := fun _ hq => heapReach_idem_sub_cb hcl' (fun p hp => by
    rcases hp with h0p | ⟨x, hx, rfl⟩
    · exact hSsub p (hS0 p h0p)
    · simp only [List.mem_append] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · exact hrestS p (listBagSub_mem hsub (List.mem_append_left _ h1))
      · exact hSsub p (hhs p (List.mem_append_left _ h2))
      · exact hrestS p (listBagSub_mem hsub (List.mem_append_right _ h3))
      · exact hSsub p (hhs p (List.mem_append_right _ h4))) hq
  exact hstep Hnext hwfN hndN (lkDecStep_anti_cb hsubR hst)

/-- Scope-exit drop on `FreshOwnedBagH H0 Hcur S (sh :: rest)` via `LkLctxScopeExtH Hcur S' sh cur`:
swaps `sh` to `cur` and drops `cur` via `LkDecStep S' cur Hcur Hnext`, returning
`FreshOwnedBagH H0 Hnext S rest`! -/
theorem freshOwnedBagH_lctx_exit {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {sh cur : BitVec 64} {rest : List (BitVec 64)}
    (hwfC : LkHeapWf Hcur) (hndC : LkHeapNoDanglingH Hcur)
    (hwfN : LkHeapWf Hnext) (hndN : LkHeapNoDanglingH Hnext)
    (hcl' : HeapClosed Hcur S') (hSsub : ∀ p, S p → S' p) (hrestS : ∀ x ∈ rest, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (sh :: rest))
    (hExt : LkLctxScopeExtH Hcur S' sh cur)
    (hst : LkDecStep S' cur Hcur Hnext) :
    FreshOwnedBagH H0 Hnext S rest := by
  refine ⟨LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hSsub hst.1),
    fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
  have hsubSh : ListBagSub ((sh :: pre) ++ mid) (sh :: rest) := fun x => by
    have hx := hsub x; simp only [List.cons_append, List.count_cons, List.count_append] at hx ⊢
    omega
  have hSafeSh : LkHandlesSafe Hcur S0 (sh :: (pre ++ hs1 ++ mid ++ hs2)) := by
    simpa [List.cons_append, List.append_assoc] using hbag.2 (sh :: pre) mid hsubSh S0 hs1 hs2
      hfp0 hS0 hhs hSafe
  have hElemS' : ∀ x ∈ pre ++ hs1 ++ mid ++ hs2, S' x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · exact hrestS x (listBagSub_mem hsub (List.mem_append_left _ h1))
    · exact hSsub x (hhs x (List.mem_append_left _ h2))
    · exact hrestS x (listBagSub_mem hsub (List.mem_append_right _ h3))
    · exact hSsub x (hhs x (List.mem_append_right _ h4))
  have hSafeCur : LkHandlesSafe Hcur S0 (cur :: (pre ++ hs1 ++ mid ++ hs2)) :=
    hExt.2 S0 (pre ++ hs1 ++ mid ++ hs2) (fun p hp => hSsub p (hS0 p hp)) hElemS' hSafeSh
  have hsubR : ∀ q, HeapReach Hcur (fun p => S0 p ∨ ∃ x ∈ pre ++ hs1 ++ mid ++ hs2, p = x) q →
      S' q := fun _ hq => heapReach_idem_sub_cb hcl' (fun p hp =>
    hp.elim (fun h => hSsub p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hElemS' x hx) hq
  exact (hSafeCur Hcur hwfC hndC (LkHeapExt.refl Hcur)).2 Hnext hwfN hndN
    (lkDecStep_anti_cb hsubR hst)

/-- Extract `LkDecDropSafe Hcur S' cur` for `mScopedLctxExit` from
`FreshOwnedBagH H0 Hcur S (sh :: rest)` and `LkLctxScopeExtH Hcur S' sh cur`! -/
theorem freshOwnedBagH_lctx_drop_safe {H0 Hcur : LkHeapMap} {S S' : BitVec 64 → Prop}
    {sh cur : BitVec 64} {rest : List (BitVec 64)}
    (hfp0 : LiveFootprint H0 S) (hwfC : LkHeapWf Hcur) (hndC : LkHeapNoDanglingH Hcur)
    (hSsub : ∀ p, S p → S' p) (hrestS : ∀ x ∈ rest, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (sh :: rest))
    (hExt : LkLctxScopeExtH Hcur S' sh cur) :
    LkDecDropSafe Hcur (HeapReach Hcur (fun p => S p ∨ ∃ x ∈ rest, p = x)) cur := by
  have hSafeSh : LkHandlesSafe Hcur S (sh :: rest) := by
    simpa using hbag.2 (sh :: rest) [] (by simpa using listBagSub_refl (sh :: rest))
      S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
  have hSafeCur : LkHandlesSafe Hcur S (cur :: rest) :=
    hExt.2 S rest hSsub hrestS hSafeSh
  exact (hSafeCur Hcur hwfC hndC (LkHeapExt.refl Hcur)).1

/-- Multi-handle consuming transition contract (`ConsumingStepListH S H H' consumed r`):
consumes a list `consumed` of caller-owned handles (e.g. `[fn]` for `mk_app_slice`, `[f, a]` for
`mk_app`, `[bn, bd, body]` for `mk_lam`, `[sn, e]` for `mk_proj`), returning `0#64` on OOM after
dropping `consumed` or a freshly owned `r ≠ 0#64`, while preserving `S` and arbitrary outer
handles `(hs1, hs2)`! -/
@[expose] def ConsumingStepListH (S : BitVec 64 → Prop) (H H' : LkHeapMap)
    (consumed : List (BitVec 64)) (r : BitVec 64) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprint H S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafe H S0 (consumed ++ hs1 ++ hs2) →
    LkHandlesSafe H' S0 (hs1 ++ hs2) ∧
    (r ≠ 0#64 → LkHandlesSafe H' S0 (hs1 ++ r :: hs2))

/-- Advance `FreshOwnedBagH H0 H S (consumed ++ rest)` across
`ConsumingStepListH S' H H' consumed r`:
- ALWAYS yields `FreshOwnedBagH H0 H' S rest` (used on OOM `r = 0#64`), AND
- On success (`r ≠ 0#64`) yields `FreshOwnedBagH H0 H' S (r :: rest)`! -/
theorem freshOwnedBagH_consuming {H0 Hcur Hnext : LkHeapMap} {S S' : BitVec 64 → Prop}
    {consumed rest : List (BitVec 64)} {r : BitVec 64}
    (hSsub : ∀ p, S p → S' p) (hrestS : ∀ x ∈ rest, S' x)
    (hbag : FreshOwnedBagH H0 Hcur S (consumed ++ rest))
    (hc : ConsumingStepListH S' Hcur Hnext consumed r) :
    FreshOwnedBagH H0 Hnext S rest ∧
    (r ≠ 0#64 → FreshOwnedBagH H0 Hnext S (r :: rest)) := by
  have hle0N : LkHeapLeOn S H0 Hnext := LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hSsub hc.1)
  have hDrop : FreshOwnedBagH H0 Hnext S rest := by
    refine ⟨hle0N, fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩
    have hfpS0 := liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbag.1)
    have hsubC : ListBagSub ((consumed ++ pre) ++ mid) (consumed ++ rest) := fun x => by
      have hx := hsub x; simp only [List.count_append] at hx ⊢; omega
    have hSafeC : LkHandlesSafe Hcur S0 (consumed ++ [] ++ (pre ++ hs1 ++ mid ++ hs2)) := by
      simpa [List.append_assoc] using hbag.2 (consumed ++ pre) mid hsubC S0 hs1 hs2
        hfp0 hS0 hhs hSafe
    have hElemS' : ∀ x ∈ [] ++ (pre ++ hs1 ++ mid ++ hs2), S' x := fun x hx => by
      simp only [List.nil_append, List.mem_append] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · exact hrestS x (listBagSub_mem hsub (List.mem_append_left _ h1))
      · exact hSsub x (hhs x (List.mem_append_left _ h2))
      · exact hrestS x (listBagSub_mem hsub (List.mem_append_right _ h3))
      · exact hSsub x (hhs x (List.mem_append_right _ h4))
    simpa using (hc.2 S0 [] (pre ++ hs1 ++ mid ++ hs2) hfpS0
      (fun p hp => hSsub p (hS0 p hp)) hElemS' hSafeC).1
  refine ⟨hDrop, fun hr0 => ⟨hle0N, fun pre mid hsub S0 hs1 hs2 hfp0 hS0 hhs hSafe => ?_⟩⟩
  have hfpS0 := liveFootprint_mono_on hfp0 (LkHeapLeOn.anti hS0 hbag.1)
  have hS0' : ∀ p, S0 p → S' p := fun p hp => hSsub p (hS0 p hp)
  by_cases hleR : pre.count r + mid.count r ≤ rest.count r
  · have hsubR : ListBagSub (pre ++ mid) rest := fun x => by
      have hx := hsub x
      by_cases hxr : x = r
      · subst hxr; rw [List.count_append]; exact hleR
      · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
        rw [List.count_cons, hne] at hx; simpa using hx
    exact hDrop.2 pre mid hsubR S0 hs1 hs2 hfp0 hS0 hhs hSafe
  · have hpos : 0 < pre.count r ∨ 0 < mid.count r := by omega
    rcases hpos with hprePos | hmidPos
    · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hprePos
      have hsubR : ListBagSub ((a ++ b) ++ mid) rest := fun x => by
        have hx := hsub x; have hc' := hcnt x
        by_cases hxr : x = r
        · subst hxr
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hx hc' ⊢
          omega
        · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
          simp only [List.count_append, List.count_cons, hne, hxr, Bool.false_eq_true,
            ↓reduceIte] at hx hc' ⊢
          omega
      have hsubC : ListBagSub ((consumed ++ a ++ b) ++ mid) (consumed ++ rest) := fun x => by
        have hx := hsubR x; simp only [List.count_append] at hx ⊢; omega
      have hSafeC : LkHandlesSafe Hcur S0 (consumed ++ a ++ (b ++ hs1 ++ mid ++ hs2)) := by
        simpa [List.append_assoc] using hbag.2 (consumed ++ a ++ b) mid hsubC S0 hs1 hs2
          hfp0 hS0 hhs hSafe
      have hnext := (hc.2 S0 a (b ++ hs1 ++ mid ++ hs2) hfpS0 hS0' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with h1 | ((h2 | h3) | h4) | h5
        · exact hrestS x (listBagSub_mem hsubR (List.mem_append_left _ (List.mem_append_left _ h1)))
        · exact hrestS x (listBagSub_mem hsubR
            (List.mem_append_left _ (List.mem_append_right _ h2)))
        · exact hSsub x (hhs x (List.mem_append_left _ h3))
        · exact hrestS x (listBagSub_mem hsubR (List.mem_append_right _ h4))
        · exact hSsub x (hhs x (List.mem_append_right _ h5))) hSafeC).2 hr0
      simpa [List.append_assoc] using hnext
    · obtain ⟨a, b, rfl, hcnt⟩ := list_count_split_cb hmidPos
      have hsubR : ListBagSub (pre ++ (a ++ b)) rest := fun x => by
        have hx := hsub x; have hc' := hcnt x
        by_cases hxr : x = r
        · subst hxr
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hx hc' ⊢
          omega
        · have hne : (r == x) = false := beq_false_of_ne (Ne.symm hxr)
          simp only [List.count_append, List.count_cons, hne, hxr, Bool.false_eq_true,
            ↓reduceIte] at hx hc' ⊢
          omega
      have hsubC : ListBagSub ((consumed ++ pre) ++ (a ++ b)) (consumed ++ rest) := fun x => by
        have hx := hsubR x; simp only [List.count_append] at hx ⊢; omega
      have hSafeC : LkHandlesSafe Hcur S0 (consumed ++ (pre ++ hs1 ++ a) ++ (b ++ hs2)) := by
        simpa [List.append_assoc] using hbag.2 (consumed ++ pre) (a ++ b) hsubC S0 hs1 hs2
          hfp0 hS0 hhs hSafe
      have hnext := (hc.2 S0 (pre ++ hs1 ++ a) (b ++ hs2) hfpS0 hS0' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with ((h1 | h2) | h3) | (h4 | h5)
        · exact hrestS x (listBagSub_mem hsubR (List.mem_append_left _ h1))
        · exact hSsub x (hhs x (List.mem_append_left _ h2))
        · exact hrestS x (listBagSub_mem hsubR
            (List.mem_append_right _ (List.mem_append_left _ h3)))
        · exact hrestS x (listBagSub_mem hsubR
            (List.mem_append_right _ (List.mem_append_right _ h4)))
        · exact hSsub x (hhs x (List.mem_append_right _ h5))) hSafeC).2 hr0
      simpa [List.append_assoc] using hnext

/-- Exact `HeapReach` invariance across `LkHeapLeOn S H1 H2` when `S` is a live footprint in `H1`
coinciding with `HeapReach H1 A`. -/
theorem heapReach_eq_of_leOn {H1 H2 : LkHeapMap} {S A : BitVec 64 → Prop}
    (hfp1 : LiveFootprint H1 S) (hle : LkHeapLeOn S H1 H2)
    (hEq : ∀ p, S p ↔ HeapReach H1 A p) :
    ∀ p, S p ↔ HeapReach H2 A p := by
  have hEdge12 : ∀ {x y}, S x →
      TwoZoneEdge H1 LkPersistMap.empty x y → TwoZoneEdge H2 LkPersistMap.empty x y := by
    intro x y hSx hch
    rcases hch with ⟨t, objs, sc, ⟨hx0, hxns, h1⟩, hmem⟩ | ⟨elems, ⟨hx0, hxns, h1⟩, hmem⟩
    · rcases h1 with ⟨o1, ho1, htag, hoth, hpay⟩ | ⟨_, hp, _⟩
      · obtain ⟨o2, ho2, hpay2, htag2, hoth2, _⟩ := hle x o1 hSx ho1
        exact Or.inl ⟨t, objs, sc, ⟨hx0, hxns, Or.inl ⟨o2, ho2, htag2 ▸ htag,
          hoth2 ▸ hoth, hpay2.trans hpay⟩⟩, hmem⟩
      · exact nomatch hp
    · rcases h1 with ⟨o1, cap, ho1, htag, hpay⟩ | ⟨_, hp, _⟩
      · obtain ⟨o2, ho2, hpay2, htag2, _, _⟩ := hle x o1 hSx ho1
        exact Or.inr ⟨elems, ⟨hx0, hxns, Or.inl ⟨o2, cap, ho2, htag2 ▸ htag,
          hpay2.trans hpay⟩⟩, hmem⟩
      · exact nomatch hp
  have hEdge21 : ∀ {x y}, S x →
      TwoZoneEdge H2 LkPersistMap.empty x y → TwoZoneEdge H1 LkPersistMap.empty x y := by
    intro x y hSx hch
    rcases hch with ⟨t, objs, sc, ⟨hx0, hxns, h2⟩, hmem⟩ | ⟨elems, ⟨hx0, hxns, h2⟩, hmem⟩
    · rcases hfp1.2 x hSx with rfl | hs | ⟨o1, ho1⟩
      · exact absurd rfl hx0
      · rw [hs] at hxns; cases hxns
      · obtain ⟨o2, ho2, hpay2, htag2, hoth2, _⟩ := hle x o1 hSx ho1
        rcases h2 with ⟨o2', ho2', htag, hoth, hpay⟩ | ⟨_, hp, _⟩
        · rw [ho2] at ho2'; cases ho2'
          exact Or.inl ⟨t, objs, sc, ⟨hx0, hxns, Or.inl ⟨o1, ho1, htag2.symm ▸ htag,
            hoth2.symm ▸ hoth, hpay2.symm.trans hpay⟩⟩, hmem⟩
        · exact nomatch hp
    · rcases hfp1.2 x hSx with rfl | hs | ⟨o1, ho1⟩
      · exact absurd rfl hx0
      · rw [hs] at hxns; cases hxns
      · obtain ⟨o2, ho2, hpay2, htag2, _, _⟩ := hle x o1 hSx ho1
        rcases h2 with ⟨o2', cap, ho2', htag, hpay⟩ | ⟨_, hp, _⟩
        · rw [ho2] at ho2'; cases ho2'
          exact Or.inr ⟨elems, ⟨hx0, hxns, Or.inl ⟨o1, cap, ho1, htag2.symm ▸ htag,
            hpay2.symm.trans hpay⟩⟩, hmem⟩
        · exact nomatch hp
  intro p; constructor
  · intro hSp
    have hr1 : HeapReach H1 A p := (hEq p).mp hSp
    clear hSp
    induction hr1 with
    | root ha => exact TwoZoneReach.root ha
    | @step x y hr1x hch ih =>
      exact TwoZoneReach.step ih (hEdge12 ((hEq x).mpr hr1x) hch)
  · intro hr2
    induction hr2 with
    | root ha => exact (hEq _).mpr (TwoZoneReach.root ha)
    | @step x y _ hch ih => exact hfp1.1 x y ih (hEdge21 ih hch)

/-- Idempotence of `HeapReach` under root union
(`HeapReach H (HeapReach H A ∪ B) = HeapReach H (A ∪ B)`). -/
theorem heapReach_union_eq {H : LkHeapMap} {R1 A B : BitVec 64 → Prop}
    (hEq : ∀ p, R1 p ↔ HeapReach H A p) :
    ∀ p, HeapReach H (fun q => R1 q ∨ B q) p ↔ HeapReach H (fun q => A q ∨ B q) p := by
  intro p; constructor
  · intro hr; induction hr with
    | root h =>
      rcases h with hR | hB
      · have hrA : HeapReach H A _ := (hEq _).mp hR
        clear hR
        induction hrA with
        | root ha => exact TwoZoneReach.root (Or.inl ha)
        | step _ hch ih => exact TwoZoneReach.step ih hch
      · exact TwoZoneReach.root (Or.inr hB)
    | step _ hch ih => exact TwoZoneReach.step ih hch
  · intro hr; induction hr with
    | root h =>
      rcases h with hA | hB
      · exact TwoZoneReach.root (Or.inl ((hEq _).mpr (TwoZoneReach.root hA)))
      · exact TwoZoneReach.root (Or.inr hB)
    | step _ hch ih => exact TwoZoneReach.step ih hch

/-- Split `LkHandlesSafe H S (xs ++ ys)` into handle-safety of `xs` against the extended surviving
footprint `HeapReach H (S ∪ ys)`! -/
theorem lkHandlesSafe_split_append {H : LkHeapMap} {S : BitVec 64 → Prop}
    {xs ys : List (BitVec 64)}
    (hnd : LkHeapNoDanglingH H) (hfpS : LiveFootprint H S)
    (hys : ∀ y ∈ ys, LkLiveObjAtH H y)
    (h : LkHandlesSafe H S (xs ++ ys)) :
    LkHandlesSafe H (HeapReach H (fun p => S p ∨ ∃ y ∈ ys, p = y)) xs := by
  induction xs generalizing H with
  | nil => trivial
  | cons o rest ih =>
    let R := HeapReach H (fun p => S p ∨ ∃ y ∈ ys, p = y)
    have hfpR : LiveFootprint H R :=
      liveFootprint_reach hnd fun p hp =>
        hp.elim (hfpS.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hys y hy
    intro H0 hwf0 hnd0 hext0
    have hle0 : LkHeapLeOn R H H0 := LkHeapLeOn.anti (fun _ _ => trivial) hext0.1
    have hReq0 := heapReach_eq_of_leOn hfpR hle0 (fun _ => Iff.rfl)
    have hSetEq : HeapReach H0 (fun p => R p ∨ ∃ x ∈ rest, p = x) =
        HeapReach H0 (fun p => S p ∨ ∃ x ∈ rest ++ ys, p = x) := funext fun p => propext (by
      have h1 := heapReach_union_eq (H := H0) (B := fun q => ∃ x ∈ rest, q = x) hReq0 p
      refine h1.trans ⟨fun hr => ?_, fun hr => ?_⟩
      · clear h1; induction hr with
        | root h =>
          rcases h with (hS | ⟨_, hy, rfl⟩) | ⟨_, hx, rfl⟩
          · exact TwoZoneReach.root (Or.inl hS)
          · exact TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ hy, rfl⟩)
          · exact TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ hx, rfl⟩)
        | step _ hch ih' => exact TwoZoneReach.step ih' hch
      · clear h1; induction hr with
        | root h =>
          rcases h with hS | ⟨_, hx, rfl⟩
          · exact TwoZoneReach.root (Or.inl (Or.inl hS))
          · rcases List.mem_append.mp hx with h1 | h2
            · exact TwoZoneReach.root (Or.inr ⟨_, h1, rfl⟩)
            · exact TwoZoneReach.root (Or.inl (Or.inr ⟨_, h2, rfl⟩))
        | step _ hch ih' => exact TwoZoneReach.step ih' hch)
    obtain ⟨hdrop, hnext⟩ := h H0 hwf0 hnd0 hext0
    refine ⟨hSetEq ▸ hdrop, fun H' hwf' hnd' hst => ?_⟩
    have hSafe' := hnext H' hwf' hnd' (hSetEq ▸ hst)
    have hleR0' : LkHeapLeOn R H0 H' :=
      LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst.1
    have hleR' : LkHeapLeOn R H H' := LkHeapLeOn.trans hle0 hleR0'
    have hReq' := heapReach_eq_of_leOn hfpR hleR' (fun _ => Iff.rfl)
    have hfpR' := liveFootprint_mono_on hfpR hleR'
    have hfpS' := liveFootprint_mono_on hfpS
      (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hleR')
    have hys' : ∀ y ∈ ys, LkLiveObjAtH H' y :=
      fun y hy => hfpR'.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩))
    have hEq' : R = HeapReach H' (fun p => S p ∨ ∃ y ∈ ys, p = y) :=
      funext fun p => propext (hReq' p)
    change LkHandlesSafe H' R rest; rw [hEq']; exact ih hnd' hfpS' hys' hSafe'

/-- Derive `LkHandlesSafe Hcur S' consumed` directly from
`FreshOwnedBagH H0 Hcur S (consumed ++ rest)` whenever `S'` coincides with
`HeapReach Hcur (S ∪ rest')` for a live sub-bag `rest' ⊆ rest`! -/
theorem freshOwnedBagH_to_handlesSafe {H0 Hcur : LkHeapMap} {S S' : BitVec 64 → Prop}
    {consumed rest rest' : List (BitVec 64)}
    (hfp0 : LiveFootprint H0 S) (hnd : LkHeapNoDanglingH Hcur)
    (hsub : ListBagSub rest' rest)
    (hrestLive : ∀ y ∈ rest', LkLiveObjAtH Hcur y)
    (hS'eq : ∀ p, S' p ↔ HeapReach Hcur (fun q => S q ∨ ∃ y ∈ rest', q = y) p)
    (hbag : FreshOwnedBagH H0 Hcur S (consumed ++ rest)) :
    LkHandlesSafe Hcur S' consumed := by
  have hsubC : ListBagSub (consumed ++ rest') (consumed ++ rest) := fun x => by
    have hx := hsub x; simp only [List.count_append]; omega
  have hSafeAll : LkHandlesSafe Hcur S (consumed ++ rest') := by
    simpa using hbag.2 consumed rest' hsubC S [] [] hfp0 (fun _ h => h) (fun _ h => by cases h)
      trivial
  have hSafeR := lkHandlesSafe_split_append hnd (liveFootprint_mono_on hfp0 hbag.1) hrestLive
    hSafeAll
  exact (show S' = _ from funext fun p => propext (hS'eq p)) ▸ hSafeR

/-- Derive `LkHandlesSafe Hcur S consumed` directly from
`FreshOwnedBagH H0 Hcur S (consumed ++ rest)`. -/
theorem freshOwnedBagH_to_handlesSafe_self {H0 Hcur : LkHeapMap} {S : BitVec 64 → Prop}
    {consumed rest : List (BitVec 64)}
    (hfp0 : LiveFootprint H0 S) (hnd : LkHeapNoDanglingH Hcur)
    (hbag : FreshOwnedBagH H0 Hcur S (consumed ++ rest)) :
    LkHandlesSafe Hcur S consumed :=
  freshOwnedBagH_to_handlesSafe (rest' := []) hfp0 hnd (fun _ => Nat.zero_le _)
    (fun _ h => by cases h) (fun p => ⟨fun h => TwoZoneReach.root (Or.inl h), fun hr => by
      have hfpC := liveFootprint_mono_on hfp0 hbag.1
      induction hr with
      | root h => exact h.elim id fun ⟨_, hm, _⟩ => by cases hm
      | step _ hch ih => exact hfpC.1 _ _ ih hch⟩) hbag

/-- **Direct `LkRcAcc` → `LkDecDropSafe` Soundness Bridge (`lkRcAcc_drop_to_decDropSafe`):**
Connects `UnivTcWhnfDeepWpBase.LkRcAcc` + `lkRcAcc_drop_oom_safe` directly into `SF-C2`'s
`LkDecDropSafe H (HeapReach H (rcSupp R)) o` (ZERO extra `delCap` preconditions, covering
null, tagged scalars, shared non-last-ref, and OOM-safe last-ref worklist drops)! -/
theorem lkRcAcc_drop_to_decDropSafe {H : LkHeapMap} {addrs : List (BitVec 64)}
    {R : BitVec 64 → Nat} {o : BitVec 64}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hpayWf : ∀ p obj, H p = some obj → obj.pay.Wf obj.hdr obj.cap ∧
      (∀ c ∈ obj.pay.children,
        (∃ objs sc, obj.pay = .ctor objs sc) ∨ (∃ arrCap elems, obj.pay = .array arrCap elems)))
    (hacc : LkRcAcc H addrs (rcAdd1 R o)) (hlive : LkLiveObjAtH H o) :
    LkDecDropSafe H (HeapReach H (rcSupp R)) o := by
  rcases hlive with rfl | hsc | ⟨eo, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop := lkRcAcc_drop_oom_safe hwf hnd hacc ho hlast
      have hpost : ∀ H',
          (∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj) →
          (∀ p obj, H p = some obj → ¬ HeapReach H (fun q => q = o) p → H' p = some obj) ∧
          LkRcDropPost H R H' → LkDecStep (HeapReach H (rcSupp R)) o H H' := by
        intro H' hstuck ⟨hunt, _, _, _, hsub, hle⟩
        refine ⟨hle, fun p o0 o' hp hp' => ?_, hunt, fun objA hA hgt1 => ?_, hstuck⟩
        · obtain ⟨o1, h1, hpay1, _⟩ := hsub p o' hp'
          rw [hp] at h1; cases h1; exact hpay1
        · rw [ho] at hA; cases hA
          have hnl := lkRcGt_not_lastRef (Nat.le_refl 1) hgt1
          rw [hlast] at hnl; cases hnl
      have hdropU :=
        lkWorklistDropOomSafe_untouched
          (Post2 := fun H' =>
            (∀ p obj, H p = some obj → ¬ HeapReach H (fun q => q = o) p → H' p = some obj) ∧
            LkRcDropPost H R H')
          hwf hpayWf (fun _ hunt hp => ⟨hunt, hp⟩)
          (addrs.erase o).length (TwoZoneReach.root rfl) ⟨eo, ho, rfl⟩
          (fun p obj hp hnr => by
            have hne : p ≠ o := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
            simp [LkHeapMap.erase, hne, hp])
          (fun _ (h : _ ∈ ([] : List (BitVec 64))) => nomatch h)
          (fun _ _ h => by simp [LkHeapMap.empty] at h)
          (fun p op hp => by
            by_cases hpo : p = o
            · subst p; simp [LkHeapMap.erase] at hp
            · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp; exact ⟨op, hp, rfl⟩) hdrop
      have hst0 : ∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt →
          (H.erase o) p = some obj := fun p obj hp hsk => by
        have hne : p ≠ o := fun heq => by
          subst heq; rw [ho] at hp; cases hp; rw [hsk] at hlast; exact absurd hlast (by decide)
        simp [LkHeapMap.erase, hne, hp]
      exact Or.inr (Or.inr (Or.inr ⟨eo, (addrs.erase o).length, ho, hlast,
        lkWorklistDropOomSafe_stuck hpost (addrs.erase o).length hst0 hdropU⟩))
    · rcases hacc.2.2 o eo ho with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inr (Or.inr (Or.inl ⟨eo, ho, Or.inr hsk⟩))
      · have hne1 : eo.hdr.rc ≠ 1#32 := fun h1 => by
          have : lkRcIsLastRef eo.hdr.rc = true := by simp [lkRcIsLastRef, h1]
          exact hlast this
        have hgt1 : 1 < eo.hdr.rc.toNat := by
          have : eo.hdr.rc.toNat ≠ 1 := fun h1 => hne1 (BitVec.eq_of_toNat_eq h1)
          omega
        exact Or.inr (Or.inr (Or.inl ⟨eo, ho, Or.inl ⟨hgt1, hub⟩⟩))

/-! ## 2. 19-Rule `IsDefEqCastB` Metatheory (`TcDefEqStructCastBMeta`) -/

theorem vExpr_app_bvar0_hasTypeCastB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e A B : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (he : HasTypeCastB InBound bud env oc U v Γ e (.forallE A B)) :
    HasTypeCastB InBound bud env oc U v (A :: Γ) (.app (e.liftN 1 0) (.bvar 0)) B := by
  have hew := he.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)
  have happ := IsDefEqCastB.appDF hew (.bvar .zero)
  simp only [List.length_singleton, List.singleton_append] at happ
  rwa [inst_bvar0_liftN1_cb] at happ

/-- Pure 19-rule `IsUnitLikeCastB` introduction from pairwise definitional equality. -/
theorem IsUnitLikeCastB.of_forall_eq {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {T : VExpr}
    (h : ∀ a b, HasTypeCastB InBound bud env oc U v Γ a T →
      HasTypeCastB InBound bud env oc U v Γ b T →
      IsDefEqCastB InBound bud env oc U v Γ a b T) :
    IsUnitLikeCastB InBound bud env oc U v Γ T := by
  by_cases hinh : ∃ c, HasTypeCastB InBound bud env oc U v Γ c T
  · rcases hinh with ⟨c, hc⟩; exact .etaZero fun a ha => h a c ha hc
  · exact .etaZero (c := .sort .zero) fun a ha => False.elim (hinh ⟨a, ha⟩)

/-- 19-rule semantic `∀`-spine termination bound for `leanTcUnitPiLoop`. -/
@[expose] def PiSpineBoundCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    Nat → List VExpr → VExpr → Prop
  | 0, Γ, T => ∀ A B w, ¬ IsDefEqCastB InBound bud env oc U v Γ T (.forallE A B) (.sort w)
  | d + 1, Γ, T => ∀ A B w, IsDefEqCastB InBound bud env oc U v Γ T (.forallE A B) (.sort w) →
      ∀ nxt w', IsDefEqCastB InBound bud env oc U v (A :: Γ) B nxt (.sort w') →
      PiSpineBoundCastB InBound bud env oc U v d (A :: Γ) nxt

/-- 19-rule WHNF-Pi exposure predicate (`WhnfPiExposedCastB`). -/
@[expose] def WhnfPiExposedCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (eE : LkExpr) (e' : VExpr) : Prop :=
  (∃ A B w, IsDefEqCastB InBound bud env oc U v Γ e' (.forallE A B) (.sort w)) →
    lkExprCtorTag eE = 7#32

/-- 19-rule field-telescope witness built step-by-step by `leanTcUnitFieldLoop`. -/
inductive UnitFieldTeleCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → VExpr → VExpr → Prop where
  | nil {Γ : List VExpr} {cur ind' : VExpr} {w : VLevel} :
      InBound (w.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ cur ind' (.sort w) →
      UnitFieldTeleCastB InBound bud env oc U v Γ cur ind'
  | cons {Γ : List VExpr} {A B nxt ind' : VExpr} {u w : VLevel} :
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
      IsUnitLikeCastB InBound bud env oc U v Γ A →
      InBound (w.eval v) →
      IsDefEqCastB InBound bud env oc U v (A :: Γ) B nxt (.sort w) →
      UnitFieldTeleCastB InBound bud env oc U v (A :: Γ) nxt (ind'.liftN 1 0) →
      UnitFieldTeleCastB InBound bud env oc U v Γ (.forallE A B) ind'

theorem vExpr_eta_step_castB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e A B r : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v))
    (he : HasTypeCastB InBound bud env oc U v Γ e (.forallE A B))
    (hA : HasTypeCastB InBound bud env oc U v Γ A (.sort u))
    (hr : IsDefEqCastB InBound bud env oc U v (A :: Γ) (.app (e.liftN 1 0) (.bvar 0)) r B) :
    IsDefEqCastB InBound bud env oc U v Γ e (.lam A r) (.forallE A B) :=
  .trans (.symm (.eta hBu he hA)) (.lamDF hBu hA hr)

theorem vExpr_eta_symm_step_castB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {t s A B : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v))
    (ht : HasTypeCastB InBound bud env oc U v Γ t (.forallE A B))
    (hs : HasTypeCastB InBound bud env oc U v Γ s (.forallE A B))
    (hA : HasTypeCastB InBound bud env oc U v Γ A (.sort u))
    (hb : IsDefEqCastB InBound bud env oc U v (A :: Γ)
      (.app (t.liftN 1 0) (.bvar 0)) (.app (s.liftN 1 0) (.bvar 0)) B) :
    IsDefEqCastB InBound bud env oc U v Γ t s (.forallE A B) :=
  .trans (.symm (.eta hBu ht hA)) (.trans (.lamDF hBu hA hb) (.eta hBu hs hA))

/-- Iterated application typing inversion derived directly from `TcCastMeta.metaCast.app_inv`! -/
theorem apps_hasTypeCastB_inv {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {lps : List LkName} {v : Nat → Nat}
    {Δ : VLCtx} {fn' : VExpr} {argVs : List VExpr} {T : VExpr}
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps fn' argVs) T) :
    (∃ Tfn, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn' Tfn) ∧
    (∀ (i : Nat) (hi : i < argVs.length),
      ∃ Ai Bi,
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps fn' (argVs.take i)) (.forallE Ai Bi) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx argVs[i] Ai) := by
  have haux : ∀ n (xs : List VExpr), xs.length = n → ∀ T0,
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps fn' xs) T0 →
      (∃ Tfn, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn' Tfn) ∧
      (∀ (i : Nat) (hi : i < xs.length),
        ∃ Ai Bi,
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps fn' (xs.take i)) (.forallE Ai Bi) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx xs[i] Ai) := by
    intro n; induction n with
    | zero =>
      intro xs hl T0 h0; cases xs with
      | nil => exact ⟨⟨T0, h0⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | cons _ _ => cases hl
    | succ k ih =>
      intro xs hl T0 h0
      rcases list_snoc_cases xs with rfl | ⟨init, a, rfl, hlen⟩
      · cases hl
      rw [VExpr.apps_append] at h0; dsimp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at h0
      obtain ⟨A0, B0, hfT, haT⟩ := hmE.metaCast.app_inv h0
      obtain ⟨hfn, hinit⟩ := ih init (by omega) _ hfT
      refine ⟨hfn, fun i hi => ?_⟩
      by_cases hilt : i < init.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt hilt), List.getElem_append_left hilt]
        exact hinit i hilt
      · have heq : i = init.length := by simp at hi; omega
        subst heq; rw [List.take_left, List.getElem_append_right (Nat.le_refl _)]
        have hres : ∃ Ai Bi,
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps fn' init) (.forallE Ai Bi) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a Ai := ⟨A0, B0, hfT, haT⟩
        simpa [Nat.sub_self] using hres
  exact haux argVs.length argVs rfl T hT

/-- Decompose `TrExprCohSub` over `args.foldl .app fn`. -/
theorem trExprCohSub_foldl_app {InBound bud env oc lkenv lps v Δ} {fn : LkExpr} :
    ∀ {args : List LkExpr},
      TrExprCohSub InBound bud env oc lkenv lps v Δ (args.foldl .app fn) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ fn ∧
      ∀ a ∈ args, TrExprCohSub InBound bud env oc lkenv lps v Δ a := by
  intro args
  have haux : ∀ n (xs : List LkExpr), xs.length = n →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (xs.foldl .app fn) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ fn ∧
      ∀ a ∈ xs, TrExprCohSub InBound bud env oc lkenv lps v Δ a := by
    intro n; induction n with
    | zero =>
      intro xs hl h; cases xs with
      | nil => exact ⟨h, fun _ hm => nomatch hm⟩
      | cons _ _ => cases hl
    | succ k ih =>
      intro xs hl h
      rcases list_snoc_cases xs with rfl | ⟨init, a, rfl, hlen⟩
      · cases hl
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      obtain ⟨hfn, hinit⟩ := ih init (by omega) h.2.1
      refine ⟨hfn, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hi | ha
      · exact hinit x hi
      · simp only [List.mem_singleton] at ha; subst ha; exact h.2.2
  exact haux args.length args rfl

/-- If `lkStripMData eE = .sort uE` and `TrExprS env lkenv lps Δ eE e'`, then
`∃ u', lkLevelToVLevel lps uE = some u' ∧ e' = .sort u'`. -/
theorem trExprS_stripMData_sort {env lkenv lps Δ} :
    ∀ {eE : LkExpr} {uE : LkLevel} {e' : VExpr},
      lkStripMData eE = .sort uE → TrExprS env lkenv lps Δ eE e' →
      ∃ u', lkLevelToVLevel lps uE = some u' ∧ e' = .sort u'
  | .sort _, _, _, hst, htr => by
    cases hst; cases htr with | sort hu => exact ⟨_, hu, rfl⟩
  | .mdata _ ch, _, _, hst, htr => by
    cases htr with | mdata hch => exact trExprS_stripMData_sort (eE := ch) hst hch
  | .bvar _, _, _, hst, _ | .fvar _, _, _, hst, _ | .mvar _, _, _, hst, _
  | .const _ _, _, _, hst, _ | .app _ _, _, _, hst, _ | .lam _ _ _ _, _, _, hst, _
  | .forallE _ _ _ _, _, _, hst, _ | .letE _ _ _ _ _, _, _, hst, _
  | .lit _, _, _, hst, _ | .proj _ _ _, _, _, hst, _ => by cases hst

/-- On the empty kernel environment `{}`, every `TrExprS` derivation is `.proj`-free! -/
theorem trExprS_noProj_of_empty {env lps Δ} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env ({} : LkEnv) lps Δ e e') : lkExprNoProj e := by
  induction htr with
  | bvar _ | fvar _ | sort _ | const _ | lit => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ihe => exact ihe
  | @proj _ sname _ _ _ _ _ _ _ _ hpr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hfind, _⟩ := hpr
    have hnone : ({} : LkEnv).find? sname = none := rfl
    rw [hnone] at hfind; cases hfind

/-- Lift pointwise `TrExprSCohB` across all subexpressions into `TrExprCohSub`! -/
theorem trExprCohSub_of_all_coh {InBound bud env oc lkenv lps v Δ}
    (hall : ∀ e0 e1 e2, TrExprS env lkenv lps Δ e0 e1 → TrExprS env lkenv lps Δ e0 e2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e0 e1 e2) :
    ∀ e : LkExpr, TrExprCohSub InBound bud env oc lkenv lps v Δ e
  | .app f a => ⟨hall _, trExprCohSub_of_all_coh hall f, trExprCohSub_of_all_coh hall a⟩
  | .mdata _ ch => ⟨hall _, trExprCohSub_of_all_coh hall ch⟩
  | .proj _ _ pe => ⟨hall _, trExprCohSub_of_all_coh hall pe⟩
  | .forallE _ d _ _ => ⟨hall _, trExprCohSub_of_all_coh hall d⟩
  | .lam _ d _ _ => ⟨hall _, trExprCohSub_of_all_coh hall d⟩
  | .letE _ t val _ _ =>
    ⟨hall _, trExprCohSub_of_all_coh hall t, trExprCohSub_of_all_coh hall val⟩
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => ⟨hall _, trivial⟩

/-- Syntactic `.letE`-free predicate on `LkExpr` (used to discharge
`trExprS_ctxConv_head_empty_noLet` unconditionally on `(VEnv.empty, {})` without `TrExprS.letE`'s
unbounded `VEnv.HasType` side condition!). -/
@[expose] def lkExprNoLet : LkExpr → Prop
  | .letE _ _ _ _ _ => False
  | .app f a => lkExprNoLet f ∧ lkExprNoLet a
  | .lam _ d b _ => lkExprNoLet d ∧ lkExprNoLet b
  | .forallE _ d b _ => lkExprNoLet d ∧ lkExprNoLet b
  | .mdata _ e => lkExprNoLet e
  | .proj _ _ e => lkExprNoLet e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True

private theorem trExprS_pushLam_ty_indep_empty_noLet {lps : List LkName} :
    ∀ {e : LkExpr} {Δ1 Δ2 : VLCtx} {e' : VExpr},
      lkExprNoLet e →
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) →
      (∀ id, Δ1.lookupFVar id = Δ2.lookupFVar id) →
      TrExprS VEnv.empty ({} : LkEnv) lps Δ1 e e' →
      TrExprS VEnv.empty ({} : LkEnv) lps Δ2 e e' := by
  intro e; induction e with
  | bvar i => intro Δ1 Δ2 e' _ hbv _ h; cases h with | bvar hl => exact .bvar (hbv i ▸ hl)
  | fvar id => intro Δ1 Δ2 e' _ _ hfv h; cases h with | fvar hl => exact .fvar (hfv id ▸ hl)
  | mvar _ => intro _ _ _ _ _ _ h; cases h
  | sort _ => intro _ _ _ _ _ _ h; cases h with | sort hl => exact .sort hl
  | const _ _ => intro _ _ _ _ _ _ h; cases h with | const hl => exact .const hl
  | lit _ => intro _ _ _ _ _ _ h; cases h with | lit => exact .lit
  | app f a ihf iha =>
    intro Δ1 Δ2 e' ⟨hf, ha⟩ hbv hfv h
    cases h with | app h1 h2 => exact .app (ihf hf hbv hfv h1) (iha ha hbv hfv h2)
  | lam nm ty b bi iht ihb =>
    intro Δ1 Δ2 e' ⟨ht, hb⟩ hbv hfv h
    cases h with
    | lam h1 h2 =>
      refine .lam (iht ht hbv hfv h1) (ihb hb ?_ ?_ h2)
      · intro i; cases i with
        | zero => rfl
        | succ k =>
          simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar]
          exact congrArg (Option.map _) (hbv k)
      · intro id
        simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]
        exact congrArg (Option.map _) (hfv id)
  | forallE nm ty b bi iht ihb =>
    intro Δ1 Δ2 e' ⟨ht, hb⟩ hbv hfv h
    cases h with
    | forallE h1 h2 =>
      refine .forallE (iht ht hbv hfv h1) (ihb hb ?_ ?_ h2)
      · intro i; cases i with
        | zero => rfl
        | succ k =>
          simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar]
          exact congrArg (Option.map _) (hbv k)
      · intro id
        simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]
        exact congrArg (Option.map _) (hfv id)
  | mdata _ e ih =>
    intro Δ1 Δ2 e' he hbv hfv h
    cases h with | mdata h1 => exact .mdata (ih he hbv hfv h1)
  | letE _ _ _ _ _ => intro _ _ _ h; exact False.elim h
  | proj _ _ _ => intro _ _ _ _ _ _ h; exact False.elim (trExprS_noProj_of_empty h)

/-- **Zero-Hypothesis `.letE`-Free Context Conversion on `(VEnv.empty, {})`:**
For any `.letE`-free `e`, `TrExprS VEnv.empty {} lps (Δ.pushLam (some fid) A1) e e'` transports
unconditionally across any 19-rule `IsDefEqCastB ... A1 A2 (.sort u)`! -/
theorem trExprS_ctxConv_head_empty_noLet {InBound : Nat → Prop} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hnoLet : lkExprNoLet e) (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud VEnv.empty oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS VEnv.empty ({} : LkEnv) lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud VEnv.empty oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS VEnv.empty ({} : LkEnv) lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud VEnv.empty oc lps.length v (A2 :: Δ.toVCtx) e' e2' T := by
  have htr2 : TrExprS VEnv.empty ({} : LkEnv) lps (Δ.pushLam (some fid) A2) e e' :=
    trExprS_pushLam_ty_indep_empty_noLet hnoLet
      (fun i => by cases i <;> rfl)
      (fun id => by simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]) htr
  exact ⟨e', htr2, isDefEqCastB_ctxConv (.consConv (.refl _) hBu hdom) hT⟩

/-- **Wave-D 19-Rule `IsDefEqCastB` Core Structural Metatheory (`TcDefEqStructCastBMetaCore`):**
Extends `SF-C2`'s `TcCastMeta` with bounded `const_inv`, `lam_inv`, `tr_expr_coh`, and 19-rule
inductive structure-`η`/unit-like metatheory (including `[P1-2]` `lkExprLevelsReduced` and
`< 2^64` level-list bounds on `ctor_field_tele`). Unconditionally inhabited on `(VEnv.empty, {})`
with ZERO abstract hypotheses (`tcDefEqStructCastBMetaCore_empty`)! -/
structure TcDefEqStructCastBMetaCore (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcCastMeta InBound bud env oc lkenv where
  const_inv : ∀ {U Γ c ls T},
    HasTypeCastB InBound bud env oc U v Γ (.const c ls) T →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
      bud.okConst c (ls.map (VLevel.eval v))
  lam_inv : ∀ {U Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ u B, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  tr_expr_coh : ∀ {lps Δ e e1 e2},
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e e1 e2
  struct_eta_defeq : ∀ {lps : List LkName} {Δ : VLCtx} {indNm ctorNm cv ls}
      {params fields : List LkExpr} {ownT ownS ownT' ownS' sTy'},
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' → TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams → fields.length = cv.numFields →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT' sTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownS' sTy' →
    (∀ (j : Nat) (hj : j < fields.length),
      ∃ pr' f' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        TrExprS env lkenv lps Δ fields[j] f' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx pr' f' Tj) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ownT' ownS' sTy'
  struct_eta_proj_typed : ∀ {lps : List LkName} {Δ : VLCtx} {indNm ctorNm cv ls}
      {params fields : List LkExpr} {ownT ownS ownT' ownS' sTy'},
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' → TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams → fields.length = cv.numFields →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownT' sTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ownS' sTy' →
    ∀ (j : Nat), j < fields.length →
      ∃ pr' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx pr' Tj
  hasEta_ctor_arity_bound : ∀ {lps : List LkName} {Δ : VLCtx} {ctorNm cv ls}
      {args : List LkExpr} {s' Ts},
    lkenv.find? ctorNm = some (.ctorInfo cv) →
    (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ (args.foldl .app (.const ctorNm ls)) s' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts →
    args.length ≤ cv.numParams + cv.numFields ∧ cv.numParams + cv.numFields < 2 ^ 64
  unit_like_struct_sound : ∀ {lps : List LkName} {Δ : VLCtx} {indNm iv ctorNm cv ls}
      {params : List LkExpr} {bodyE : LkExpr} {ind' w cty'},
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    params.length = cv.numParams →
    stripPiN cv.numParams
      (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) = some bodyE →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 params true) cty' →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w) →
    UnitFieldTeleCastB InBound bud env oc lps.length v Δ.toVCtx cty' ind' →
    IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ind'
  ctor_field_tele : ∀ {lps : List LkName} {Δ : VLCtx} {indNm iv ctorNm} {cval : LkConstInfo} {ls}
      {params : List LkExpr} {ind' w},
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some cval →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ind' (.sort w) →
    ∃ cv : LkConstructorVal, cval = .ctorInfo cv ∧ cv.induct = indNm ∧
      params.length = cv.numParams ∧
      lkExprLevelsReduced cv.toConstantVal.type ∧
      cv.toConstantVal.levelParams.length < 2 ^ 64 ∧ ls.length < 2 ^ 64 ∧
      ∀ (bodyE : LkExpr),
        stripPiN params.length
          (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) =
          some bodyE →
        let cty1E := bodyE.instantiatePure 0 params true
        ∃ (cty1' : VExpr) (wC : VLevel) (R : VLCtx → VExpr → VExpr → Prop),
          lkExprLC cty1E ∧ TrExprS env lkenv lps Δ cty1E cty1' ∧
          WhnfPiExposedCastB InBound bud env oc lps.length v Δ.toVCtx cty1E cty1' ∧
          InBound (wC.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx cty1' (.sort wC) ∧
          R Δ cty1' ind' ∧
          (∀ Δf cur' indF', R Δf cur' indF' →
            (∀ A B wP, ¬ IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx
              cur' (.forallE A B) (.sort wP)) →
            ∃ wF, InBound (wF.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur' indF' (.sort wF)) ∧
          (∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
            InBound (wN.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v (A :: Δf.toVCtx) B nxt (.sort wN) →
            R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0))

/-- **Wave-D Full 19-Rule `IsDefEqCastB` Structural Metatheory Bundle (`TcDefEqStructCastBMeta`):**
Extends `TcDefEqStructCastBMetaCore` with the three binding/spine metatheory laws
(`tr_ctxConv_head`, `strengthen_lc`, `pi_spine_bound`) used ONLY by `isDefEqBinding_castB_realizes`
and `isUnitLikeLoop_castB_realizes` (with `SF-E0`'s exact-arity `I.mkRec` tightening on
`proj_coherence_prop`, the former `proj_coherence_prop` blocker is closed; `.letE`-free
`trExprS_ctxConv_head_empty_noLet` holds unconditionally on `(VEnv.empty, {})`). -/
structure TcDefEqStructCastBMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcDefEqStructCastBMetaCore InBound bud env oc lkenv v where
  tr_ctxConv_head : ∀ {lps : List LkName} {Δ : VLCtx} {fid A1 A2 u e e' T},
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u) →
    TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T →
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T
  strengthen_lc : ∀ {lps : List LkName} {Δ : VLCtx} {A e e' T},
    lkExprLC e →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T
  pi_spine_bound : ∀ {U Γ T w},
    InBound (w.eval v) → HasTypeCastB InBound bud env oc U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v d Γ T

theorem TcDefEqStructCastBMetaCore.cohSub {InBound bud env oc lkenv v}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v) {lps Δ} (e : LkExpr) :
    TrExprCohSub InBound bud env oc lkenv lps v Δ e :=
  trExprCohSub_of_all_coh (fun _ _ _ h1 h2 => hm.tr_expr_coh h1 h2) e

theorem TcDefEqStructCastBMetaCore.tr_defeq_same {InBound bud env oc lkenv v}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v) {lps Δ e e1 e2 T}
    (h1 : TrExprS env lkenv lps Δ e e1) (h2 : TrExprS env lkenv lps Δ e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T :=
  hm.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) h1 h2 (hm.tr_expr_coh h1 h2) hT

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 TcFrameOps
#assert_std3 tcFrameOps_id
#assert_std3 tcFrameOps_prod_fst
#assert_std3 tcFrameOps_prod_snd
#assert_std3 TcFrameOps.pushAlloc
#assert_std3 u64VecFrameF
#assert_std3 objVecFrameF
#assert_std3 u64VecFrameF_nil
#assert_std3 objVecFrameF_nil
#assert_std3 objVecFrameF_fit
#assert_std3 ListBagSub
#assert_std3 listBagSub_refl
#assert_std3 listBagSub_trans
#assert_std3 listBagSub_mem
#assert_std3 FreshOwnedBagH
#assert_std3 freshOwnedBagH_of_borrow
#assert_std3 freshOwnedBagH_refl
#assert_std3 freshOwnedBagH_to_borrow
#assert_std3 freshOwnedBagH_anti
#assert_std3 freshOwnedBagH_sub
#assert_std3 freshOwnedBagH_perm
#assert_std3 freshOwnedBagH_push_fresh
#assert_std3 LkLctxScopeExtPosH
#assert_std3 LkLctxPushBagSafeH
#assert_std3 freshOwnedBagH_push_lctx
#assert_std3 freshOwnedBagH_push_lctx_mid
#assert_std3 freshOwnedBagH_comp_borrow
#assert_std3 freshOwnedBagH_of_fresh
#assert_std3 freshOwnedBagH_to_fresh
#assert_std3 freshOwnedBagH_drop_safe_head
#assert_std3 freshOwnedBagH_drop_head
#assert_std3 freshOwnedBagH_lctx_exit
#assert_std3 freshOwnedBagH_lctx_drop_safe
#assert_std3 ConsumingStepListH
#assert_std3 freshOwnedBagH_consuming
#assert_std3 heapReach_eq_of_leOn
#assert_std3 heapReach_union_eq
#assert_std3 lkHandlesSafe_split_append
#assert_std3 freshOwnedBagH_to_handlesSafe
#assert_std3 freshOwnedBagH_to_handlesSafe_self
#assert_std3 lkRcAcc_drop_to_decDropSafe
#assert_std3 vExpr_app_bvar0_hasTypeCastB
#assert_std3 IsUnitLikeCastB.of_forall_eq
#assert_std3 PiSpineBoundCastB
#assert_std3 WhnfPiExposedCastB
#assert_std3 UnitFieldTeleCastB
#assert_std3 vExpr_eta_step_castB
#assert_std3 vExpr_eta_symm_step_castB
#assert_std3 apps_hasTypeCastB_inv
#assert_std3 trExprCohSub_foldl_app
#assert_std3 trExprS_stripMData_sort
#assert_std3 trExprS_noProj_of_empty
#assert_std3 trExprCohSub_of_all_coh
#assert_std3 lkExprNoLet
#assert_std3 trExprS_ctxConv_head_empty_noLet
#assert_std3 TcDefEqStructCastBMetaCore
#assert_std3 TcDefEqStructCastBMeta
#assert_std3 TcDefEqStructCastBMetaCore.cohSub
#assert_std3 TcDefEqStructCastBMetaCore.tr_defeq_same

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
