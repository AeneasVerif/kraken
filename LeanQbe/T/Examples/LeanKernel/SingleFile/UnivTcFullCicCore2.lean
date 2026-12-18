/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Heap+Frame & 19-Rule `IsDefEqCastB` Core Rank `3..8` & C-ABI Wrappers
(`SingleFile/UnivTcFullCicCore2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) continuation of `UnivTcFullCicCic.lean`:

1. **Core Rank `3..5` Proofs**:
   - `rank3_lkWhnfH`, `rank3_ensureSortCoreH`, `rank3_ensureSortCore_sortH`,
     `rank3_ensurePiCoreH`, `rank3_tryUnfoldProjAppH`, `rank4_ensureSortH`,
     `rank4_ensureSort_sortH`, `rank4_ensureTypeH`, `rank4_tryStrLitExpH`, `rank5_isPropH`.
2. **Core Rank `7..8` Proofs**:
   - `rank7_isDefEqProofIrrelH`, `rank8_isDefEqUnitLikeH` (handling both typed and top-boundary
     `.sort` expressions cleanly with 19-rule `IsDefEqCastB` and `FreshOwnedH` drops!).
3. **C-ABI Wrapper Rank Proofs**:
   - `rank2_lkInfer_ltH`, `rank2_lkInfer_sort_ltH`, `rank2_lkInferH`, `rank2_lkCheckH`,
     `rank2_lkWhnfCoreH`, `rank2_lkIsDefEqH`, `rank4_lkEnsureSortCoreH`,
     `rank4_lkEnsurePiCoreH`, `rank6_lkIsProp_ltH`, `rank6_lkIsPropH`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicCore2 leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyC2 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extC2 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyC2 _ hex) h

local macro "ecallC2" h:term : tactic =>
  `(tactic| (refine cCall_extC2 ($h) (by decide)))

local macro "mlistC2" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_c2 (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem not_forall_sort_ex {InBound : Nat → Prop} {lps : List LkName} {v : Nat → Nat}
    {eE : LkExpr}
    (h : ¬ ∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)) :
    ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u' ∧
      ¬ InBound (u'.eval v + 2) :=
  Classical.byContradiction fun hex =>
    h fun uE u' hst huL => Classical.byContradiction fun hnb => hex ⟨uE, u', hst, huL, hnb⟩

public section

/-! ## 1. Core Rank `3..5` Proofs over Heap+Frame & 19-Rule `IsDefEqCastB` -/

theorem rank3_lkWhnfH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hmem : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec]
  exact fullWrapExpEH hs hlt lean__tc_whnf hmemL _ rfl hm hfp hQ
    (hwhnf hk hv hm hfp hSe hdE hlc hcoh htrE heT fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank3_ensureSortCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (_hBw : InBound (w.eval v))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  ecallC2 hs.tag_ok H Fr Δ lps k e eE m _ hm hdE fun t m1 hm1 h3 _ _ _ _ _ _ _ _ _ _ => ?_
  dsimp only; by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨uE, rfl⟩ := h3 ht
    cases htrE with
    | sort huL =>
      have hBu : InBound (VLevel.eval v _) := hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv heT)
      ecallC2 hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
        fun H2 m2 hbr2 hfrE hm2 =>
          hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
            ⟨hfrE, uE, _, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE, huL, hBu, heT⟩
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW
      (hwhnf hk hv hm1 hfp hSe hdE hlc hcoh htrE heT fun ok nw err H2 m2 hbr2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNw, nw', ⟨nwE, hdnwE, _, _, htrNw⟩, hdeq⟩ := hnw rfl
      ecallC2 hs.tag_ok H2 Fr Δ lps k nw nwE m2 _ hm2 hdnwE
        fun t2 m3 hm3 h3' _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨uE, rfl⟩ := h3' ht2
        cases htrNw with
        | sort huL =>
          have hBu := hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv (IsDefEqCastB.refl_r hdeq))
          exact hQ true nw 0#32 H2 m3 hbr2 hm3 fun _ => ⟨hfrNw, uE, _, hdnwE, huL, hBu, hdeq⟩
      · rw [ite_eq_right ht2]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Snw := HeapReach H2 (fun p => S p ∨ p = nw)
        have hfpSnw : LiveFootprint H2 Snw :=
          liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdnwE)
        refine fullFailH hs hm3 hfpSnw (hSs.elim Or.inl (hfp2.2 s)) (Or.inl rfl) (Or.inl rfl)
          fun ec H4' m4 hbr4' hm4 => ?_
        have hfrNw4 := freshOwnedH_comp_borrow hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (TwoZoneReach.root (Or.inr rfl)) (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrNw hbr4'
        ecallC2 hs.dec_drop_ok H4' S Fr Δ lps k nw m4 _ hm4 (liveFootprint_mono_on hfp hfrNw4.1.1)
          hfrNw4.2.1 fun _ H5 m5 hst5 hm5 =>
            hQ false 0#64 ec H5 m5
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrNw4 hst5)
              hm5 fun hc => by cases hc

/-- Fast-path `lean__tc_ensure_sort_core` on `.sort uE` with ZERO `InBound` assumption. -/
theorem rank3_ensureSortCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e uE s m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  ecallC2 hs.tag_ok H Fr Δ lps k e (.sort uE) m _ hm hdE fun t m1 hm1 _ _ _ _ _ _ _ _ _ _ _ => ?_
  dsimp only; by_cases ht : t = 3#32
  · rw [ite_eq_left ht]
    ecallC2 hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
      fun H2 m2 hbr2 hfrE hm2 =>
        hQ true e 0#32 H2 m2 hbr2 hm2 fun _ => ⟨hfrE, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE⟩
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
      (hwhnfSort hk hm1 hfp hSe hdE fun ok nw err H2 m2 hbr2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNw, hdnwE⟩ := hnw rfl
      ecallC2 hs.tag_ok H2 Fr Δ lps k nw (.sort uE) m2 _ hm2 hdnwE
        fun t2 m3 hm3 _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; exact hQ true nw 0#32 H2 m3 hbr2 hm3 fun _ => ⟨hfrNw, hdnwE⟩
      · rw [ite_eq_right ht2]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Snw := HeapReach H2 (fun p => S p ∨ p = nw)
        have hfpSnw : LiveFootprint H2 Snw :=
          liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdnwE)
        refine fullFailH hs hm3 hfpSnw (hSs.elim Or.inl (hfp2.2 s)) (Or.inl rfl) (Or.inl rfl)
          fun ec H4' m4 hbr4' hm4 => ?_
        have hfrNw4 := freshOwnedH_comp_borrow hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (TwoZoneReach.root (Or.inr rfl)) (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrNw hbr4'
        ecallC2 hs.dec_drop_ok H4' S Fr Δ lps k nw m4 _ hm4 (liveFootprint_mono_on hfp hfrNw4.1.1)
          hfrNw4.2.1 fun _ H5 m5 hst5 hm5 =>
            hQ false 0#64 ec H5 m5
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrNw4 hst5)
              hm5 fun hc => by cases hc

theorem rank3_ensurePiCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (_hBw : InBound (w.eval v))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ nm domE bodyE bi A B,
          LiveExprIn H' r (.forallE nm domE bodyE bi) ∧
          lkExprLC (.forallE nm domE bodyE bi) ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.forallE A B) (.sort w)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hmem : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsurePiCoreSpec]
  ecallC2 hs.tag_ok H Fr Δ lps k e eE m _ hm hdE fun t m1 hm1 _ _ _ h7 _ _ _ _ _ _ _ => ?_
  dsimp only; by_cases ht : t = 7#32
  · rw [ite_eq_left ht]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h7 ht
    cases htrE with
    | forallE hdom hbod =>
      ecallC2 hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
        fun H2 m2 hbr2 hfrE hm2 =>
          hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
            ⟨hfrE, nm, domE, bodyE, bi, _, _, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE,
             hlc, hcoh, .forallE hdom hbod, heT⟩
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW
      (hwhnf hk hv hm1 hfp hSe hdE hlc hcoh htrE heT fun ok nw err H2 m2 hbr2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNw, nw', ⟨nwE, hdnwE, hlcNw, hcohNw, htrNw⟩, hdeq⟩ := hnw rfl
      ecallC2 hs.tag_ok H2 Fr Δ lps k nw nwE m2 _ hm2 hdnwE
        fun t2 m3 hm3 _ _ _ h7' _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 7#32
      · rw [ite_eq_left ht2]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h7' ht2
        cases htrNw with
        | forallE hdom hbod =>
          exact hQ true nw 0#32 H2 m3 hbr2 hm3 fun _ =>
            ⟨hfrNw, nm, domE, bodyE, bi, _, _, hdnwE, hlcNw, hcohNw, .forallE hdom hbod, hdeq⟩
      · rw [ite_eq_right ht2]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Snw := HeapReach H2 (fun p => S p ∨ p = nw)
        have hfpSnw : LiveFootprint H2 Snw :=
          liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdnwE)
        refine fullFailH hs hm3 hfpSnw (hSs.elim Or.inl (hfp2.2 s)) (Or.inl rfl) (Or.inl rfl)
          fun ec H4' m4 hbr4' hm4 => ?_
        have hfrNw4 := freshOwnedH_comp_borrow hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (TwoZoneReach.root (Or.inr rfl)) (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrNw hbr4'
        ecallC2 hs.dec_drop_ok H4' S Fr Δ lps k nw m4 _ hm4 (liveFootprint_mono_on hfp hfrNw4.1.1)
          hfrNw4.2.1 fun _ H5 m5 hst5 hm5 =>
            hQ false 0#64 ec H5 m5
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrNw4 hst5)
              hm5 fun hc => by cases hc

theorem rank3_tryUnfoldProjAppH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hlkWC : ∀ {H S Fr k Δ lps e cr cp e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
        (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hdV : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, hdE, hlc, hcoh, htrE⟩
  have hmem : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_unfold_proj_app) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryUnfoldProjAppSpec]
  ecallC2 hs.getAppFn_ok H Fr Δ lps k e eE m _ hm hdE fun f m1 hm1 hfE => ?_
  obtain ⟨fE, hdfE, _⟩ := hfE
  ecallC2 hs.tag_ok H Fr Δ lps k f fE m1 _ hm1 hdfE fun ft m2 hm2 _ _ _ _ _ _ _ _ _ _ _ => ?_
  dsimp only; by_cases hft : ft ≠ 11#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m2 (borrowStepH_refl_c2 S H) hm2 fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
      (hlkWC hk hv hm2 hfp hSe hdV heT fun rawEn H3 m3 hbr3 hm3 hen => ?_)
    refine fullAdoptTcResH hs hfp hbr3 hm3 (fun hne0 => (hen hne0).1)
      (fun ec H' m' hbr' hm' => hQ false false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
      (fun hne0 => ?_)
    obtain ⟨hfrEn, r', hdr', hdeq'⟩ := hen hne0
    have hfp3 := liveFootprint_mono_on hfp hbr3.1
    by_cases hsame : rawEn = e
    · rw [ite_eq_left hsame]
      ecallC2 hs.dec_drop_ok H3 S Fr Δ lps k rawEn m3 _ hm3 hfp3 hfrEn.2.1
        fun _ H4 m4 hst4 hm4 =>
          hQ true false 0#64 0#32 H4 m4
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm3) (hs.inv_noDangling hm3)
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrEn hst4)
            hm4 fun _ hc => by cases hc
    · rw [ite_eq_right hsame]
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H3 Fr Δ lps k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      let S1 := HeapReach H3 (fun p => S p ∨ p = rawEn)
      have hfpS1 : LiveFootprint H3 S1 :=
        liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
          hp.elim (hfp3.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
      have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hEnIn1 : S1 rawEn := TwoZoneReach.root (Or.inr rfl)
      ecallC2 hs.exprEqv_ok H3 S1 Fr Δ lps k rawEn e hdr'.choose eE m3 _ hm3 hfpS1
        hdr'.choose_spec.1 (liveExprIn_mono_on hbr3.1 hfp.1 hSe hdE)
        fun eqv H4 m4 hbr4 hm4 _ => ?_; dsimp only
      have hfrEn4 := freshOwnedH_comp_borrow hfp hSsub1 hEnIn1 (hs.inv_wf hm4)
        (hs.inv_noDangling hm4) hfrEn hbr4
      by_cases he2 : eqv = 2#32
      · rw [ite_eq_left he2]
        refine fullFailH hs hm4 (liveFootprint_mono_on hfpS1 hbr4.1)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5' m5 hbr5' hm5 => ?_
        have hfrEn5 := freshOwnedH_comp_borrow hfp hSsub1 hEnIn1 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrEn (borrowStepH_trans hbr4 hbr5')
        ecallC2 hs.dec_drop_ok H5' S Fr Δ lps k rawEn m5 _ hm5
          (liveFootprint_mono_on hfp hfrEn5.1.1) hfrEn5.2.1 fun _ H6 m6 hst6 hm6 =>
            hQ false false 0#64 ec H6 m6
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrEn5 hst6)
              hm6 fun hc => by cases hc
      · rw [ite_eq_right he2]; by_cases he0 : eqv = 0#32
        · rw [ite_eq_left he0]
          exact hQ true true rawEn 0#32 H4 m4 hfrEn4.1 hm4 fun _ _ =>
            ⟨hfrEn4, r', denVOfHC_mono_on hbr4.1 hfpS1.1 hEnIn1 hdr', hdeq'⟩
        · rw [ite_eq_right he0]
          ecallC2 hs.dec_drop_ok H4 S Fr Δ lps k rawEn m4 _ hm4
            (liveFootprint_mono_on hfp hfrEn4.1.1) hfrEn4.2.1 fun _ H5 m5 hst5 hm5 =>
              hQ true false 0#64 0#32 H5 m5
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                  (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrEn4 hst5)
                hm5 fun _ hc => by cases hc

/-- Direct Rank-3 bare-`.sort` fast path for `lean__tc_try_unfold_proj_app` (ZERO `InBound`,
valid at `Sort 0..8` including untyped `Sort 8`!). -/
theorem rank3_tryUnfoldProjApp_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE m Q}
    (hm : invH H Fr Δ lps k m) (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC2
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_unfold_proj_app) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryUnfoldProjAppSpec]
  ecallC2 hs.getAppFn_ok H Fr Δ lps k e (.sort uE) m _ hm hdE fun f m1 hm1 hfE => ?_
  obtain ⟨fE, hdfE, hfSort⟩ := hfE; rw [hfSort uE rfl] at hdfE
  ecallC2 hs.tag_ok H Fr Δ lps k f (.sort uE) m1 _ hm1 hdfE
    fun ft m2 hm2 _ _ _ _ _ _ h11 _ _ _ _ => ?_
  dsimp only
  have hne11 : ft ≠ 11#32 := fun h => by obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
  rw [ite_eq_left hne11]
  exact hQ true false 0#64 0#32 H m2 (borrowStepH_refl_c2 S H) hm2 fun _ hc => by cases hc

/-- Direct Rank-0 proof of `lean__tc_whnf_core_cached` on a bare `.sort uE` (ZERO `InBound`!). -/
theorem rank0_whnfCoreCached_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp cache m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by
    dsimp only [lkTcWhnfRemFns]; mlistC2
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_whnf_core_cached) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCodeH hs hm hfp fun ec H' m' hbr' hm' =>
      hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecallC2 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m _ hm hfp
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
        fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
          hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecallC2 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m _ hm hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
          fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
            hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hm0f : invH H Fr Δ lps f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          ecallC2 hs.tag_ok H Fr Δ lps f e (.sort uE) m0 _ hm0f hdE
            fun tag m1 hm1 _ h10 _ _ _ h5 h11 _ h1 _ hvalid => ?_; dsimp only
          have heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
              tag = 6#32 ∨ tag = 9#32 := by
            rcases hvalid with h0 | ⟨_, _, _, _, _, hc⟩
            · rcases h0 with h | h | h | h | h | h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
              · obtain ⟨_, _, hc⟩ := h10 h; cases hc
              · obtain ⟨_, hc⟩ := h1 h; cases hc
              · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
              · obtain ⟨_, _, hc⟩ := h5 h; cases hc
            · cases hc
          rw [ite_eq_left heasy]
          ecallC2 hs.inc_ok H S Fr Δ lps f e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
            fun H2 m2 hbr2 hfrE hm2 =>
              fullRecDepthExitH hs hm2 fun m3 hm3 =>
                hQ true e 0#32 H2 m3 hbr2 (hs.inv_mono (Nat.le_succ f) hm3) fun _ =>
                  ⟨hfrE, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE⟩

/-- Direct Rank-1 bare-`.sort` fast path for `lean__tc_whnf_core` (ZERO `InBound`!). -/
theorem rank1_whnfCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemC : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC2)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (rank0_whnfCoreCached_sortH hs hm hfp hSe hdE hQ)

/-- Direct Rank-2 bare-`.sort` fast path for `lk_tc_whnf_core` (ZERO `InBound`!). -/
theorem rank2_lkWhnfCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_whnf_core hmemL
    _ rfl hm hfp hQ (rank1_whnfCore_sortH hs hm hfp hSe hdE fun _ _ _ H' _ hbr hm' hr =>
      ⟨H', hbr, hm', hr⟩)

theorem rank4_ensureSortH {Frame : Type} {InBound bud env oc lkenv v rt tc M Γext fl}
    {okV : List LkName → Prop}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hes : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hes hk hv hm hfp hSe hSs hd hBw heT hQ)

theorem rank4_ensureSort_sortH {Frame : Type} {rt tc M Γext fl}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hesSort : ∀ {H S Fr k Δ lps e uE s m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) → LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e uE s m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hesSort hk hm hfp hSe hSs hdE hQ)

theorem rank4_ensureTypeH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hlkInf : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hes : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u')) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_type" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_type ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemS : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_type) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureTypeSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
    (hlkInf hk hv hm hfp hSe hd hlc hpre fun raw H1 m1 hbr1 hm1 hty => ?_)
  refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (hty h0).1)
    (fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
    (fun hraw => ?_)
  obtain ⟨hfrRaw, rE, e', r', w, hdrE, hlcR, hcohR, _, htrE, htrR, hT, hBw, hrSort⟩ := hty hraw
  have hfp1 := liveFootprint_mono_on hfp hbr1.1
  let S1 := HeapReach H1 (fun p => S p ∨ p = raw)
  have hfpS1 : LiveFootprint H1 S1 :=
    liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
      hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hRawIn1 : S1 raw := TwoZoneReach.root (Or.inr rfl)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
    (hes hk hv hm1 hfpS1 hRawIn1 (Or.inr (hSsub1 e hSe)) ⟨rE, hdrE, hlcR, hcohR, htrR⟩ hBw hrSort
      fun ok s err H2 m2 hbr2 hm2 hs2 => ?_)
  cases ok
  · have hfrRaw2 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm2)
      (hs.inv_noDangling hm2) hfrRaw hbr2
    ecallC2 hs.dec_drop_ok H2 S Fr Δ lps k raw m2 _ hm2 (liveFootprint_mono_on hfp hfrRaw2.1.1)
      hfrRaw2.2.1 fun _ H3 m3 hst3 hm3 =>
        hQ false s err H3 m3
          (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
            (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrRaw2 hst3)
          hm3 fun hc => by cases hc
  · obtain ⟨hfrS, uE, u', hdsE, _, hBu, hdeq⟩ := hs2 rfl
    have hbr02 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hbr2)
    have hfp2 := liveFootprint_mono_on hfp hbr02.1
    let S2 := HeapReach H2 (fun p => S p ∨ p = s)
    have hfpS2 : LiveFootprint H2 S2 :=
      liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
        hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdsE)
    have hSafeRS : LkHandlesSafe H2 S [raw, s] :=
      hfrS.2.2 S [raw] [] hfp1 hSsub1 (fun _ hx => by simp at hx; subst hx; exact hRawIn1)
        (lkHandlesSafe_singleton_of_fresh hfp hfrRaw)
    have hDropRaw : LkDecDropSafe H2 S2 raw := by
      have h0 := (hSafeRS H2 (hs.inv_wf hm2) (hs.inv_noDangling hm2) (LkHeapExt.refl H2)).1
      have hEq : (fun p => S p ∨ ∃ x ∈ [s], p = x) = (fun p => S p ∨ p = s) := by funext p; simp
      rwa [hEq] at h0
    ecallC2 hs.dec_drop_ok H2 S2 Fr Δ lps k raw m2 _ hm2 hfpS2 hDropRaw fun _ H3 m3 hst3 hm3 => ?_
    have hfrS3 := freshOwnedH_drop_keep_other hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
      (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrRaw hfrS hst3
    exact hQ true s err H3 m3 hfrS3.1 hm3 fun _ => ⟨hfrS3, e', u', htrE, hBu, .defeq hBw hdeq hT⟩

theorem rank4_tryStrLitExpH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    (hlkWhnf : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (_hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hdt : denVOfHC InBound bud env oc lkenv lps v H Δ t t' := ⟨tE, hdtE, hlcT, hcohT, htrT⟩
  have hmem : lean__tc_try_string_lit_expansion_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_string_lit_expansion_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryStrLitExpSpec]
  ecallC2 hs.tag_ok H Fr Δ lps k t tE m _ hm hdtE fun tt m1 hm1 _ _ _ _ _ _ _ _ _ hlit9 _ => ?_
  dsimp only; by_cases htt : tt ≠ 9#32
  · rw [ite_eq_left htt]
    exact hQ true 2#32 0#32 H m1 (borrowStepH_refl_c2 S H) hm1 fun _ hc => by cases hc
  · rw [ite_eq_right htt]
    obtain ⟨litV, rfl⟩ := hlit9 (Decidable.of_not_not htt)
    rcases tcDefEqPairCastB_cases hmE hpair with ⟨Tt, htT, hsT, hcast⟩ | ⟨_, _, hcontra, _⟩
    · ecallC2 hs.ctorGet_ok H Fr Δ lps k t (.lit litV) 0#32 m1 _ hm1 hdtE
        (by simp [lkExprNumObjFields]) fun l m2 hm2 _ _ hdl _ _ _ _ _ _ _ _ _ _ => ?_
      have hdlit := hdl rfl litV rfl
      ecallC2 hs.tag_lit_ok H Fr Δ lps k l litV m2 _ hm2 hdlit fun lt m3 hm3 _ _ => ?_; dsimp only
      by_cases hlt : lt ≠ 1#32
      · rw [ite_eq_left hlt]
        exact hQ true 2#32 0#32 H m3 (borrowStepH_refl_c2 S H) hm3 fun _ hc => by cases hc
      · rw [ite_eq_right hlt]
        ecallC2 hs.isStrOfList_ok H Fr Δ lps k s sE m3 _ hm3 hdsE fun (iso, ()) m4 hm4 => ?_
        dsimp only; by_cases hiso : iso = 0#32
        · rw [ite_eq_left hiso]
          exact hQ true 2#32 0#32 H m4 (borrowStepH_refl_c2 S H) hm4 fun _ hc => by cases hc
        · rw [ite_eq_right hiso]
          ecallC2 hs.strLitToCtor_sound H S Fr Δ lps k t t' Tt m4 _ hv hm4 hfp hdt htT
            fun scRaw H5 m5 hbr5 hm5 hsc => ?_
          refine fullAdoptExprH hs hm5 (liveFootprint_mono_on hfp hbr5.1)
            (fun ec H' m' hbr' hm' =>
              hQ false 0#32 ec H' m' (borrowStepH_trans hbr5 hbr') hm' fun hc => by cases hc)
            (fun hsc0 => ?_)
          obtain ⟨hfrSc, sc', hdsc, hdeqSc⟩ := hsc hsc0
          have hfp5 := liveFootprint_mono_on hfp hbr5.1
          let S1 := HeapReach H5 (fun p => S p ∨ p = scRaw)
          have hfpS1 : LiveFootprint H5 S1 :=
            liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
              hp.elim (hfp5.2 p) (· ▸ denVOfHC_liveObjAtH hdsc)
          have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hScIn1 : S1 scRaw := TwoZoneReach.root (Or.inr rfl)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
            (hlkWhnf hk hv hm5 hfpS1 hScIn1 hdsc (IsDefEqCastB.refl_r hdeqSc)
              fun wscRaw H6 m6 hbr6 hm6 hwsc => ?_)
          refine fullAdoptTcResH hs hfpS1 hbr6 hm6 (fun h0 => (hwsc h0).1)
            (fun ec H' m' hbr' hm' => by
              have hfrSc' := freshOwnedH_comp_borrow hfp hSsub1 hScIn1 (hs.inv_wf hm')
                (hs.inv_noDangling hm') hfrSc hbr'
              ecallC2 hs.dec_drop_ok H' S Fr Δ lps k scRaw m' _ hm'
                (liveFootprint_mono_on hfp hfrSc'.1.1) hfrSc'.2.1 fun _ H7 m7 hst7 hm7 =>
                  hQ false 0#32 ec H7 m7
                    (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                      (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrSc' hst7)
                    hm7 fun hc => by cases hc)
            (fun hwsc0 => ?_)
          obtain ⟨hfrWsc, wsc', ⟨wscE, hdwscE, hlcW, hcohW, htrW⟩, hdeqW⟩ := hwsc hwsc0
          have hfpS16 := liveFootprint_mono_on hfpS1 hbr6.1
          let S2 := HeapReach H6 (fun p => S1 p ∨ p = wscRaw)
          have hfpS2 : LiveFootprint H6 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm6) fun p hp =>
              hp.elim (hfpS16.2 p) (· ▸ liveExprIn_liveObjAtH hdwscE)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hWscIn2 : S2 wscRaw := TwoZoneReach.root (Or.inr rfl)
          have hbr56 := borrowStepH_trans hbr5 (borrowStepH_anti hSsub1 hbr6)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hcut.isDefEqCore_ok hk hv hm6 hfpS2 hWscIn2 (hS1sub2 s (hSsub1 s hSs)) hdwscE
              (liveExprIn_mono_on hbr56.1 hfp.1 hSs hdsE) hlcW hlcS hcohW hcohS htrW htrS
              (Or.inl ⟨IsDefEqCastB.refl_r hdeqW, hsT⟩)
              fun ok eq err H7 m7 hbr7 hm7 heq => ?_)
          have hfrW7 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hWscIn2 (hs.inv_wf hm7)
            (hs.inv_noDangling hm7) hfrWsc hbr7
          have hfpS17 := liveFootprint_mono_on hfpS1 hfrW7.1.1
          dsimp only; cases ok
          · simp only [↓reduceIte]
            ecallC2 hs.dec_drop_ok H7 S1 Fr Δ lps k wscRaw m7 _ hm7 hfpS17 hfrW7.2.1
              fun _ H8 m8 hst8 hm8 => ?_
            have hbr58 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm7) (hs.inv_noDangling hm7)
              (hs.inv_wf hm8) (hs.inv_noDangling hm8) hfrW7 hst8
            have hfrSc8 := freshOwnedH_comp_borrow hfp hSsub1 hScIn1 (hs.inv_wf hm8)
              (hs.inv_noDangling hm8) hfrSc hbr58
            ecallC2 hs.dec_drop_ok H8 S Fr Δ lps k scRaw m8 _ hm8
              (liveFootprint_mono_on hfp hfrSc8.1.1) hfrSc8.2.1 fun _ H9 m9 hst9 hm9 =>
                hQ false 0#32 err H9 m9
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm8) (hs.inv_noDangling hm8)
                    (hs.inv_wf hm9) (hs.inv_noDangling hm9) hfrSc8 hst9)
                  hm9 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecallC2 hs.dec_drop_ok H7 S1 Fr Δ lps k wscRaw m7 _ hm7 hfpS17 hfrW7.2.1
              fun _ H8 m8 hst8 hm8 => ?_
            have hbr58 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm7) (hs.inv_noDangling hm7)
              (hs.inv_wf hm8) (hs.inv_noDangling hm8) hfrW7 hst8
            have hfrSc8 := freshOwnedH_comp_borrow hfp hSsub1 hScIn1 (hs.inv_wf hm8)
              (hs.inv_noDangling hm8) hfrSc hbr58
            ecallC2 hs.dec_drop_ok H8 S Fr Δ lps k scRaw m8 _ hm8
              (liveFootprint_mono_on hfp hfrSc8.1.1) hfrSc8.2.1 fun _ H9 m9 hst9 hm9 =>
                hQ true (if eq then 1#32 else 0#32) 0#32 H9 m9
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm8) (hs.inv_noDangling hm8)
                    (hs.inv_wf hm9) (hs.inv_noDangling hm9) hfrSc8 hst9) hm9 fun _ h1 => by
                  cases eq
                  · cases h1
                  · exact hcast (.trans hdeqSc (.trans hdeqW (heq rfl rfl)))
    · cases hcontra

theorem rank5_isPropH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hlkInfLt : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkInfSortLt : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          LiveExprIn H' r (.sort (.succ uE))) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hsort : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    (hsortSort : ∀ {H S Fr k Δ lps e uE s m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) → LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        (res = true →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemS : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec]
  by_cases hSortCase : ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
  · obtain ⟨u0E, u0', hst0, hu0L⟩ := hSortCase
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (hlkInfSortLt hk hm hfp hSe hd hst0 hu0L fun raw H1 m1 hbr1 hm1 hty => ?_)
    refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (hty h0).1)
      (fun ec H' m' hbr' hm' => hQ false false ec H' m' hbr' hm' fun hc => by cases hc)
      (fun hraw => ?_)
    obtain ⟨hfrRaw, k1, hk1lt, hm1k1, hdrE⟩ := hty hraw
    have hk1le : k1 ≤ k := Nat.le_of_lt hk1lt
    have hk1fl : k1 ≤ fl := Nat.le_trans hk1le hk
    have hltS : kBudget M k1 4 0 ≤ kBudget M k 5 0 - 1 :=
      kBudget_sub1_fuel hk1lt (by omega) (Nat.zero_le M)
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    let S1 := HeapReach H1 (fun p => S p ∨ p = raw)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1k1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hRawIn1 : S1 raw := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn hltS hmemS
      (hsortSort hk1fl hm1k1 hfpS1 hRawIn1 (Or.inr hRawIn1) hdrE
        fun okS s errS H2 m2 hbr2 hm2 hs2 => ?_); dsimp only
    cases okS
    · simp only [↓reduceIte]
      have hfrRaw2 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm2)
        (hs.inv_noDangling hm2) hfrRaw hbr2
      ecallC2 hs.dec_drop_ok H2 S Fr Δ lps k1 raw m2 _ hm2 (liveFootprint_mono_on hfp hfrRaw2.1.1)
        hfrRaw2.2.1 fun _ H3 m3 hst3 hm3 =>
          hQ false false errS H3 m3
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
              (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrRaw2 hst3)
            (hs.inv_mono hk1le hm3) fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrS, hdS⟩ := hs2 rfl
      have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
      let S2 := HeapReach H2 (fun p => S1 p ∨ p = s)
      have hfpS2 : LiveFootprint H2 S2 :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
          hp.elim (hfpS12.2 p) (· ▸ liveExprIn_liveObjAtH hdS)
      have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSIn2 : S2 s := TwoZoneReach.root (Or.inr rfl)
      ecallC2 hs.ctorGet_ok H2 Fr Δ lps k1 s (.sort (.succ u0E)) 0#32 m2 _ hm2 hdS
        (by simp [lkExprNumObjFields]) fun uP m3 hm3 _ huP _ _ _ _ _ _ _ _ _ _ _ => ?_
      ecallC2 hs.normZero_ok H2 S2 Fr Δ lps k1 uP (.succ u0E) m3 _ hm3 hfpS2
        (huP rfl (.succ u0E) rfl) fun z H4 m4 hbr4 hm4 hz => ?_; dsimp only
      have hfrS4 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hSIn2 (hs.inv_wf hm4)
        (hs.inv_noDangling hm4) hfrS hbr4
      have hfpS14 := liveFootprint_mono_on hfpS1 hfrS4.1.1
      by_cases hz2 : z = 2#32
      · rw [ite_eq_left hz2]
        refine fullFailH hs hm4 (liveFootprint_mono_on hfpS2 hbr4.1)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5' m5 hbr5' hm5 => ?_
        have hfrS5 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hSIn2 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrS (borrowStepH_trans hbr4 hbr5')
        ecallC2 hs.dec_drop_ok H5' S1 Fr Δ lps k1 s m5 _ hm5 (liveFootprint_mono_on hfpS1 hfrS5.1.1)
          hfrS5.2.1 fun _ H6 m6 hst6 hm6 => ?_
        have hbr16 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrS5 hst6
        have hfrRaw6 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm6)
          (hs.inv_noDangling hm6) hfrRaw hbr16
        ecallC2 hs.dec_drop_ok H6 S Fr Δ lps k1 raw m6 _ hm6
          (liveFootprint_mono_on hfp hfrRaw6.1.1) hfrRaw6.2.1 fun _ H7 m7 hst7 hm7 =>
            hQ false false ec H7 m7
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrRaw6 hst7)
              (hs.inv_mono hk1le hm7) fun hc => by cases hc
      · rw [ite_eq_right hz2]
        ecallC2 hs.dec_drop_ok H4 S1 Fr Δ lps k1 s m4 _ hm4 hfpS14 hfrS4.2.1
          fun _ H5 m5 hst5 hm5 => ?_
        have hbr15 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm4) (hs.inv_noDangling hm4)
          (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrS4 hst5
        have hfrRaw5 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrRaw hbr15
        ecallC2 hs.dec_drop_ok H5 S Fr Δ lps k1 raw m5 _ hm5
          (liveFootprint_mono_on hfp hfrRaw5.1.1) hfrRaw5.2.1 fun _ H6 m6 hst6 hm6 =>
            hQ true (decide (z ≠ 0#32)) 0#32 H6 m6
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrRaw5 hst6)
              (hs.inv_mono hk1le hm6) fun _ =>
                ⟨k1, hk1lt, hm6, fun hdec => by
                  have hZ := hz hz2 (of_decide_eq_true hdec) (.succ u0')
                    (by simp [lkLevelToVLevel, hu0L])
                  have h0 := hZ v; simp [VLevel.eval] at h0⟩
  · have hpreT : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE :=
      hpre.resolve_right hSortCase
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (hlkInfLt hk hv hm hfp hSe hd hlc hpreT fun raw H1 m1 hbr1 hm1 hty => ?_)
    refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (hty h0).1)
      (fun ec H' m' hbr' hm' => hQ false false ec H' m' hbr' hm' fun hc => by cases hc)
      (fun hraw => ?_)
    obtain ⟨hfrRaw, k1, hk1lt, hm1k1, rE, e', r', w, hdrE, hlcR, hcohR, _, htrE, htrR, hT, hBw,
      hrSort⟩ := hty hraw
    have hk1le : k1 ≤ k := Nat.le_of_lt hk1lt
    have hk1fl : k1 ≤ fl := Nat.le_trans hk1le hk
    have hltS : kBudget M k1 4 0 ≤ kBudget M k 5 0 - 1 :=
      kBudget_sub1_fuel hk1lt (by omega) (Nat.zero_le M)
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    let S1 := HeapReach H1 (fun p => S p ∨ p = raw)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1k1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hRawIn1 : S1 raw := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn hltS hmemS
      (hsort hk1fl hv hm1k1 hfpS1 hRawIn1 (Or.inr hRawIn1) ⟨rE, hdrE, hlcR, hcohR, htrR⟩ hBw hrSort
        fun okS s errS H2 m2 hbr2 hm2 hs2 => ?_); dsimp only
    cases okS
    · simp only [↓reduceIte]
      have hfrRaw2 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm2)
        (hs.inv_noDangling hm2) hfrRaw hbr2
      ecallC2 hs.dec_drop_ok H2 S Fr Δ lps k1 raw m2 _ hm2 (liveFootprint_mono_on hfp hfrRaw2.1.1)
        hfrRaw2.2.1 fun _ H3 m3 hst3 hm3 =>
          hQ false false errS H3 m3
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
              (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrRaw2 hst3)
            (hs.inv_mono hk1le hm3) fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrS, uE, u', hdS, huL, _, hdeq⟩ := hs2 rfl
      have hwfU : u'.WF lps.length := lkLevelToVLevel_wf huL
      have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
      let S2 := HeapReach H2 (fun p => S1 p ∨ p = s)
      have hfpS2 : LiveFootprint H2 S2 :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
          hp.elim (hfpS12.2 p) (· ▸ liveExprIn_liveObjAtH hdS)
      have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSIn2 : S2 s := TwoZoneReach.root (Or.inr rfl)
      ecallC2 hs.ctorGet_ok H2 Fr Δ lps k1 s (.sort uE) 0#32 m2 _ hm2 hdS
        (by simp [lkExprNumObjFields]) fun uP m3 hm3 _ huP _ _ _ _ _ _ _ _ _ _ _ => ?_
      ecallC2 hs.normZero_ok H2 S2 Fr Δ lps k1 uP uE m3 _ hm3 hfpS2 (huP rfl uE rfl)
        fun z H4 m4 hbr4 hm4 hz => ?_; dsimp only
      have hfrS4 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hSIn2 (hs.inv_wf hm4)
        (hs.inv_noDangling hm4) hfrS hbr4
      have hfpS14 := liveFootprint_mono_on hfpS1 hfrS4.1.1
      by_cases hz2 : z = 2#32
      · rw [ite_eq_left hz2]
        refine fullFailH hs hm4 (liveFootprint_mono_on hfpS2 hbr4.1)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5' m5 hbr5' hm5 => ?_
        have hfrS5 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hSIn2 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrS (borrowStepH_trans hbr4 hbr5')
        ecallC2 hs.dec_drop_ok H5' S1 Fr Δ lps k1 s m5 _ hm5 (liveFootprint_mono_on hfpS1 hfrS5.1.1)
          hfrS5.2.1 fun _ H6 m6 hst6 hm6 => ?_
        have hbr16 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrS5 hst6
        have hfrRaw6 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm6)
          (hs.inv_noDangling hm6) hfrRaw hbr16
        ecallC2 hs.dec_drop_ok H6 S Fr Δ lps k1 raw m6 _ hm6
          (liveFootprint_mono_on hfp hfrRaw6.1.1) hfrRaw6.2.1 fun _ H7 m7 hst7 hm7 =>
            hQ false false ec H7 m7
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrRaw6 hst7)
              (hs.inv_mono hk1le hm7) fun hc => by cases hc
      · rw [ite_eq_right hz2]
        ecallC2 hs.dec_drop_ok H4 S1 Fr Δ lps k1 s m4 _ hm4 hfpS14 hfrS4.2.1
          fun _ H5 m5 hst5 hm5 => ?_
        have hbr15 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm4) (hs.inv_noDangling hm4)
          (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrS4 hst5
        have hfrRaw5 := freshOwnedH_comp_borrow hfp hSsub1 hRawIn1 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrRaw hbr15
        ecallC2 hs.dec_drop_ok H5 S Fr Δ lps k1 raw m5 _ hm5
          (liveFootprint_mono_on hfp hfrRaw5.1.1) hfrRaw5.2.1 fun _ H6 m6 hst6 hm6 =>
            hQ true (decide (z ≠ 0#32)) 0#32 H6 m6
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrRaw5 hst6)
              (hs.inv_mono hk1le hm6) fun _ =>
                ⟨k1, hk1lt, hm6, fun hdec =>
                  let hZ : u'.IsZero := hz hz2 (of_decide_eq_true hdec) u' huL
                  ⟨fun uE' u'' hst huL' => hSortCase ⟨uE', u'', hst, huL'⟩,
                   e', htrE, HasTypeCastB.sort_equiv (.defeq hBw hdeq hT) hwfU trivial hZ
                     (by rw [hZ v]; exact hmE.inBound_wf.2.1)⟩⟩

/-! ## 2. Core Rank `7..8` Proofs (`is_def_eq_proof_irrel`, `is_def_eq_unit_like`) -/

theorem rank7_isDefEqProofIrrelH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hlkInf : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkInfSort : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort (.succ uE))) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkProp : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero)) →
        Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hdefEq : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
      LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → eq = true →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
        Q (ok, eq, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
        (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_proof_irrel) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqProofIrrelSpec]
  have hSortBranch : ∀ uE u', lkStripMData tE = .sort uE → lkLevelToVLevel lps uE = some u' →
      leanTcIsDefEqProofIrrelSpec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
        (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
    fun uE u' hstT huL => by
      dsimp only [leanTcIsDefEqProofIrrelSpec]
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hlkInfSort hk hm hfp hSt hdtE hstT huL fun rawT H1 m1 hbr1 hm1 htt => ?_)
      refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (htt h0).1)
        (fun ec H' m' hbr' hm' => hQ false 0#32 ec H' m' hbr' hm' fun hc => by cases hc)
        (fun hrawT => ?_)
      obtain ⟨hfrT, hdP1E⟩ := htt hrawT
      have hfp1 := liveFootprint_mono_on hfp hbr1.1
      let S1 := HeapReach H1 (fun p => S p ∨ p = rawT)
      have hfpS1 : LiveFootprint H1 S1 :=
        liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
          hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdP1E)
      have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hTIn1 : S1 rawT := TwoZoneReach.root (Or.inr rfl)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
        (hlkProp hk hv hm1 hfpS1 hTIn1 hdP1E (lkExprLC_sort _)
          (Or.inr ⟨.succ uE, .succ u', rfl, by simp [lkLevelToVLevel, huL]⟩)
          fun p H2 m2 hbr2 hm2 hp => ?_); dsimp only
      have hfrT2 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm2)
        (hs.inv_noDangling hm2) hfrT hbr2
      by_cases hp2 : p = 2#32
      · rw [ite_eq_left hp2]
        refine fullErrCodeH hs hm2 (liveFootprint_mono_on hfpS1 hbr2.1)
          fun ec H3' m3 hbr3' hm3 => ?_
        have hfrT3 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm3)
          (hs.inv_noDangling hm3) hfrT (borrowStepH_trans hbr2 hbr3')
        ecallC2 hs.dec_drop_ok H3' S Fr Δ lps k rawT m3 _ hm3
          (liveFootprint_mono_on hfp hfrT3.1.1) hfrT3.2.1 fun _ H4 m4 hst4 hm4 =>
            hQ false 0#32 ec H4 m4
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT3 hst4) hm4 fun hc => by cases hc
      · rw [ite_eq_right hp2]; by_cases hp1 : p ≠ 1#32
        · rw [ite_eq_left hp1]
          ecallC2 hs.dec_drop_ok H2 S Fr Δ lps k rawT m2 _ hm2
            (liveFootprint_mono_on hfp hfrT2.1.1) hfrT2.2.1 fun _ H3 m3 hst3 hm3 =>
              hQ true 2#32 0#32 H3 m3
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
                  (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrT2 hst3) hm3 fun _ hc => by cases hc
        · exfalso
          exact (hp (Decidable.of_not_not hp1)).1 (.succ uE) (.succ u') rfl
            (by simp [lkLevelToVLevel, huL])
  rcases tcDefEqPairCastB_cases hmE hpair with ⟨Tt, htT, hsT, hcast⟩ | ⟨uE, u', rfl, rfl, huL, _⟩
  rotate_left; · exact hSortBranch uE u' rfl huL
  by_cases hBt2 : ∀ uE u', lkStripMData tE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  · refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (hlkInf hk hv hm hfp hSt hdtE hlcT
        ⟨(fun hc => by cases hc), fun _ => ⟨⟨t', Tt, htrT, htT⟩, hBt2⟩⟩
        fun rawT H1 m1 hbr1 hm1 htt => ?_)
    refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (htt h0).1)
      (fun ec H' m' hbr' hm' => hQ false 0#32 ec H' m' hbr' hm' fun hc => by cases hc)
      (fun hrawT => ?_)
    obtain ⟨hfrT, p1E, t1', p1, u1, hdP1E, hlcP1, hcohP1, _, htrT1, htrP1, ht1T, _, hp1Sort⟩ :=
      htt hrawT
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    let S1 := HeapReach H1 (fun p => S p ∨ p = rawT)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdP1E)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hTIn1 : S1 rawT := TwoZoneReach.root (Or.inr rfl)
    have hpropPre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true p1E ∨
        ∃ uE u', lkStripMData p1E = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
      by_cases hpS : ∃ uE u', lkStripMData p1E = .sort uE ∧ lkLevelToVLevel lps uE = some u'
      · exact Or.inr hpS
      · exact Or.inl ⟨(fun hc => by cases hc), fun _ => ⟨⟨p1, .sort u1, htrP1, hp1Sort⟩,
          fun uE u' hst huL => False.elim (hpS ⟨uE, u', hst, huL⟩)⟩⟩
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
      (hlkProp hk hv hm1 hfpS1 hTIn1 hdP1E hlcP1 hpropPre fun p H2 m2 hbr2 hm2 hp => ?_); dsimp only
    have hfrT2 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm2)
      (hs.inv_noDangling hm2) hfrT hbr2
    by_cases hp2 : p = 2#32
    · rw [ite_eq_left hp2]
      refine fullErrCodeH hs hm2 (liveFootprint_mono_on hfpS1 hbr2.1)
        fun ec H3' m3 hbr3' hm3 => ?_
      have hfrT3 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm3)
        (hs.inv_noDangling hm3) hfrT (borrowStepH_trans hbr2 hbr3')
      ecallC2 hs.dec_drop_ok H3' S Fr Δ lps k rawT m3 _ hm3 (liveFootprint_mono_on hfp hfrT3.1.1)
        hfrT3.2.1 fun _ H4 m4 hst4 hm4 =>
          hQ false 0#32 ec H4 m4
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm3) (hs.inv_noDangling hm3)
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT3 hst4) hm4 fun hc => by cases hc
    · rw [ite_eq_right hp2]; by_cases hp1 : p ≠ 1#32
      · rw [ite_eq_left hp1]
        ecallC2 hs.dec_drop_ok H2 S Fr Δ lps k rawT m2 _ hm2 (liveFootprint_mono_on hfp hfrT2.1.1)
          hfrT2.2.1 fun _ H3 m3 hst3 hm3 =>
            hQ true 2#32 0#32 H3 m3
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
                (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrT2 hst3) hm3 fun _ hc => by cases hc
      · rw [ite_eq_right hp1]; have hp1E : p = 1#32 := Decidable.of_not_not hp1
        obtain ⟨_, p1b, htrP1b, hp1bProp⟩ := hp hp1E
        have hp1Eq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx p1b p1 (.sort .zero) :=
          hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrP1b htrP1
            (hcohP1.top p1b p1 htrP1b htrP1) hp1bProp
        have hp1Prop : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p1 (.sort .zero) :=
          IsDefEqCastB.refl_r hp1Eq
        have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
        have hbr02 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hbr2)
        have hdsE2 := liveExprIn_mono_on hbr02.1 hfp.1 hSs hdsE
        have hSInS1 : S1 s := hSsub1 s hSs
        have hdrop2 : ∀ ok eq err H4 m4, BorrowStepH S1 H2 H4 → invH H4 Fr Δ lps k m4 →
            ∀ rawS, FreshOwnedH H2 H4 S1 rawS →
            (ok = true → eq = true →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
            (if ok = false then
              cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt rawS
                (cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt rawT
                  (fun m' => Q (false, 0#32, err, ()) m')) m4
             else cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt rawS
                (cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt rawT
                  (fun m' => Q (true, if eq then 1#32 else 0#32, 0#32, ()) m')) m4) :=
          fun ok eq err H4 m4 _ hm4 rawS hfrS4 hres => by
          have hfpS14 := liveFootprint_mono_on hfpS12 hfrS4.1.1
          cases ok
          · simp only [↓reduceIte]
            ecallC2 hs.dec_drop_ok H4 S1 Fr Δ lps k rawS m4 _ hm4 hfpS14 hfrS4.2.1
              fun _ H5 m5 hst5 hm5 => ?_
            have hbr15 := borrowStepH_trans hbr2 (freshOwnedH_drop_to_borrow hfpS12
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5)
              hfrS4 hst5)
            have hfrT5 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm5)
              (hs.inv_noDangling hm5) hfrT hbr15
            ecallC2 hs.dec_drop_ok H5 S Fr Δ lps k rawT m5 _ hm5
              (liveFootprint_mono_on hfp hfrT5.1.1) hfrT5.2.1 fun _ H6 m6 hst6 hm6 =>
                hQ false 0#32 err H6 m6
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                    (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrT5 hst6) hm6 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecallC2 hs.dec_drop_ok H4 S1 Fr Δ lps k rawS m4 _ hm4 hfpS14 hfrS4.2.1
              fun _ H5 m5 hst5 hm5 => ?_
            have hbr15 := borrowStepH_trans hbr2 (freshOwnedH_drop_to_borrow hfpS12
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5)
              hfrS4 hst5)
            have hfrT5 := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm5)
              (hs.inv_noDangling hm5) hfrT hbr15
            ecallC2 hs.dec_drop_ok H5 S Fr Δ lps k rawT m5 _ hm5
              (liveFootprint_mono_on hfp hfrT5.1.1) hfrT5.2.1 fun _ H6 m6 hst6 hm6 =>
                hQ true (if eq then 1#32 else 0#32) 0#32 H6 m6
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                    (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrT5 hst6) hm6 fun _ h1 => by
                  cases eq; · cases h1
                  · exact hres rfl rfl
        by_cases hBs2 : ∀ uE u', lkStripMData sE = .sort uE → lkLevelToVLevel lps uE = some u' →
            InBound (u'.eval v + 2)
        · have hsPre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true sE :=
            ⟨(fun hc => by cases hc), fun _ => by
              refine ⟨?_, hBs2⟩
              rcases hsT with ⟨Ts, hsTs⟩ | ⟨uE, u', rfl, rfl, huL⟩
              · exact ⟨s', Ts, htrS, hsTs⟩
              · exact ⟨.sort u', .sort (.succ u'), htrS,
                  HasTypeCastB.sort (lkLevelToVLevel_wf huL)
                    (hmE.inBound_wf.2.2 (Nat.le_succ _) (hBs2 uE u' rfl huL))⟩⟩
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
            (hlkInf hk hv hm2 hfpS12 hSInS1 hdsE2 hlcS hsPre fun rawS H3 m3 hbr3 hm3 hst => ?_)
          refine fullAdoptTcResH hs hfpS12 hbr3 hm3 (fun h0 => (hst h0).1)
            (fun ec H' m' hbr' hm' => by
              have hfrT' := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm')
                (hs.inv_noDangling hm') hfrT (borrowStepH_trans hbr2 hbr')
              ecallC2 hs.dec_drop_ok H' S Fr Δ lps k rawT m' _ hm'
                (liveFootprint_mono_on hfp hfrT'.1.1) hfrT'.2.1 fun _ H4 m4 hst4 hm4 =>
                  hQ false 0#32 ec H4 m4
                    (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                      (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT' hst4) hm4 fun hc => by cases hc)
            (fun hrawS => ?_)
          obtain ⟨hfrS, p2E, s1', p2, u2, hdP2E, hlcP2, hcohP2, _, htrS1, htrP2, hs1T, _,
            hp2Sort⟩ := hst hrawS
          have hfpS13 := liveFootprint_mono_on hfpS12 hbr3.1
          let S2 := HeapReach H3 (fun p => S1 p ∨ p = rawS)
          have hfpS2 : LiveFootprint H3 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
              hp.elim (hfpS13.2 p) (· ▸ liveExprIn_liveObjAtH hdP2E)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSIn2 : S2 rawS := TwoZoneReach.root (Or.inr rfl)
          have hdP1E3 := liveExprIn_mono_on (borrowStepH_trans hbr2 hbr3).1 hfpS1.1 hTIn1 hdP1E
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hdefEq hk hv hm3 hfpS2 (hS1sub2 rawT hTIn1) hSIn2 hdP1E3 hdP2E hlcP1 hlcP2 hcohP1
              hcohP2 htrP1 htrP2 (tcDefEqPairCastB_of_typed hp1Prop hp2Sort)
              fun ok eq err H4 m4 hbr4 hm4 heq => ?_)
          have hfrS4 := freshOwnedH_comp_borrow hfpS12 hS1sub2 hSIn2 (hs.inv_wf hm4)
            (hs.inv_noDangling hm4) hfrS hbr4
          exact hdrop2 ok eq err H4 m4 hfrS4.1 hm4 rawS hfrS4 fun hok heqT => by
            have hdeq1 := tcCast_defeq_proof_irrel_sound (u2 := .zero) hmE.inBound_wf hp1Prop
              trivial (fun _ => rfl) ht1T hs1T hmE.inBound_wf.1 (heq hok heqT)
            have htEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ)
              htrT htrT1 (hcohT.top t' t1' htrT htrT1) htT
            have hdeqA := hmE.metaCast.defeq_cast hdeq1 (IsDefEqCastB.refl_r htEq)
            have hsEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ)
              htrS1 htrS (hcohS.top s1' s' htrS1 htrS) (IsDefEqCastB.refl_r hdeqA)
            exact hcast (.trans htEq (.trans hdeqA hsEq))
        · obtain ⟨uSE, uS', hstS, huSL, hNotBs2⟩ := not_forall_sort_ex hBs2
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
            (hlkInfSort hk hm2 hfpS12 hSInS1 hdsE2 hstS huSL fun rawS H3 m3 hbr3 hm3 hst => ?_)
          refine fullAdoptTcResH hs hfpS12 hbr3 hm3 (fun h0 => (hst h0).1)
            (fun ec H' m' hbr' hm' => by
              have hfrT' := freshOwnedH_comp_borrow hfp hSsub1 hTIn1 (hs.inv_wf hm')
                (hs.inv_noDangling hm') hfrT (borrowStepH_trans hbr2 hbr')
              ecallC2 hs.dec_drop_ok H' S Fr Δ lps k rawT m' _ hm'
                (liveFootprint_mono_on hfp hfrT'.1.1) hfrT'.2.1 fun _ H4 m4 hst4 hm4 =>
                  hQ false 0#32 ec H4 m4
                    (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                      (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrT' hst4) hm4 fun hc => by cases hc)
            (fun hrawS => ?_)
          obtain ⟨hfrS, hdP2E⟩ := hst hrawS
          have hfpS13 := liveFootprint_mono_on hfpS12 hbr3.1
          let S2 := HeapReach H3 (fun p => S1 p ∨ p = rawS)
          have hfpS2 : LiveFootprint H3 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
              hp.elim (hfpS13.2 p) (· ▸ liveExprIn_liveObjAtH hdP2E)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSIn2 : S2 rawS := TwoZoneReach.root (Or.inr rfl)
          have hdP1E3 := liveExprIn_mono_on (borrowStepH_trans hbr2 hbr3).1 hfpS1.1 hTIn1 hdP1E
          have huSL1 : lkLevelToVLevel lps (.succ uSE) = some (.succ uS') := by
            simp [lkLevelToVLevel, huSL]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hdefEq hk hv hm3 hfpS2 (hS1sub2 rawT hTIn1) hSIn2 hdP1E3 hdP2E hlcP1 (lkExprLC_sort _)
              hcohP1 (trExprCohSub_of_noProj trivial) htrP1 (.sort huSL1)
              (Or.inl ⟨hp1Prop, Or.inr ⟨.succ uSE, .succ uS', rfl, rfl, huSL1⟩⟩)
              fun ok eq err H4 m4 hbr4 hm4 heq => ?_)
          have hfrS4 := freshOwnedH_comp_borrow hfpS12 hS1sub2 hSIn2 (hs.inv_wf hm4)
            (hs.inv_noDangling hm4) hfrS hbr4
          exact hdrop2 ok eq err H4 m4 hfrS4.1 hm4 rawS hfrS4 fun hok heqT =>
            False.elim (hNotBs2 (hmE.sort_inv (IsDefEqCastB.refl_r (heq hok heqT))))
  · obtain ⟨uE, u', hstT, huL, _⟩ := not_forall_sort_ex hBt2
    exact hSortBranch uE u' hstT huL

theorem rank8_isDefEqUnitLikeH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    (hlkInf : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkInfSort : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort (.succ uE))) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkWhnf : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkWhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hunit : ∀ {H S Fr k Δ lps ty ty' w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S ty →
      denVOfHC InBound bud env oc lkenv lps v H Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
        (rt, tc, ty, ()) m Q (fun _ _ _ _ => False))
    (hunitSort : ∀ {H S Fr k Δ lps ty uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S ty → LiveExprIn H ty (.sort uE) →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
        (rt, tc, ty, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC2)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC2)
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_unit_like) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqUnitLikeSpec]
  have hSortBranch : ∀ uE u', lkStripMData tE = .sort uE → lkLevelToVLevel lps uE = some u' →
      leanTcIsDefEqUnitLikeSpec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1))
        (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := fun uE u' hstT huL => by
    dsimp only [leanTcIsDefEqUnitLikeSpec]
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (hlkInfSort hk hm hfp hSt hdtE hstT huL fun rawTt0 H1 m1 hbr1 hm1 htt0 => ?_)
    refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (htt0 h0).1)
      (fun ec H' m' hbr' hm' => hQ false false ec H' m' hbr' hm' fun hc => by cases hc)
      (fun h0 => ?_)
    obtain ⟨hfrT0, hdTy0E⟩ := htt0 h0
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    let S1 := HeapReach H1 (fun p => S p ∨ p = rawTt0)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdTy0E)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hT0In1 : S1 rawTt0 := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
      (hlkWhnfSort hk hm1 hfpS1 hT0In1 hdTy0E fun rawTty H2 m2 hbr2 hm2 htTy => ?_)
    refine fullAdoptTcResH hs hfpS1 hbr2 hm2 (fun h0 => (htTy h0).1)
      (fun ec H' m' hbr' hm' => by
        have hfrT0' := freshOwnedH_comp_borrow hfp hSsub1 hT0In1 (hs.inv_wf hm')
          (hs.inv_noDangling hm') hfrT0 hbr'
        ecallC2 hs.dec_drop_ok H' S Fr Δ lps k rawTt0 m' _ hm'
          (liveFootprint_mono_on hfp hfrT0'.1.1) hfrT0'.2.1 fun _ H3 m3 hst3 hm3 =>
            hQ false false ec H3 m3
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrT0' hst3) hm3 fun hc => by cases hc)
      (fun hty0 => ?_)
    obtain ⟨hfrTty, hdT1⟩ := htTy hty0
    have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
    let S2 := HeapReach H2 (fun p => S1 p ∨ p = rawTty)
    have hfpS2 : LiveFootprint H2 S2 :=
      liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
        hp.elim (hfpS12.2 p) (· ▸ liveExprIn_liveObjAtH hdT1)
    have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hTtyIn2 : S2 rawTty := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
      (hunitSort hk hm2 hfpS2 hTtyIn2 hdT1 fun okU ul errU H3 m3 hbr3 hm3 hul => ?_); dsimp only
    have hdrop2 : ∀ ok res err, (ok = true → res = true → False) →
        cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTty
          (cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTt0
            (fun m' => Q (ok, res, err, ()) m')) m3 := fun ok res err hf => by
      have hfrTty3 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hTtyIn2 (hs.inv_wf hm3)
        (hs.inv_noDangling hm3) hfrTty hbr3
      ecallC2 hs.dec_drop_ok H3 S1 Fr Δ lps k rawTty m3 _ hm3
        (liveFootprint_mono_on hfpS1 hfrTty3.1.1) hfrTty3.2.1 fun _ H4 m4 hst4 hm4 => ?_
      have hbr14 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
        (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrTty3 hst4
      have hfrT04 := freshOwnedH_comp_borrow hfp hSsub1 hT0In1 (hs.inv_wf hm4)
        (hs.inv_noDangling hm4) hfrT0 hbr14
      ecallC2 hs.dec_drop_ok H4 S Fr Δ lps k rawTt0 m4 _ hm4
        (liveFootprint_mono_on hfp hfrT04.1.1) hfrT04.2.1 fun _ H5 m5 hst5 hm5 =>
          hQ ok res err H5 m5
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
              (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrT04 hst5) hm5
            fun hok hres => False.elim (hf hok hres)
    cases okU
    · simp only [↓reduceIte]; exact hdrop2 false false errU fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases ul
      · simp only [↓reduceIte]; exact hdrop2 true false 0#32 fun _ hc => by cases hc
      · exact False.elim (hul rfl rfl)
  rcases tcDefEqPairCastB_cases hmE hpair with ⟨Tt, htT, hsT, hcast⟩ | ⟨uE, u', rfl, rfl, huL, _⟩
  rotate_left; · exact hSortBranch uE u' rfl huL
  by_cases hBt2 : ∀ uE u', lkStripMData tE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  · refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (hlkInf hk hv hm hfp hSt hdtE hlcT
        ⟨(fun hc => by cases hc), fun _ => ⟨⟨t', Tt, htrT, htT⟩, hBt2⟩⟩
        fun rawTt0 H1 m1 hbr1 hm1 htt0 => ?_)
    refine fullAdoptTcResH hs hfp hbr1 hm1 (fun h0 => (htt0 h0).1)
      (fun ec H' m' hbr' hm' => hQ false false ec H' m' hbr' hm' fun hc => by cases hc)
      (fun h0 => ?_)
    obtain ⟨hfrT0, ty0E, t1', ty0, u0, hdTy0E, hlc0, hcoh0, _, htrT1, htrTy0, ht1T, hBu0,
      hty0Sort⟩ := htt0 h0
    have hfp1 := liveFootprint_mono_on hfp hbr1.1
    let S1 := HeapReach H1 (fun p => S p ∨ p = rawTt0)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdTy0E)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hT0In1 : S1 rawTt0 := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
      (hlkWhnf hk hv hm1 hfpS1 hT0In1 ⟨ty0E, hdTy0E, hlc0, hcoh0, htrTy0⟩ hty0Sort
        fun rawTty H2 m2 hbr2 hm2 htTy => ?_)
    refine fullAdoptTcResH hs hfpS1 hbr2 hm2 (fun h0 => (htTy h0).1)
      (fun ec H' m' hbr' hm' => by
        have hfrT0' := freshOwnedH_comp_borrow hfp hSsub1 hT0In1 (hs.inv_wf hm')
          (hs.inv_noDangling hm') hfrT0 hbr'
        ecallC2 hs.dec_drop_ok H' S Fr Δ lps k rawTt0 m' _ hm'
          (liveFootprint_mono_on hfp hfrT0'.1.1) hfrT0'.2.1 fun _ H3 m3 hst3 hm3 =>
            hQ false false ec H3 m3
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrT0' hst3) hm3 fun hc => by cases hc)
      (fun hty0 => ?_)
    obtain ⟨hfrTty, T1, hdT1, hdeqT⟩ := htTy hty0
    have ht1T1 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t1' T1 :=
      .defeq hBu0 hdeqT ht1T
    have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
    let S2 := HeapReach H2 (fun p => S1 p ∨ p = rawTty)
    have hfpS2 : LiveFootprint H2 S2 :=
      liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
        hp.elim (hfpS12.2 p) (· ▸ denVOfHC_liveObjAtH hdT1)
    have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hTtyIn2 : S2 rawTty := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
      (hunit hk hv hm2 hfpS2 hTtyIn2 hdT1 hBu0 (IsDefEqCastB.refl_r hdeqT)
        fun okU ul errU H3 m3 hbr3 hm3 hul => ?_); dsimp only
    have hdrop2 : ∀ ok res err Hx mx, BorrowStepH S2 H2 Hx → invH Hx Fr Δ lps k mx →
        (ok = true → res = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
        cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTty
          (cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTt0
            (fun m' => Q (ok, res, err, ()) m')) mx := fun ok res err Hx mx hbrx hmx hres => by
      have hfrTtyx := freshOwnedH_comp_borrow hfpS1 hS1sub2 hTtyIn2 (hs.inv_wf hmx)
        (hs.inv_noDangling hmx) hfrTty hbrx
      ecallC2 hs.dec_drop_ok Hx S1 Fr Δ lps k rawTty mx _ hmx
        (liveFootprint_mono_on hfpS1 hfrTtyx.1.1) hfrTtyx.2.1 fun _ Hy my hsty hmy => ?_
      have hbr1y := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hmx) (hs.inv_noDangling hmx)
        (hs.inv_wf hmy) (hs.inv_noDangling hmy) hfrTtyx hsty
      have hfrT0y := freshOwnedH_comp_borrow hfp hSsub1 hT0In1 (hs.inv_wf hmy)
        (hs.inv_noDangling hmy) hfrT0 hbr1y
      ecallC2 hs.dec_drop_ok Hy S Fr Δ lps k rawTt0 my _ hmy
        (liveFootprint_mono_on hfp hfrT0y.1.1) hfrT0y.2.1 fun _ Hz mz hstz hmz =>
          hQ ok res err Hz mz
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hmy) (hs.inv_noDangling hmy)
              (hs.inv_wf hmz) (hs.inv_noDangling hmz) hfrT0y hstz) hmz hres
    cases okU
    · simp only [↓reduceIte]; exact hdrop2 false false errU H3 m3 hbr3 hm3 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases ul
      · simp only [↓reduceIte]; exact hdrop2 true false 0#32 H3 m3 hbr3 hm3 fun _ hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hfpS23 := liveFootprint_mono_on hfpS2 hbr3.1
        have hbr03 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1
          (borrowStepH_trans hbr2 (borrowStepH_anti hS1sub2 hbr3)))
        have hdsE3 := liveExprIn_mono_on hbr03.1 hfp.1 hSs hdsE
        have hSInS2 : S2 s := hS1sub2 s (hSsub1 s hSs)
        have hdrop3 : ∀ ok r err H5 m5, BorrowStepH S2 H3 H5 → invH H5 Fr Δ lps k m5 →
            ∀ rawSty, FreshOwnedH H3 H5 S2 rawSty →
            (ok = true → r = true →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
            cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawSty
              (cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTty
                (cDec (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1)) rt rawTt0
                  (fun m' => Q (ok, r, err, ()) m'))) m5 :=
          fun ok r err H5 m5 _ hm5 rawSty hfrS5 hres => by
          ecallC2 hs.dec_drop_ok H5 S2 Fr Δ lps k rawSty m5 _ hm5
            (liveFootprint_mono_on hfpS23 hfrS5.1.1) hfrS5.2.1 fun _ H6 m6 hst6 hm6 =>
              hdrop2 ok r err H6 m6 (borrowStepH_trans hbr3 (freshOwnedH_drop_to_borrow hfpS23
                (hs.inv_wf hm5) (hs.inv_noDangling hm5) (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                hfrS5 hst6)) hm6 hres
        by_cases hBs2 : ∀ uE u', lkStripMData sE = .sort uE → lkLevelToVLevel lps uE = some u' →
            InBound (u'.eval v + 2)
        · have hsPre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true sE :=
            ⟨(fun hc => by cases hc), fun _ => by
              refine ⟨?_, hBs2⟩
              rcases hsT with ⟨Ts, hsTs⟩ | ⟨uE, u', rfl, rfl, huL⟩
              · exact ⟨s', Ts, htrS, hsTs⟩
              · exact ⟨.sort u', .sort (.succ u'), htrS,
                  HasTypeCastB.sort (lkLevelToVLevel_wf huL)
                    (hmE.inBound_wf.2.2 (Nat.le_succ _) (hBs2 uE u' rfl huL))⟩⟩
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
            (hlkInf hk hv hm3 hfpS23 hSInS2 hdsE3 hlcS hsPre
              fun rawSty H4 m4 hbr4 hm4 hsTy => ?_)
          refine fullAdoptTcResH hs hfpS23 hbr4 hm4 (fun h0 => (hsTy h0).1)
            (fun ec H' m' hbr' hm' =>
              hdrop2 false false ec H' m' (borrowStepH_trans hbr3 hbr') hm' fun hc => by cases hc)
            (fun hst0 => ?_)
          obtain ⟨hfrSty, T2E, s1', T2, u2, hdT2E, hlcT2, hcohT2, _, htrS1, htrT2, hs1T, _,
            hT2Sort⟩ := hsTy hst0
          have hfpS24 := liveFootprint_mono_on hfpS23 hbr4.1
          let S3 := HeapReach H4 (fun p => S2 p ∨ p = rawSty)
          have hfpS3 : LiveFootprint H4 S3 :=
            liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
              hp.elim (hfpS24.2 p) (· ▸ liveExprIn_liveObjAtH hdT2E)
          have hS2sub3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hStyIn3 : S3 rawSty := TwoZoneReach.root (Or.inr rfl)
          obtain ⟨T1E, hdT1E, hlcT1, hcohT1, htrT1'⟩ := hdT1
          have hdT1E4 := liveExprIn_mono_on (borrowStepH_trans hbr3 hbr4).1 hfpS2.1 hTtyIn2 hdT1E
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hcut.isDefEqCore_ok hk hv hm4 hfpS3 (hS2sub3 rawTty hTtyIn2) hStyIn3 hdT1E4 hdT2E
              hlcT1 hlcT2 hcohT1 hcohT2 htrT1' htrT2
              (tcDefEqPairCastB_of_typed (IsDefEqCastB.refl_r hdeqT) hT2Sort)
              fun ok r err H5 m5 hbr5 hm5 hr => ?_)
          have hfrS5 := freshOwnedH_comp_borrow hfpS23 hS2sub3 hStyIn3 (hs.inv_wf hm5)
            (hs.inv_noDangling hm5) hfrSty hbr5
          exact hdrop3 ok r err H5 m5 hfrS5.1 hm5 rawSty hfrS5 fun hok hrT => by
            have hdeq1 := tcCast_defeq_unit_like_sound hmE.metaCast.closed hmE.curIdx_lt
              (hul rfl rfl) ht1T1 hs1T hBu0 (hr hok hrT)
            have htEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ)
              htrT htrT1 (hcohT.top t' t1' htrT htrT1) htT
            have hdeqA := hmE.metaCast.defeq_cast hdeq1 (IsDefEqCastB.refl_r htEq)
            have hsEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ)
              htrS1 htrS (hcohS.top s1' s' htrS1 htrS) (IsDefEqCastB.refl_r hdeqA)
            exact hcast (.trans htEq (.trans hdeqA hsEq))
        · obtain ⟨uSE, uS', hstS, huSL, hNotBs2⟩ := not_forall_sort_ex hBs2
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
            (hlkInfSort hk hm3 hfpS23 hSInS2 hdsE3 hstS huSL fun rawSty H4 m4 hbr4 hm4 hsTy => ?_)
          refine fullAdoptTcResH hs hfpS23 hbr4 hm4 (fun h0 => (hsTy h0).1)
            (fun ec H' m' hbr' hm' =>
              hdrop2 false false ec H' m' (borrowStepH_trans hbr3 hbr') hm' fun hc => by cases hc)
            (fun hst0 => ?_)
          obtain ⟨hfrSty, hdT2E⟩ := hsTy hst0
          have hfpS24 := liveFootprint_mono_on hfpS23 hbr4.1
          let S3 := HeapReach H4 (fun p => S2 p ∨ p = rawSty)
          have hfpS3 : LiveFootprint H4 S3 :=
            liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
              hp.elim (hfpS24.2 p) (· ▸ liveExprIn_liveObjAtH hdT2E)
          have hS2sub3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hStyIn3 : S3 rawSty := TwoZoneReach.root (Or.inr rfl)
          obtain ⟨T1E, hdT1E, hlcT1, hcohT1, htrT1'⟩ := hdT1
          have hdT1E4 := liveExprIn_mono_on (borrowStepH_trans hbr3 hbr4).1 hfpS2.1 hTtyIn2 hdT1E
          have huSL1 : lkLevelToVLevel lps (.succ uSE) = some (.succ uS') := by
            simp [lkLevelToVLevel, huSL]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hcut.isDefEqCore_ok hk hv hm4 hfpS3 (hS2sub3 rawTty hTtyIn2) hStyIn3 hdT1E4 hdT2E
              hlcT1 (lkExprLC_sort _) hcohT1 (trExprCohSub_of_noProj trivial) htrT1'
              (.sort huSL1)
              (Or.inl ⟨IsDefEqCastB.refl_r hdeqT, Or.inr ⟨.succ uSE, .succ uS', rfl, rfl, huSL1⟩⟩)
              fun ok r err H5 m5 hbr5 hm5 hr => ?_)
          have hfrS5 := freshOwnedH_comp_borrow hfpS23 hS2sub3 hStyIn3 (hs.inv_wf hm5)
            (hs.inv_noDangling hm5) hfrSty hbr5
          exact hdrop3 ok r err H5 m5 hfrS5.1 hm5 rawSty hfrS5 fun hok hrT =>
            False.elim (hNotBs2 (hmE.sort_inv (IsDefEqCastB.refl_r (hr hok hrT))))
  · obtain ⟨uE, u', hstT, huL, _⟩ := not_forall_sort_ex hBt2
    exact hSortBranch uE u' hstT huL

/-! ## 3. C-ABI Wrapper Rank Proofs (`lk_tc_*`) -/

theorem rank2_lkInfer_ltH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemL
      (rank1_infer_ltH hcut hk hv hm hfp hSe hd hlc hpre fun ok vR err H1 m1 hbr1 hm1 hok => ?_)⟩
  dsimp only; cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 0#64 H' m' (borrowStepH_trans hbr1 hbr') hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨hfr, k', hk'lt, hm1k', hpost⟩ := hok rfl
    ecallC2 hs.dec_scalar_ok H1 Fr Δ lps k' m1 _ hm1k' fun _ m' hm' =>
      hQ vR H1 m' hbr1 (hs.inv_mono (Nat.le_of_lt hk'lt) hm') fun _ => ⟨hfr, k', hk'lt, hm', hpost⟩

theorem rank2_lkInfer_sort_ltH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE uE u' m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hst : lkStripMData eE = .sort uE)
    (huL : lkLevelToVLevel lps uE = some u')
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        LiveExprIn H' r (.sort (.succ uE))) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemL
      (rank1_infer_sort_ltH hcut hk hm hfp hSe hd hst huL
        fun ok vR err H1 m1 hbr1 hm1 hok => ?_)⟩
  dsimp only; cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 0#64 H' m' (borrowStepH_trans hbr1 hbr') hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨hfr, k', hk'lt, hm1k', hdr⟩ := hok rfl
    ecallC2 hs.dec_scalar_ok H1 Fr Δ lps k' m1 _ hm1k' fun _ m' hm' =>
      hQ vR H1 m' hbr1 (hs.inv_mono (Nat.le_of_lt hk'lt) hm') fun _ => ⟨hfr, k', hk'lt, hm', hdr⟩

theorem rank2_lkInferH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  rank2_lkInfer_ltH hs hcut hk hv hm hfp hSe hd hlc hpre fun r H' m' hbr hm' h =>
    hQ r H' m' hbr hm' fun hr0 => let ⟨hfr, _, _, _, hp⟩ := h hr0; ⟨hfr, hp⟩

theorem rank2_lkCheckH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lpsOld lps e lp eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lpsOld k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps) (hΔ : Δ = .empty ∨ lps = lpsOld)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lpsOld k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcCheckSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_check hmemL
    _ rfl hm hfp hQ
    (rank1_checkH hs hcut hk hv hm hfp hSe hd hdlp hΔ hLvlB
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank2_lkWhnfCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_whnf_core hmemL
    _ rfl hm hfp hQ
    (rank1_whnfCoreH hcut hk hv hm hfp hSe hd heT fun _ _ _ H' _ hbr hm' hr =>
      ⟨H', hbr, hm', fun hok => let ⟨hfr, _, _, _, r', hdr, hdeq⟩ := hr hok; ⟨hfr, r', hdr, hdeq⟩⟩)

theorem rank2_lkIsDefEqH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 2#32 → res ≠ 0#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqSpec]
  exact fullWrapExpBH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_is_def_eq hmemL
    _ rfl hm hfp hQ
    (rank1_isDefEqH hs hcut hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
      hpair fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank3_lkWhnf_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e uE m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.sort uE))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_whnf hmemL
    _ rfl hm hfp hQ (hwhnfSort hk hm hfp hSe hd fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank4_lkEnsureSortCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hes : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortCoreSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_sort_core
    hmemL _ rfl hm hfp hQ
    (hes hk hv hm hfp hSe hSs hd hBw heT fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank4_lkEnsurePiCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hep : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ nm domE bodyE bi A B,
            LiveExprIn H' r (.forallE nm domE bodyE bi) ∧
            lkExprLC (.forallE nm domE bodyE bi) ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
            TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.forallE A B) (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ nm domE bodyE bi A B,
          LiveExprIn H' r (.forallE nm domE bodyE bi) ∧
          lkExprLC (.forallE nm domE bodyE bi) ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.forallE A B) (.sort w)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_pi_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsurePiCoreSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_pi_core
    hmemL _ rfl hm hfp hQ
    (hep hk hv hm hfp hSe hSs hd hBw heT fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank6_lkIsProp_ltH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hprop : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          (res = true →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 2#32 → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC2
  have hmemL : lean__tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC2)
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsPropSpec, cWrapExpB, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemL
      (hprop hk hv hm hfp hSe hd hlc hpre fun ok vR err H1 m1 hbr1 hm1 hok => ?_)⟩
  dsimp only; cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 2#32 H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => (hc rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨k', hk'lt, hm1k', hv'⟩ := hok rfl
    cases vR
    · exact hQ 0#32 H1 m1 hbr1 hm1 fun _ => ⟨k', hk'lt, hm1k', fun hc => by cases hc⟩
    · exact hQ 1#32 H1 m1 hbr1 hm1 fun _ => ⟨k', hk'lt, hm1k', fun _ => hv' rfl⟩

theorem rank6_lkIsPropH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hprop : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          (res = true →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res = 1#32 →
        (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
        ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero)) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  rank6_lkIsProp_ltH hs hprop hk hv hm hfp hSe hd hlc hpre fun res H' m' hbr hm' h =>
    hQ res H' m' hbr hm' fun h1 => let ⟨_, _, _, hres⟩ := h (by rw [h1]; decide); hres h1

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 rank3_lkWhnfH
#assert_std3 rank3_ensureSortCoreH
#assert_std3 rank3_ensureSortCore_sortH
#assert_std3 rank3_ensurePiCoreH
#assert_std3 rank3_tryUnfoldProjAppH
#assert_std3 rank3_tryUnfoldProjApp_sortH
#assert_std3 rank0_whnfCoreCached_sortH
#assert_std3 rank1_whnfCore_sortH
#assert_std3 rank2_lkWhnfCore_sortH
#assert_std3 rank4_ensureSortH
#assert_std3 rank4_ensureSort_sortH
#assert_std3 rank4_ensureTypeH
#assert_std3 rank4_tryStrLitExpH
#assert_std3 rank5_isPropH
#assert_std3 rank7_isDefEqProofIrrelH
#assert_std3 rank8_isDefEqUnitLikeH
#assert_std3 rank2_lkInfer_ltH
#assert_std3 rank2_lkInfer_sort_ltH
#assert_std3 rank2_lkInferH
#assert_std3 rank2_lkCheckH
#assert_std3 rank2_lkWhnfCoreH
#assert_std3 rank2_lkIsDefEqH
#assert_std3 rank3_lkWhnf_sortH
#assert_std3 rank4_lkEnsureSortCoreH
#assert_std3 rank4_lkEnsurePiCoreH
#assert_std3 rank6_lkIsProp_ltH
#assert_std3 rank6_lkIsPropH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
