/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E4 Zero-Algebraic DefEq & LocalCtx: Audit Fact 1, All `5/5` LocalCtx + `2/2` Level Externs,
& `25/25` Bundle (`SingleFile/UnivTcZeroAlgDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of ALL **`25/25`** merged
Wave-E3 real-C0 algebraic externs inside zero-shadowing `sfFullCompiledTcEnv Ψ` (**`0` `Γrem`**!):

1. **Critical Audit Fact 1 (`SF-E3-AlgLctx-Aud`) — Real-C0 `LkLctxPushBagSafeH` & Historical
   Obstruction**:
   - `lkLctxPushGeom_to_scopeExtPosH_S`: proves **`LkLctxScopeExtPosH H' S cur cur'`** (scoped to
     pre-call `S`) + `BorrowStepH` + `FreshOwnedH` + `LctxPushOwnedC` directly from real-C0
     `LkLctxPushGeom` under `LkAllStuck H`!
   - `lkLctxPushGeom_to_pushBagSafeH`: proves the tightened real-C0 joint-bag contract
     **`LkLctxPushBagSafeH H' S cur cur' fv`** (all three transitions: `LkLctxScopeExtPosH H' S`,
     `fv`-before-`cur'`, AND `cur'`-before-`fv`!) + `HeapReach H' (fun p => p = cur') cur` +
     `¬ HeapReach H' (fun p => S p ∨ p = fv) cur'` directly from `LkLctxPushGeom` under
     `LkAllStuck H`!
   - `obstruct_lctxScopeExtPosH_fv_union` (**`0` hypotheses!**): historical/mathematical sharpness
     theorem proving that the legacy over-wide `LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨
     p = fv)) cur cur'` was provably false on real C0 `LkLctxPushGeom` (justifying tightening
     `SF-D5a` & `SF-E1` to `LkLctxPushBagSafeH H' S cur cur' fv`!).
2. **All `5/5` `AlgLctx` Real-C0 Discharges on `SfAssemblyLctxCoreH` (`0` `Γrem`!)**:
   - Target 19/25: `sfZeroAlg_validateFvars_ok` & `sfZeroAlg_validateFvars_u64Vec_ok`.
   - Target 20/25: `sfZeroAlg_mkCdeclFresh_ok` &
     `sfZeroAlg_mkCdeclFresh_discharges_structAlgExt_post` (directly discharging the tightened
     `SfAssemblyStructAlgExt.mkCdeclFresh_ok` postcondition with `LkLctxPushBagSafeH`, `0` `Γrem`!).
   - Target 21/25: `sfZeroAlg_mkLdeclFresh_ok` (exact let-decl mirror).
   - Target 22/25: `sfZeroAlg_mkPiLam_fast_ok` / `sfZeroAlg_mkPiLet_fast_ok` (`0` extra callee
     hyps on `LkExprBindFastOk`, Audit Fact 4).
   - Target 23/25: `sfZeroAlg_lctxMkLambda_fast_ok` (`0` extra callee hyps on `LkExprBindFastOk`) +
     `sfZeroAlg_lctxMkLambda_gen_wp` (parameterized by `LkAlgExprBindCallees`, Audit Fact 4).
3. **Real-C0 `SfZeroAlgStructExt` (`LkLctxPushBagSafeH`), `2/2` `AlgLevel` + `15/15` `DefEqDelta`,
   & Complete `25/25` Master Certificate**:
   - `SfZeroAlgStructExt` & `sfZeroAlg_structExt_of_fullEnv`: directly witnesses the tightened
     real-C0 `LkLctxPushBagSafeH H' S head head' fv` contract matching
     `SfAssemblyStructAlgExt.mkCdeclFresh_ok` (`0` `Γrem`!).
   - Targets 24–25/25 (`SF-E3-AlgLevel`): `sfZeroAlg_levelEquiv_ok`, `sfZeroAlg_levelListEquiv_ok`,
     `sfZeroAlg_tcDeltaLowerOpsCastH_of_compiled` (`15/15` `TcDeltaLowerOpsCastH`, `0` `hcic`!),
     and `sfZeroAlg_tcLowerDefEqDeltaPart_of_compiled` (`5/5` `TcLowerDefEqDeltaPartCastH`, `0`
     mocks!).
   - `sfZeroAlg_all25_certified` & `sfZeroAlg_all23_certified`: directly certify ALL `7` `AlgNatRec`
     + `11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel` `.Has` specs inside `sfFullCompiledTcEnv Ψ`
     (`0` `Γrem`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcLevelListEquivSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  (VLCtxPushFVars vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (lkExprNoFVar vLCtxOfBinders)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  (LiveLamBindersIn LiveLetBindersIn lkMkPiLamPure lkMkPiLetPure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs (LctxPushOwnedC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta (SfAlgExprUnifiedBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcZeroAlgDefEq leaked arch imports: {arch.toList}"

private theorem lkDecStep_of_stuck_or_scalar_ext {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {a : BitVec 64} (hwf0 : LkHeapWf H0)
    (ha : a = 0#64 ∨ isTaggedScalar a = true ∨
      ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt)
    (hst : LkDecStep S a H0 H1) : LkHeapExt H0 H1 := by
  rcases ha with hsc | hsc | ⟨oa, hoa, hsk⟩
  · have hnone : H0 a = none := by
      cases h : H0 a with
      | none => rfl
      | some o => exact False.elim ((hwf0 a o h).1 hsc)
    have hnr : ∀ q o, H0 q = some o → ¬ HeapReach H0 (fun x => x = a) q := by
      intro q o hq hr
      have hgo : ∀ {w}, HeapReach H0 (fun x => x = a) w → H0 w = none := by
        intro w hw; induction hw with
        | root hrt => subst hrt; exact hnone
        | step _ hch ih =>
          rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp1, _⟩⟩, _⟩ |
              ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp1, _⟩⟩, _⟩ <;>
            (try cases hp1) <;> (rw [ih] at ho1; cases ho1)
      rw [hgo hr] at hq; cases hq
    refine ⟨fun q o _ hq => ⟨o, hst.2.2.1 q o hq (hnr q o hq), rfl, rfl, rfl, rfl⟩,
      fun q o o' _ hq hq' hrc => ?_⟩
    have heq := hst.2.2.1 q o hq (hnr q o hq); rw [heq] at hq'; cases hq'; exact hrc
  · have hnone : H0 a = none := by
      cases h : H0 a with
      | none => rfl
      | some o => rw [(hwf0 a o h).2] at hsc; cases hsc
    have hnr : ∀ q o, H0 q = some o → ¬ HeapReach H0 (fun x => x = a) q := by
      intro q o hq hr
      have hgo : ∀ {w}, HeapReach H0 (fun x => x = a) w → H0 w = none := by
        intro w hw; induction hw with
        | root hrt => subst hrt; exact hnone
        | step _ hch ih =>
          rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp1, _⟩⟩, _⟩ |
              ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp1, _⟩⟩, _⟩ <;>
            (try cases hp1) <;> (rw [ih] at ho1; cases ho1)
      rw [hgo hr] at hq; cases hq
    refine ⟨fun q o _ hq => ⟨o, hst.2.2.1 q o hq (hnr q o hq), rfl, rfl, rfl, rfl⟩,
      fun q o o' _ hq hq' hrc => ?_⟩
    have heq := hst.2.2.1 q o hq (hnr q o hq); rw [heq] at hq'; cases hq'; exact hrc
  · obtain ⟨hNe, oa', hoa', hhdr'⟩ := hst.2.2.2.1 oa hoa (Or.inr hsk)
    have hEqA : H1 a = some oa := hst.2.2.2.2 a oa hoa hsk
    refine ⟨fun q o _ hq => ?_, fun q o o' _ hq hq' hrc => ?_⟩
    · by_cases hqa : q = a
      · subst hqa; rw [hoa] at hq; cases hq; exact ⟨oa, hEqA, rfl, rfl, rfl, rfl⟩
      · exact ⟨o, hNe q o hqa hq, rfl, rfl, rfl, rfl⟩
    · by_cases hqa : q = a
      · subst hqa; rw [hoa] at hq; cases hq; rw [hEqA] at hq'; cases hq'; exact hrc
      · have heq := hNe q o hqa hq; rw [heq] at hq'; cases hq'; exact hrc

private theorem lkRcStuck_of_ext_z {H H0 : LkHeapMap} {p : BitVec 64} {o o0 : LkHeapObj}
    (hext : LkHeapExt H H0) (hp : H p = some o) (hp0 : H0 p = some o0)
    (hsk : o.hdr.rc = lkRcStuckSt) : o0.hdr.rc = lkRcStuckSt := by
  rcases hext.2 p o o0 (2 ^ 31) hp hp0 (Or.inr hsk) with ⟨hlt, hub⟩ | hsk'
  · omega
  · exact hsk'

private theorem lkDecStep_pres_allStuck_z {H H0 H1 : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {o : BitVec 64} (hStuck : LkAllStuck H) (hextH0 : LkHeapExt H H0)
    (hst : LkDecStep S_prot o H0 H1) : LkHeapExt H H1 := by
  have hall : ∀ p oH, H p = some oH → ∃ o1, H1 p = some o1 ∧ o1.pay = oH.pay ∧
      o1.hdr.tag = oH.hdr.tag ∧ o1.hdr.other = oH.hdr.other ∧ o1.hdr.csSz = oH.hdr.csSz ∧
      o1.hdr.rc = lkRcStuckSt := fun p oH hp => by
    obtain ⟨o0, ho0, hpay0, ht0, ho0', hcs0⟩ := hextH0.1 p oH trivial hp
    have hsk0 := lkRcStuck_of_ext_z hextH0 hp ho0 (hStuck p oH trivial hp)
    exact ⟨o0, hst.2.2.2.2 p o0 ho0 hsk0, hpay0, ht0, ho0', hcs0, hsk0⟩
  refine ⟨fun p oH _ hp => let ⟨o1, h1, h2, h3, h4, h5, _⟩ := hall p oH hp
    ⟨o1, h1, h2, h3, h4, h5⟩,
    fun p oH o1 _ hp h1 _ => let ⟨o1', h1', _, _, _, _, hsk⟩ := hall p oH hp
      by rw [h1] at h1'; cases h1'; exact Or.inr hsk⟩

private theorem lkHandlesSafe_of_allStuck_z {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) :
    ∀ {l : List (BitVec 64)} {Hcur : LkHeapMap},
      LkHeapExt H Hcur → (∀ x ∈ l, LkLiveObjAtH H x) → LkHandlesSafe Hcur S0 l
  | [], _, _, _ => trivial
  | a :: rest, Hcur, hextC, hAll => by
    intro H0 hwf0 _ hext0
    have hextH0 := hextC.trans hext0
    have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
        ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
      rcases hAll a List.mem_cons_self with rfl | hsc | ⟨oa, hoa⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
        exact Or.inr (Or.inr ⟨oa0, hoa0, lkRcStuck_of_ext_z hextH0 hoa hoa0
          (hStuck a oa trivial hoa)⟩)
    refine ⟨?_, fun H1 _ _ hst => lkHandlesSafe_of_allStuck_z hStuck
      (lkDecStep_pres_allStuck_z hStuck hextH0 hst)
      fun x hx => hAll x (List.mem_cons_of_mem _ hx)⟩
    rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))

private theorem lkHandlesSafe_prepend_stuck_z {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) :
    ∀ {l1 l2 : List (BitVec 64)} {Hcur : LkHeapMap},
      LkHeapExt H Hcur → (∀ x ∈ l1, LkLiveObjAtH H x) →
      (∀ H1, LkHeapExt Hcur H1 → LkHandlesSafe H1 S0 l2) →
      LkHandlesSafe Hcur S0 (l1 ++ l2)
  | [], _, Hcur, _, _, h2 => h2 Hcur (LkHeapExt.refl Hcur)
  | a :: rest, l2, Hcur, hextC, h1, h2 => by
    intro H0 hwf0 _ hext0
    have hextH0 := hextC.trans hext0
    have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
        ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
      rcases h1 a List.mem_cons_self with rfl | hsc | ⟨oa, hoa⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
        exact Or.inr (Or.inr ⟨oa0, hoa0, lkRcStuck_of_ext_z hextH0 hoa hoa0
          (hStuck a oa trivial hoa)⟩)
    refine ⟨?_, fun H1 _ _ hst => ?_⟩
    · rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))
    · have hext01 := lkDecStep_of_stuck_or_scalar_ext hwf0 ha0 hst
      exact lkHandlesSafe_prepend_stuck_z hStuck (hextH0.trans hext01)
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        fun H2 hext12 => h2 H2 (hext0.trans (hext01.trans hext12))

private theorem lkHandlesSafe_of_reach_S0_z {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) :
    ∀ {hs : List (BitVec 64)} {Hcur : LkHeapMap},
      LkHeapExt H Hcur → LkHandlesSafe Hcur (HeapReach H S0) hs → LkHandlesSafe Hcur S0 hs
  | [], _, _, _ => trivial
  | o :: rest, Hcur, hextC, h => by
    intro H0 hwf0 hnd0 hext0
    have hextH0 := hextC.trans hext0
    have hEqSet : HeapReach H0 (fun p => HeapReach H S0 p ∨ ∃ x ∈ rest, p = x) =
        HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest, p = x) := by
      funext p; apply propext; constructor
      · intro hp; induction hp with
        | root hr =>
          rcases hr with hS | hx
          · exact heapReach_fwd_of_leOn hextH0.1.to_on (fun _ h0 => Or.inl h0) hS
          · exact TwoZoneReach.root (Or.inr hx)
        | step _ he ih => exact TwoZoneReach.step ih he
      · exact heapReach_mono_root (fun _ h0 => h0.elim (Or.inl ∘ TwoZoneReach.root) Or.inr) p
    obtain ⟨hdrop, hcont⟩ := h H0 hwf0 hnd0 hext0
    rw [hEqSet] at hdrop
    refine ⟨hdrop, fun H1 hwf1 hnd1 hst => ?_⟩
    have hst' : LkDecStep (HeapReach H0 (fun p => HeapReach H S0 p ∨ ∃ x ∈ rest, p = x))
        o H0 H1 := by rwa [hEqSet]
    exact lkHandlesSafe_of_reach_S0_z hStuck (lkDecStep_pres_allStuck_z hStuck hextH0 hst)
      (hcont H1 hwf1 hnd1 hst')

private def FreshModInvZ (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop) (root : BitVec 64)
    (Hcur : LkHeapMap) : Prop :=
  ∀ p, Hcur p = H0 p ∨
    (HeapReach H0 (fun q => q = root) p ∧
     (∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) ∧
     ((¬ S_prot p ∧ Hcur p = none) ∨
      ∃ o0 o1, H0 p = some o0 ∧ Hcur p = some o1 ∧
        o1.pay = o0.pay ∧ o1.hdr.tag = o0.hdr.tag ∧
        o1.hdr.other = o0.hdr.other ∧ o1.hdr.csSz = o0.hdr.csSz))

private theorem freshModInvZ_refl (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop) (root : BitVec 64) :
    FreshModInvZ H0 S_prot root H0 := fun _ => Or.inl rfl

private theorem freshModInvZ_to_decStep {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root : BitVec 64} {eoR : LkHeapObj} (hR : H0 root = some eoR)
    (hlast : lkRcIsLastRef eoR.hdr.rc = true) (hinv : FreshModInvZ H0 S_prot root Hcur) :
    LkDecStep S_prot root H0 Hcur := by
  refine ⟨fun p o0 hpS h0 => ?_, fun p o0 o1 h0 h1 => ?_, fun p o0 h0 hnr => ?_,
    fun objA hA hgt => ?_, fun p o0 h0 hsk => ?_⟩
  · rcases hinv p with heq | ⟨_, _, ⟨hns, _⟩ | ⟨o0', o1, h0', h1, hp, ht, ho, hcs⟩⟩
    · exact ⟨o0, heq.trans h0, rfl, rfl, rfl, rfl⟩
    · exact absurd hpS hns
    · rw [h0] at h0'; cases h0'; exact ⟨o1, h1, hp, ht, ho, hcs⟩
  · rcases hinv p with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0', o1', h0', h1', hp, _⟩⟩
    · rw [heq, h0] at h1; cases h1; rfl
    · rw [hnone] at h1; cases h1
    · rw [h0] at h0'; cases h0'; rw [h1] at h1'; cases h1'; exact hp
  · rcases hinv p with heq | ⟨hr, _⟩
    · exact heq.trans h0
    · exact absurd hr hnr
  · rw [hR] at hA; cases hA
    rcases hgt with ⟨hlt, hub⟩ | hsk
    · unfold lkRcIsLastRef lkRcLastMt at hlast
      simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hm
      · rw [h1] at hlt; simp at hlt
      · rw [hm] at hub; simp at hub
    · rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
  · rcases hinv p with heq | ⟨_, hns, _⟩
    · exact heq.trans h0
    · exact absurd hsk (hns o0 h0)

private theorem freshModInvZ_erase {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} (hinv : FreshModInvZ H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hnp : ¬ S_prot p)
    (hns : ∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInvZ H0 S_prot root (Hcur.erase p) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right; exact ⟨hr, hns, Or.inl ⟨hnp, by simp [LkHeapMap.erase]⟩⟩
  · rw [show (Hcur.erase p) q = Hcur q by simp [LkHeapMap.erase, hqp]]; exact hinv q

private theorem freshModInvZ_freeze {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInvZ H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hp : Hcur p = some eo)
    (hns : ∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInvZ H0 S_prot root
      (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right
    rcases hinv q with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
    · rw [heq] at hp
      exact ⟨hr, hns, Or.inr ⟨eo, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, hp,
        by simp [LkHeapMap.insert], rfl, rfl, rfl, rfl⟩⟩
    · rw [hnone] at hp; cases hp
    · rw [h1] at hp; cases hp
      exact ⟨hr, hns, Or.inr ⟨o0, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, h0,
        by simp [LkHeapMap.insert], hpay, ht, ho, hcs⟩⟩
  · rw [show (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) q = Hcur q by
      simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem freshModInvZ_decShared {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInvZ H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hp : Hcur p = some eo) :
    FreshModInvZ H0 S_prot root (Hcur.decSharedAt p) := fun q => by
  by_cases hqp : q = p
  · subst hqp
    by_cases hsk : eo.hdr.rc = lkRcStuckSt
    · have hEq : (Hcur.decSharedAt q) q = Hcur q := by
        unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
      rw [hEq]; exact hinv q
    · right
      have hDec : (Hcur.decSharedAt q) q = some { eo with hdr := lkDecRc1 eo.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert]
      rcases hinv q with heq | ⟨_, hns, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
      · rw [heq] at hp
        exact ⟨hr, fun o0 h0 => by rw [hp] at h0; cases h0; exact hsk,
          Or.inr ⟨eo, _, hp, hDec, rfl, (lkDecRc1_fields_f eo.hdr).1,
            (lkDecRc1_fields_f eo.hdr).2.1, (lkDecRc1_fields_f eo.hdr).2.2⟩⟩
      · rw [hnone] at hp; cases hp
      · rw [h1] at hp; cases hp
        exact ⟨hr, hns, Or.inr ⟨o0, _, h0, hDec, hpay, (lkDecRc1_fields_f eo.hdr).1.trans ht,
          (lkDecRc1_fields_f eo.hdr).2.1.trans ho, (lkDecRc1_fields_f eo.hdr).2.2.trans hcs⟩⟩
  · rw [show (Hcur.decSharedAt p) q = Hcur q by
      unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem heapReach_step_ctor_child_z {H0 : LkHeapMap} {R : BitVec 64 → Prop}
    {p c : BitVec 64} {eo : LkHeapObj} {objs : List (BitVec 64)} {sc : List UInt8}
    (hwf0 : LkHeapWf H0) (hp : HeapReach H0 R p) (h0 : H0 p = some eo)
    (hpay : eo.pay = .ctor objs sc) (hoth : eo.hdr.other.toNat = objs.length)
    (hc : c ∈ objs) : HeapReach H0 R c := by
  have ⟨hp0, hpNs⟩ := hwf0 p eo h0
  exact TwoZoneReach.step hp (Or.inl ⟨eo.hdr.tag.toNat, objs, sc,
    ⟨hp0, hpNs, Or.inl ⟨eo, h0, rfl, hoth, hpay⟩⟩, hc⟩)

private theorem lkDecChild_of_some_z {Hcur Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
    {eo : LkHeapObj} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hns : ¬ (c = 0#64 ∨ isTaggedScalar c = true)) (hc : Hcur c = some eo)
    (hlast : lkRcIsLastRef eo.hdr.rc = true →
      P (Hcur.erase c) (Q ++ [c]) (Hq.insert c eo) ∧
      P (Hcur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) Q Hq)
    (hnl : lkRcIsLastRef eo.hdr.rc = false → P (Hcur.decSharedAt c) Q Hq) :
    LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P := by
  dsimp only [LkDecChildOomPost]
  rw [ite_eq_right hns]; simp only [LkPersistMap.empty]; rw [hc]; dsimp only
  by_cases hl : lkRcIsLastRef eo.hdr.rc = true
  · rw [ite_eq_left hl]; exact hlast hl
  · rw [ite_eq_right hl]; exact hnl (Bool.eq_false_iff.mpr hl)

private theorem lkDecChild_noop_stuck_z {H Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c : BitVec 64} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hStuck : LkAllStuck H)
    (hcurStuck : ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt → ∃ o', Hcur p = some o' ∧
      o'.hdr.rc = lkRcStuckSt)
    (hc : c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc) (hP : P Hcur Q Hq) :
    LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P := by
  dsimp only [LkDecChildOomPost]
  rcases hc with rfl | hsc | ⟨oc, hoc⟩
  · rw [ite_eq_left (Or.inl rfl)]; exact hP
  · rw [ite_eq_left (Or.inr hsc)]; exact hP
  · by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
    · rw [ite_eq_left hskip]; exact hP
    · rw [ite_eq_right hskip]; simp only [LkPersistMap.empty]
      obtain ⟨oc', hoc', hsk'⟩ := hcurStuck c oc hoc (hStuck c oc trivial hoc)
      rw [hoc']; dsimp only
      have hnl : lkRcIsLastRef oc'.hdr.rc = false := by rw [hsk']; decide
      rw [ite_eq_right (by rw [hnl]; decide)]
      have hEq : Hcur.decSharedAt c = Hcur := by
        funext q; unfold LkHeapMap.decSharedAt; rw [hoc']
        by_cases hqc : q = c
        · subst hqc; simp [LkHeapMap.insert, lkDecRc1_stuck_f oc'.hdr hsk', hoc']
        · simp [LkHeapMap.insert, hqc]
      rwa [hEq]

private theorem lkDecChildren_noop_stuck_z {H Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {cs : List (BitVec 64)} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hStuck : LkAllStuck H)
    (hcurStuck : ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt → ∃ o', Hcur p = some o' ∧
      o'.hdr.rc = lkRcStuckSt)
    (hcs : ∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc) (hP : P Hcur Q Hq) :
    LkDecChildrenOomPost LkPersistMap.empty Hcur Q Hq cs P := by
  induction cs with
  | nil => exact hP
  | cons c rest ih =>
    exact lkDecChild_noop_stuck_z hStuck hcurStuck (hcs c (by simp))
      (ih fun x hx => hcs x (List.mem_cons_of_mem _ hx))

private theorem fresh_not_in_reach_z {H H0 : LkHeapMap} {S R0 : BitVec 64 → Prop} {p : BitVec 64}
    (hwf0 : LkHeapWf H0) (hfpS : LiveFootprint H S) (hle : LkHeapLeOn S H H0)
    (hsub : ∀ q, R0 q → S q) (hfresh : H p = none) (h0 : ∃ eo, H0 p = some eo) :
    ¬ HeapReach H0 R0 p := by
  intro hr
  have hAllS : ∀ q, HeapReach H0 R0 q → S q := fun q hq => by
    induction hq with
    | root h => exact hsub _ h
    | step _ he ih =>
      rcases he with ⟨tag, objs, sc, hc0, hmem⟩ | ⟨elems, ha0, hmem⟩
      · rcases hc0 with ⟨hp0, hpns, ⟨o0, ho0, ht0, hoth0, hpay0⟩ | ⟨_, hp, _⟩⟩
        · rcases hfpS.2 _ ih with hzero | hsc | ⟨oH, hoH⟩
          · exact False.elim (hp0 hzero)
          · rw [hpns] at hsc; cases hsc
          · obtain ⟨o0', ho0', hpay', ht', hoth', _⟩ := hle _ oH ih hoH
            rw [ho0] at ho0'; cases ho0'
            exact hfpS.1 _ _ ih (Or.inl ⟨tag, objs, sc,
              ⟨hp0, hpns, Or.inl ⟨oH, hoH, (congrArg BitVec.toNat ht').symm.trans ht0,
                (congrArg BitVec.toNat hoth').symm.trans hoth0, hpay'.symm.trans hpay0⟩⟩,
              hmem⟩)
        · cases hp
      · rcases ha0 with ⟨hp0, hpns, ⟨o0, arrCap, ho0, ht0, hpay0⟩ | ⟨_, _, _, hp, _⟩⟩
        · rcases hfpS.2 _ ih with hzero | hsc | ⟨oH, hoH⟩
          · exact False.elim (hp0 hzero)
          · rw [hpns] at hsc; cases hsc
          · obtain ⟨o0', ho0', hpay', ht', _⟩ := hle _ oH ih hoH
            rw [ho0] at ho0'; cases ho0'
            exact hfpS.1 _ _ ih (Or.inr ⟨elems,
              ⟨hp0, hpns, Or.inl ⟨oH, arrCap, hoH, (congrArg BitVec.toNat ht').symm.trans ht0,
                hpay'.symm.trans hpay0⟩⟩, hmem⟩)
        · cases hp
  obtain ⟨eo, heo⟩ := h0
  rcases hfpS.2 p (hAllS p hr) with rfl | hsc | ⟨oH, hoH⟩
  · exact (hwf0 0#64 eo heo).1 rfl
  · rw [(hwf0 p eo heo).2] at hsc; cases hsc
  · rw [hfresh] at hoH; cases hoH

private theorem twoZoneEdge_children_z {H0 : LkHeapMap} {p q : BitVec 64} {o0 : LkHeapObj}
    (ho0 : H0 p = some o0) (he : TwoZoneEdge H0 LkPersistMap.empty p q) :
    q ∈ o0.pay.children := by
  rcases he with ⟨_, objs, _, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hpp, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨_, _, ⟨o1, _, ho1, _, hpay⟩ | ⟨_, _, _, hpp, _⟩⟩, hmem⟩
  · rw [ho0] at ho1; cases ho1; rw [hpay]; exact hmem
  · cases hpp
  · rw [ho0] at ho1; cases ho1; rw [hpay]; exact hmem
  · cases hpp

private theorem empty_erase_z (x : BitVec 64) (ox : LkHeapObj) :
    (LkHeapMap.empty.insert x ox).erase x = LkHeapMap.empty := by
  funext q; by_cases hqx : q = x <;> simp [LkHeapMap.erase, LkHeapMap.insert, hqx, LkHeapMap.empty]

private theorem lkRcNonZero_cases_z {rc : BitVec 32} (hgt0 : lkRcGt 0 rc) :
    lkRcIsLastRef rc = true ∨ lkRcGt 1 rc := by
  by_cases hl : lkRcIsLastRef rc = true
  · exact Or.inl hl
  · right
    rcases hgt0 with ⟨hlt, hub⟩ | hsk
    · have hne1 : rc ≠ 1#32 := fun h1 => hl (by simp [lkRcIsLastRef, h1])
      exact Or.inl ⟨by
        have : rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
    · exact Or.inr hsk

private theorem lkRcNotLast_of_gt1_z {rc : BitVec 32} (hgt1 : lkRcGt 1 rc) :
    lkRcIsLastRef rc = false := by
  rcases hgt1 with ⟨hlt, hub⟩ | hsk
  · unfold lkRcIsLastRef lkRcLastMt; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun h => by rw [h] at hlt; simp at hlt, fun h => by rw [h] at hub; simp at hub⟩
  · rw [hsk]; decide

private theorem lkRcNeStuck_of_last_z {rc : BitVec 32} (hl : lkRcIsLastRef rc = true) :
    rc ≠ lkRcStuckSt := fun hsk => by
  rw [hsk] at hl; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hl

public section

/-! ## 1. Critical Audit Fact 1: Positive `LkLctxScopeExtPosH H' S` & `0`-Hyp Obstruction -/

/-- **Positive Real-C0 Scope-Extension (`lkLctxPushGeom_to_scopeExtPosH_S`, Audit Fact 1!):**
On ANY `LkAllStuck H` heap with `LiveFootprint H S`, `S cur`, and real-C0 `LkLctxPushGeom H H'
cur cur' dp fv fidp ngPfx`:
- `BorrowStepH S H H'` holds,
- `LkLctxScopeExtH H' S cur cur'` holds,
- **`LkLctxScopeExtPosH H' S cur cur'` holds (arbitrary list position `hs1 ++ cur :: hs2`, scoped
  to pre-call `S`!)**,
- `FreshOwnedH H H' S fv` holds, AND
- `LctxPushOwnedC H H' S cur fv cur'` holds! -/
theorem lkLctxPushGeom_to_scopeExtPosH_S {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {cur cur' dp fv fidp ngPfx : BitVec 64}
    (hndH : LkHeapNoDanglingH H) (hwf' : LkHeapWf H') (hStuck : LkAllStuck H)
    (hfpS : LiveFootprint H S) (hScur : S cur)
    (hG : LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx)
    (hNgLive : LkLiveObjAtH H ngPfx) :
    BorrowStepH S H H' ∧
    LkLctxScopeExtH H' S cur cur' ∧
    LkLctxScopeExtPosH H' S cur cur' ∧
    FreshOwnedH H H' S fv ∧
    LctxPushOwnedC H H' S cur fv cur' := by
  obtain ⟨hBor, hSc, hFrFv, hPush⟩ :=
    lkLctxPushGeom_to_scopeExt_and_pushOwned hndH hwf' hStuck ⟨hfpS.2, hfpS.1⟩ hScur hG hNgLive
  have hPos : LkLctxScopeExtPosH H' S cur cur' := by
    intro S0 hs1 hs2 hS0 hhs _
    have hAllStuckH' : ∀ x, S x → x = 0#64 ∨ isTaggedScalar x = true ∨
        ∃ ox, H' x = some ox ∧ ox.hdr.rc = lkRcStuckSt := fun x hx => by
      rcases hfpS.2 x hx with rfl | hsc | ⟨ox, hox⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨ox, hG.oldStuck x ox hox (hStuck x ox trivial hox),
          hStuck x ox trivial hox⟩)
    have hStuckSafe : ∀ (l : List (BitVec 64)) (Hcur : LkHeapMap),
        LkHeapExt H' Hcur → (∀ x ∈ l, S x) → LkHandlesSafe Hcur S0 l := by
      intro l; induction l with
      | nil => intro _ _ _; trivial
      | cons a rest ih =>
        intro Hcur hextC hAll H0 hwf0 _ hext0
        have hextH0 := hextC.trans hext0
        have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
            ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
          rcases hAllStuckH' a (hAll a List.mem_cons_self) with rfl | hsc | ⟨oa, hoa, hsk⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
            have hsk0 : oa0.hdr.rc = lkRcStuckSt := by
              rcases hextH0.2 a oa oa0 (2 ^ 31) hoa hoa0 (Or.inr hsk) with ⟨hlt, hub⟩ | hsk'
              · omega
              · exact hsk'
            exact Or.inr (Or.inr ⟨oa0, hoa0, hsk0⟩)
        refine ⟨?_, fun H1 _ _ hst => ih H1 (hextH0.trans
            (lkDecStep_of_stuck_or_scalar_ext hwf0 ha0 hst))
            (fun x hx => hAll x (List.mem_cons_of_mem _ hx))⟩
        rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))
    have hCur'Safe : LkHandlesSafe H' S0 (cur' :: hs2) :=
      hSc.2 S0 hs2 hS0 (fun x hx => hhs x (List.mem_append_right _ hx))
        (hStuckSafe (cur :: hs2) H' (LkHeapExt.refl H') fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ hScur)
            (fun h => hhs x (List.mem_append_right _ h)))
    have hPrepend : ∀ (l1 : List (BitVec 64)) (Hcur : LkHeapMap),
        LkHeapExt H' Hcur → (∀ x ∈ l1, S x) →
        LkHandlesSafe Hcur S0 (l1 ++ cur' :: hs2) := by
      intro l1; induction l1 with
      | nil => intro Hcur hextC _; exact lkHandlesSafe_mono_ext hextC hCur'Safe
      | cons a rest ih =>
        intro Hcur hextC hAll H0 hwf0 _ hext0
        have hextH0 := hextC.trans hext0
        have ha0 : a = 0#64 ∨ isTaggedScalar a = true ∨
            ∃ oa, H0 a = some oa ∧ oa.hdr.rc = lkRcStuckSt := by
          rcases hAllStuckH' a (hAll a List.mem_cons_self) with rfl | hsc | ⟨oa, hoa, hsk⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
            have hsk0 : oa0.hdr.rc = lkRcStuckSt := by
              rcases hextH0.2 a oa oa0 (2 ^ 31) hoa hoa0 (Or.inr hsk) with ⟨hlt, hub⟩ | hsk'
              · omega
              · exact hsk'
            exact Or.inr (Or.inr ⟨oa0, hoa0, hsk0⟩)
        refine ⟨?_, fun H1 _ _ hst => ih H1 (hextH0.trans
            (lkDecStep_of_stuck_or_scalar_ext hwf0 ha0 hst))
            (fun x hx => hAll x (List.mem_cons_of_mem _ hx))⟩
        rcases ha0 with rfl | hsc | ⟨oa, hoa, hsk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr (Or.inl ⟨oa, hoa, Or.inr hsk⟩))
    exact hPrepend hs1 H' (LkHeapExt.refl H') (fun x hx => hhs x (List.mem_append_left _ hx))
  exact ⟨hBor, hSc, hPos, hFrFv, hPush⟩

/-- **Real-C0 Joint-Bag Scope-Extension (`lkLctxPushGeom_to_pushBagSafeH`, Wave-E4 Fix!):**
On ANY `LkAllStuck H` heap with `LiveFootprint H S`, `S cur`, and real-C0 `LkLctxPushGeom H H'
cur cur' dp fv fidp ngPfx`:
1. **`LkLctxPushBagSafeH H' S cur cur' fv`** holds (all three transitions: `LkLctxScopeExtPosH`,
   `fv`-before-`cur'`, AND `cur'`-before-`fv`, where dropping `cur'` first decrements shared
   `fidp` from `rc ≥ 2` to `rc ≥ 1` while keeping `fv` alive, and then dropping `fv` frees
   `fv → fidp → ngPfx'` outside `S`!),
2. `HeapReach H' (fun p => p = cur') cur` holds, AND
3. `¬ HeapReach H' (fun p => S p ∨ p = fv) cur'` holds! -/
theorem lkLctxPushGeom_to_pushBagSafeH {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {cur cur' dp fv fidp ngPfx : BitVec 64}
    (hndH : LkHeapNoDanglingH H) (hwf' : LkHeapWf H') (hStuck : LkAllStuck H)
    (hfpS : LiveFootprint H S) (hScur : S cur)
    (hG : LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx)
    (hNgLive : LkLiveObjAtH H ngPfx) :
    LkLctxPushBagSafeH H' S cur cur' fv ∧
    HeapReach H' (fun p => p = cur') cur ∧
    ¬ HeapReach H' (fun p => S p ∨ p = fv) cur' := by
  obtain ⟨_, _, hPos, _, hPush⟩ :=
    lkLctxPushGeom_to_scopeExtPosH_S hndH hwf' hStuck hfpS hScur hG hNgLive
  obtain ⟨eoHead, scH, hH'head, hHeadRc1, hHeadOth, hHeadPay⟩ := hG.headObj
  obtain ⟨eoDp, idxp, dpRest, scD, hH'dp, _, hDpOth, hDpPay, hIdxSc, hDpRest⟩ := hG.dpObj
  obtain ⟨eoFv, scFv, hH'fv, hFvRc1, hFvOth, hFvPay⟩ := hG.fvObj
  obtain ⟨eoFid, ngPfx', boxK, scF, hH'fid, hFidRc2, hFidOth, hFidPay, hBoxK, hNgRel⟩ := hG.fidObj
  -- Shared closure invariant excluding `cur'` and `dp` (valid in any `H0` extending `H'`)!
  let ClosedNoHeadDp : BitVec 64 → Prop := fun p =>
    LkLiveObjAtH H p ∨ p = fv ∨ p = fidp ∨ (H ngPfx' = none ∧ p = ngPfx')
  have hClosedNoHeadDp : ∀ (H0 : LkHeapMap), LkHeapExt H' H0 →
      ∀ p q, ClosedNoHeadDp p → TwoZoneEdge H0 LkPersistMap.empty p q → ClosedNoHeadDp q := by
    intro H0 hext'0 p q hp he
    have hextH0 := hG.ext.trans hext'0
    obtain ⟨eoFv0, hH0fv, hpayFv0, _⟩ := hext'0.1 fv eoFv trivial hH'fv
    obtain ⟨eoF0, hH0fid, hpayF0, _⟩ := hext'0.1 fidp eoFid trivial hH'fid
    rcases hp with (h0 | hsc | ⟨oH, hoH⟩) | rfl | rfl | ⟨hnpFr, rfl⟩
    · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;> exact False.elim (hp0 h0)
    · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
        (rw [hpns] at hsc; cases hsc)
    · obtain ⟨o0, ho0, hpay0, _⟩ := hextH0.1 p oH trivial hoH
      exact Or.inl (hndH p oH hoH q (hpay0 ▸ twoZoneEdge_children_z ho0 he))
    · have hm := twoZoneEdge_children_z hH0fv he; rw [hpayFv0, hFvPay] at hm
      simp only [LkObjPayload.children, List.mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inl hm))
    · have hm := twoZoneEdge_children_z hH0fid he; rw [hpayF0, hFidPay] at hm
      simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rcases hNgRel with hEq | ⟨hnpFr0, _⟩
        · rw [hEq]; exact Or.inl hNgLive
        · exact Or.inr (Or.inr (Or.inr ⟨hnpFr0, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl hBoxK))
    · rcases hNgRel with hEq | ⟨_, _, _, _, _, onp, boxM, scM, hH'np, _, hnpPay, hBM⟩
      · rw [hEq] at hnpFr; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
        · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;>
            exact False.elim (hp0 (hEq.trans h0))
        · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
            (rw [hEq] at hpns; rw [hpns] at hsc; cases hsc)
        · rw [hnpFr] at hoH; cases hoH
      · obtain ⟨onp0, hH0np, hpayNp0, _⟩ := hext'0.1 _ onp trivial hH'np
        have hm := twoZoneEdge_children_z hH0np he; rw [hpayNp0, hnpPay] at hm
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inl hNgLive
        · exact Or.inl (Or.inr (Or.inl hBM))
  have hNotClosedCur' : ∀ (H0 : LkHeapMap), LkHeapWf H0 → (∃ o, H0 cur' = some o) →
      ¬ ClosedNoHeadDp cur' := fun H0 hwf0 ⟨o, ho⟩ hc => by
    rcases hc with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | ⟨hnpFr, h3⟩
    · exact (hwf0 cur' o ho).1 h0
    · rw [(hwf0 cur' o ho).2] at hsc; cases hsc
    · rw [hG.headFresh] at hoH; cases hoH
    · exact hG.headNeFv h1
    · exact hG.headNeFid h2
    · rcases hNgRel with hEq | ⟨_, hne, _⟩
      · rw [hEq] at hnpFr h3; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
        · exact (hwf0 cur' o ho).1 (h3.trans h0)
        · have hns := (hwf0 cur' o ho).2; rw [h3] at hns; rw [hns] at hsc; cases hsc
        · rw [hnpFr] at hoH; cases hoH
      · exact hne h3.symm
  have hNotClosedDp : ∀ (H0 : LkHeapMap), LkHeapWf H0 → (∃ o, H0 dp = some o) →
      ¬ ClosedNoHeadDp dp := fun H0 hwf0 ⟨o, ho⟩ hc => by
    rcases hc with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | ⟨hnpFr, h3⟩
    · exact (hwf0 dp o ho).1 h0
    · rw [(hwf0 dp o ho).2] at hsc; cases hsc
    · rw [hG.dpFresh] at hoH; cases hoH
    · exact hG.dpNeFv h1
    · exact hG.dpNeFid h2
    · rcases hNgRel with hEq | ⟨_, _, hne, _⟩
      · rw [hEq] at hnpFr h3; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
        · exact (hwf0 dp o ho).1 (h3.trans h0)
        · have hns := (hwf0 dp o ho).2; rw [h3] at hns; rw [hns] at hsc; cases hsc
        · rw [hnpFr] at hoH; cases hoH
      · exact hne h3.symm
  -- 1. `HeapReach H' (fun p => p = cur') cur`
  have hReachCur : HeapReach H' (fun p => p = cur') cur :=
    heapReach_step_ctor_child_z hwf' (TwoZoneReach.root rfl) hH'head hHeadPay hHeadOth (by simp)
  -- 2. `¬ HeapReach H' (fun p => S p ∨ p = fv) cur'`
  have hNotReachCur' : ¬ HeapReach H' (fun p => S p ∨ p = fv) cur' := fun hr => by
    have hAll : ∀ p, HeapReach H' (fun q => S q ∨ q = fv) p → ClosedNoHeadDp p := fun p hp => by
      induction hp with
      | root h =>
        rcases h with hSp | rfl
        · exact Or.inl (hfpS.2 _ hSp)
        · exact Or.inr (Or.inl rfl)
      | step _ he ih => exact hClosedNoHeadDp H' (LkHeapExt.refl H') _ _ ih he
    exact hNotClosedCur' H' hwf' ⟨eoHead, hH'head⟩ (hAll cur' hr)
  -- 3. `fv`-before-`cur'` from `LctxPushOwnedC` (`hPush`) via `lkHandlesSafe_of_reach_S0_z`
  have hFvBeforeCur' : ∀ (S0 : BitVec 64 → Prop) (l1 l2 l3 : List (BitVec 64)),
      (∀ p, S0 p → S p) → (∀ x ∈ l1 ++ l2 ++ l3, S x) →
      LkHandlesSafe H' S0 (l1 ++ l2 ++ cur :: l3) →
      LkHandlesSafe H' S0 (l1 ++ fv :: l2 ++ cur' :: l3) := by
    intro S0 l1 l2 l3 hS0 hl _
    let S0r := HeapReach H S0
    have hfp0r : LiveFootprint H S0r := liveFootprint_reach hndH fun p hp => hfpS.2 p (hS0 p hp)
    have hS0rSub : ∀ p, S0r p → S p := fun p hp => by
      induction hp with
      | root hr => exact hS0 _ hr
      | step _ he ih => exact hfpS.1 _ _ ih he
    have hSafe0 : LkHandlesSafe H S0r (l1 ++ l2 ++ cur :: l3) :=
      lkHandlesSafe_of_allStuck_z hStuck (LkHeapExt.refl H) fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with (h1 | h2) | rfl | h3
        · exact hfpS.2 x (hl x (List.mem_append_left _ (List.mem_append_left _ h1)))
        · exact hfpS.2 x (hl x (List.mem_append_left _ (List.mem_append_right _ h2)))
        · exact hfpS.2 _ hScur
        · exact hfpS.2 x (hl x (List.mem_append_right _ h3))
    exact lkHandlesSafe_of_reach_S0_z hStuck hG.ext
      (hPush.2.1 S0r l1 l2 l3 hfp0r hS0rSub hl hSafe0)
  -- 4. `cur'`-before-`fv`: drop `cur'` (leaving `fidp` live with `rc ≥ 1` & `fv` untouched),
  --    then drop `fv` (freeing `fv → fidp → ngPfx'` outside `S`)!
  have hCur'BeforeFv : ∀ (S0 : BitVec 64 → Prop) (l1 l2 l3 : List (BitVec 64)),
      (∀ p, S0 p → S p) → (∀ x ∈ l1 ++ l2 ++ l3, S x) →
      LkHandlesSafe H' S0 (l1 ++ cur :: l2 ++ l3) →
      LkHandlesSafe H' S0 (l1 ++ cur' :: l2 ++ fv :: l3) := by
    intro S0 l1 l2 l3 hS0 hl _
    have hl1 : ∀ x ∈ l1, S x := fun x hx =>
      hl x (List.mem_append_left _ (List.mem_append_left _ hx))
    have hl2 : ∀ x ∈ l2, S x := fun x hx =>
      hl x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hl3 : ∀ x ∈ l3, S x := fun x hx => hl x (List.mem_append_right _ hx)
    have hSplit : l1 ++ cur' :: l2 ++ fv :: l3 = l1 ++ (cur' :: (l2 ++ fv :: l3)) := by
      simp [List.append_assoc]
    rw [hSplit]
    refine lkHandlesSafe_prepend_stuck_z hStuck hG.ext (fun x hx => hfpS.2 x (hl1 x hx))
      fun H1 hext1 => ?_
    intro H0 hwf0 _ hext0
    have hext'0 := hext1.trans hext0
    have hextH0 := hG.ext.trans hext'0
    obtain ⟨eoH0, hH0head, hpayH0, _, hothH0, _⟩ := hext'0.1 cur' eoHead trivial hH'head
    obtain ⟨eoD0, hH0dp, hpayD0, _, hothD0, _⟩ := hext'0.1 dp eoDp trivial hH'dp
    obtain ⟨eoF0, hH0fid, hpayF0, _, hothF0, _⟩ := hext'0.1 fidp eoFid trivial hH'fid
    obtain ⟨eoFv0, hH0fv, hpayFv0, _, hothFv0, _⟩ := hext'0.1 fv eoFv trivial hH'fv
    have hHeadPay0 : eoH0.pay = .ctor [dp, cur] scH := hpayH0.trans hHeadPay
    have hHeadOth0 : eoH0.hdr.other.toNat = 2 := by rw [hothH0]; exact hHeadOth
    have hDpPay0 : eoD0.pay = .ctor (idxp :: fidp :: dpRest) scD := hpayD0.trans hDpPay
    have hDpOth0 : eoD0.hdr.other.toNat = (idxp :: fidp :: dpRest).length := by
      rw [hothD0]; exact hDpOth
    have hFidPay0 : eoF0.pay = .ctor [ngPfx', boxK] scF := hpayF0.trans hFidPay
    have hFidOth0 : eoF0.hdr.other.toNat = 2 := by rw [hothF0]; exact hFidOth
    have hFvPay0 : eoFv0.pay = .ctor [fidp] scFv := hpayFv0.trans hFvPay
    have hFvOth0 : eoFv0.hdr.other.toNat = 1 := by rw [hothFv0]; exact hFvOth
    let S_prot1 := HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ l2 ++ fv :: l3, p = x)
    have hSprot1Cl : ∀ p, S_prot1 p → ClosedNoHeadDp p := fun p hp => by
      induction hp with
      | root hr =>
        rcases hr with hS0p | ⟨x, hx, rfl⟩
        · exact Or.inl (hfpS.2 _ (hS0 _ hS0p))
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h2 | rfl | h3
          · exact Or.inl (hfpS.2 _ (hl2 _ h2))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (hfpS.2 _ (hl3 _ h3))
      | step _ he ih => exact hClosedNoHeadDp H0 hext'0 _ _ ih he
    have hHeadNotP1 : ¬ S_prot1 cur' := fun hr =>
      hNotClosedCur' H0 hwf0 ⟨eoH0, hH0head⟩ (hSprot1Cl cur' hr)
    have hDpNotP1 : ¬ S_prot1 dp := fun hr =>
      hNotClosedDp H0 hwf0 ⟨eoD0, hH0dp⟩ (hSprot1Cl dp hr)
    have hFidNotLast0 : lkRcIsLastRef eoF0.hdr.rc = false :=
      lkRcNotLast_of_gt1_z (hext'0.2 fidp eoFid eoF0 1 hH'fid hH0fid
        (Or.inl (by rw [hFidRc2]; decide)))
    -- Drop `cur'` in `steps = 1`: `fidp` has `rc ≥ 2` so it is ONLY decSharedAt (never freed)!
    have hDropCur' : LkDecDropSafe H0 S_prot1 cur' := by
      rcases lkRcNonZero_cases_z (hext'0.2 cur' eoHead eoH0 0 hH'head hH0head
          (Or.inl (by rw [hHeadRc1]; decide))) with hlastH | hgtH
      · refine Or.inr (Or.inr (Or.inr ⟨eoH0, 1, hH0head, hlastH, ?_⟩))
        have hReachH : HeapReach H0 (fun q => q = cur') cur' := TwoZoneReach.root rfl
        have hReachD : HeapReach H0 (fun q => q = cur') dp :=
          heapReach_step_ctor_child_z hwf0 hReachH hH0head hHeadPay0 hHeadOth0 (by simp)
        have hReachF : HeapReach H0 (fun q => q = cur') fidp :=
          heapReach_step_ctor_child_z hwf0 hReachD hH0dp hDpPay0 hDpOth0 (by simp)
        have hInv1 := freshModInvZ_erase (freshModInvZ_refl H0 S_prot1 cur') hReachH hHeadNotP1
          (fun o0 h0 => by rw [hH0head] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastH)
        have hCurStuck : ∀ Hcur, FreshModInvZ H0 S_prot1 cur' Hcur →
            ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt →
              ∃ o', Hcur p = some o' ∧ o'.hdr.rc = lkRcStuckSt := fun Hcur hI p o hp hsk => by
          obtain ⟨o0, h0, _⟩ := hextH0.1 p o trivial hp
          have hsk0 := lkRcStuck_of_ext_z hextH0 hp h0 hsk
          rcases hI p with heq | ⟨_, hns, _⟩
          · exact ⟨o0, heq.trans h0, hsk0⟩
          · exact absurd hsk0 (hns o0 h0)
        dsimp only [LkWorklistDropOomSafe]; rw [hHeadPay0]
        dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
        have hdpNotSkip : ¬ (dp = 0#64 ∨ isTaggedScalar dp = true) := fun h =>
          h.elim (hwf0 dp eoD0 hH0dp).1 fun hs => by rw [(hwf0 dp eoD0 hH0dp).2] at hs; cases hs
        have hH1dp : (H0.erase cur') dp = some eoD0 := by
          simp [LkHeapMap.erase, Ne.symm hG.headNeDp, hH0dp]
        refine lkDecChild_of_some_z hdpNotSkip hH1dp (fun hlastD => ⟨?_, ?_⟩) (fun _ =>
          let hInv1d := freshModInvZ_decShared hInv1 hReachD hH1dp
          lkDecChild_noop_stuck_z hStuck (hCurStuck _ hInv1d) (hfpS.2 cur hScur)
            (Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH0head hlastH hInv1d⟩))
        · have hInv2 := freshModInvZ_erase hInv1 hReachD hDpNotP1
            (fun o0 h0 => by rw [hH0dp] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastD)
          refine lkDecChild_noop_stuck_z hStuck (hCurStuck _ hInv2) (hfpS.2 cur hScur) ?_
          refine Or.inr ⟨[], dp, eoD0, rfl, by simp [LkHeapMap.insert], ?_⟩
          rw [empty_erase_z, hDpPay0]
          dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
          refine lkDecChild_noop_stuck_z hStuck (hCurStuck _ hInv2) (Or.inr (Or.inl hIdxSc)) ?_
          have hfidNotSkip : ¬ (fidp = 0#64 ∨ isTaggedScalar fidp = true) := fun h =>
            h.elim (hwf0 fidp eoF0 hH0fid).1 fun hs => by
              rw [(hwf0 fidp eoF0 hH0fid).2] at hs; cases hs
          have hH2fid : ((H0.erase cur').erase dp) fidp = some eoF0 := by
            simp [LkHeapMap.erase, Ne.symm hG.dpNeFid, Ne.symm hG.headNeFid, hH0fid]
          refine lkDecChild_of_some_z hfidNotSkip hH2fid
            (fun hlastF => by rw [hFidNotLast0] at hlastF; cases hlastF)
            (fun _ =>
              let hInv3 := freshModInvZ_decShared hInv2 hReachF hH2fid
              lkDecChildren_noop_stuck_z hStuck (hCurStuck _ hInv3)
                (fun c hc => (hDpRest c hc).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
                ⟨rfl, rfl, freshModInvZ_to_decStep hH0head hlastH hInv3⟩)
        · have hInv1f := freshModInvZ_freeze hInv1 hReachD hH1dp
            (fun o0 h0 => by rw [hH0dp] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastD)
          exact lkDecChild_noop_stuck_z hStuck (hCurStuck _ hInv1f) (hfpS.2 cur hScur)
            (Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH0head hlastH hInv1f⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨eoH0, hH0head, hgtH⟩))
    -- Crucial: `fv` is NOT reachable from `cur'` in `H0`, so `hst2` keeps `H2 fv = some eoFv0`!
    let ClosedNoFv : BitVec 64 → Prop := fun p =>
      LkLiveObjAtH H p ∨ p = cur' ∨ p = dp ∨ p = fidp ∨ (H ngPfx' = none ∧ p = ngPfx')
    have hfvNotFromCur' : ¬ HeapReach H0 (fun q => q = cur') fv := fun hr => by
      have hAllF : ∀ p, HeapReach H0 (fun q => q = cur') p → ClosedNoFv p := fun p hp => by
        induction hp with
        | root h => subst h; exact Or.inr (Or.inl rfl)
        | step _ he ih =>
          rcases ih with (h0 | hsc | ⟨oH, hoH⟩) | rfl | rfl | rfl | ⟨hnpFr, rfl⟩
          · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;> exact False.elim (hp0 h0)
          · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
              (rw [hpns] at hsc; cases hsc)
          · obtain ⟨o0, ho0, hpay0, _⟩ := hextH0.1 _ oH trivial hoH
            exact Or.inl (hndH _ oH hoH _ (hpay0 ▸ twoZoneEdge_children_z ho0 he))
          · have hm := twoZoneEdge_children_z hH0head he; rw [hHeadPay0] at hm
            simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl (hfpS.2 _ hScur)
          · have hm := twoZoneEdge_children_z hH0dp he; rw [hDpPay0] at hm
            simp only [LkObjPayload.children, List.mem_cons] at hm
            rcases hm with rfl | rfl | hrest
            · exact Or.inl (Or.inr (Or.inl hIdxSc))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl ((hDpRest _ hrest).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
          · have hm := twoZoneEdge_children_z hH0fid he; rw [hFidPay0] at hm
            simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · rcases hNgRel with hEq | ⟨hnpFr0, _⟩
              · rw [hEq]; exact Or.inl hNgLive
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnpFr0, rfl⟩)))
            · exact Or.inl (Or.inr (Or.inl hBoxK))
          · rcases hNgRel with hEq | ⟨_, _, _, _, _, onp, boxM, scM, hH'np, _, hnpPay, hBM⟩
            · rw [hEq] at hnpFr; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
              · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;>
                  exact False.elim (hp0 (hEq.trans h0))
              · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
                  (rw [hEq] at hpns; rw [hpns] at hsc; cases hsc)
              · rw [hnpFr] at hoH; cases hoH
            · obtain ⟨onp0, hH0np, hpayNp0, _⟩ := hext'0.1 _ onp trivial hH'np
              have hm := twoZoneEdge_children_z hH0np he; rw [hpayNp0, hnpPay] at hm
              simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact Or.inl hNgLive
              · exact Or.inl (Or.inr (Or.inl hBM))
      rcases hAllF fv hr with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | h3 | ⟨hnpFr, h4⟩
      · exact (hwf0 fv eoFv0 hH0fv).1 h0
      · rw [(hwf0 fv eoFv0 hH0fv).2] at hsc; cases hsc
      · rw [hG.fvFresh] at hoH; cases hoH
      · exact hG.headNeFv h1.symm
      · exact hG.dpNeFv h2.symm
      · exact hG.fvNeFid h3
      · rcases hNgRel with hEq | ⟨_, _, _, hne, _⟩
        · rw [hEq] at hnpFr h4; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
          · exact (hwf0 fv eoFv0 hH0fv).1 (h4.trans h0)
          · have hns := (hwf0 fv eoFv0 hH0fv).2; rw [h4] at hns; rw [hns] at hsc; cases hsc
          · rw [hnpFr] at hoH; cases hoH
        · exact hne h4.symm
    refine ⟨hDropCur', fun H2 _ _ hst2 => ?_⟩
    have hextH2 := lkDecStep_pres_allStuck_z hStuck hextH0 hst2
    have hH2fv : H2 fv = some eoFv0 := hst2.2.2.1 fv eoFv0 hH0fv hfvNotFromCur'
    have hProtFv : S_prot1 fv := TwoZoneReach.root (Or.inr ⟨fv, by simp, rfl⟩)
    have hProtFid : S_prot1 fidp :=
      heapReach_step_ctor_child_z hwf0 hProtFv hH0fv hFvPay0 hFvOth0 (by simp)
    obtain ⟨eoF2, hH2fid, hpayF2, _, hothF2, _⟩ := hst2.1 fidp eoF0 hProtFid hH0fid
    refine lkHandlesSafe_prepend_stuck_z hStuck hextH2 (fun x hx => hfpS.2 x (hl2 x hx))
      fun H3 hext23 => ?_
    intro H4 hwf4 _ hext34
    have hext24 := hext23.trans hext34
    have hextH4 := hextH2.trans hext24
    obtain ⟨eoFv4, hH4fv, hpayFv4, _, hothFv4, _⟩ := hext24.1 fv eoFv0 trivial hH2fv
    obtain ⟨eoF4, hH4fid, hpayF4, _, hothF4, _⟩ := hext24.1 fidp eoF2 trivial hH2fid
    have hFvPay4 : eoFv4.pay = .ctor [fidp] scFv := hpayFv4.trans hFvPay0
    have hFvOth4 : eoFv4.hdr.other.toNat = 1 := by rw [hothFv4]; exact hFvOth0
    have hFidPay4 : eoF4.pay = .ctor [ngPfx', boxK] scF := hpayF4.trans (hpayF2.trans hFidPay0)
    have hFidOth4 : eoF4.hdr.other.toNat = 2 := by rw [hothF4, hothF2]; exact hFidOth0
    let S_prot2 := HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ l3, p = x)
    have hFreshNotP2 : ∀ q, H q = none → (∃ eo, H4 q = some eo) → ¬ S_prot2 q := fun q hfr h0 =>
      fresh_not_in_reach_z hwf4 hfpS hextH4.1.to_on
        (fun p hp => hp.elim (hS0 p) fun ⟨x, hx, heq⟩ => heq ▸ hl3 x hx) hfr h0
    have hFvRc4 : lkRcIsLastRef eoFv4.hdr.rc = true ∨ lkRcGt 1 eoFv4.hdr.rc :=
      lkRcNonZero_cases_z (hext24.2 fv eoFv0 eoFv4 0 hH2fv hH4fv
        (hext'0.2 fv eoFv eoFv0 0 hH'fv hH0fv (Or.inl (by rw [hFvRc1]; decide))))
    have hDropFv4 : LkDecDropSafe H4 S_prot2 fv := by
      rcases hFvRc4 with hlastFv | hgtFv
      · refine Or.inr (Or.inr (Or.inr ⟨eoFv4, 2, hH4fv, hlastFv, ?_⟩))
        have hReachFv : HeapReach H4 (fun q => q = fv) fv := TwoZoneReach.root rfl
        have hReachFid : HeapReach H4 (fun q => q = fv) fidp :=
          heapReach_step_ctor_child_z hwf4 hReachFv hH4fv hFvPay4 hFvOth4 (by simp)
        have hInv1 := freshModInvZ_erase (freshModInvZ_refl H4 S_prot2 fv) hReachFv
          (hFreshNotP2 fv hG.fvFresh ⟨eoFv4, hH4fv⟩)
          (fun o0 h0 => by rw [hH4fv] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastFv)
        have hCurStuck4 : ∀ Hcur, FreshModInvZ H4 S_prot2 fv Hcur →
            ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt →
              ∃ o', Hcur p = some o' ∧ o'.hdr.rc = lkRcStuckSt := fun Hcur hI p o hp hsk => by
          obtain ⟨o0, h0, _⟩ := hextH4.1 p o trivial hp
          have hsk0 := lkRcStuck_of_ext_z hextH4 hp h0 hsk
          rcases hI p with heq | ⟨_, hns, _⟩
          · exact ⟨o0, heq.trans h0, hsk0⟩
          · exact absurd hsk0 (hns o0 h0)
        dsimp only [LkWorklistDropOomSafe]; rw [hFvPay4]
        dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
        have hfidNotSkip : ¬ (fidp = 0#64 ∨ isTaggedScalar fidp = true) := fun h =>
          h.elim (hwf4 fidp eoF4 hH4fid).1 fun hs => by
            rw [(hwf4 fidp eoF4 hH4fid).2] at hs; cases hs
        have hH1fid : (H4.erase fv) fidp = some eoF4 := by
          simp [LkHeapMap.erase, Ne.symm hG.fvNeFid, hH4fid]
        refine lkDecChild_of_some_z hfidNotSkip hH1fid (fun hlastF => ⟨?_, ?_⟩) (fun _ =>
          let hInv1d := freshModInvZ_decShared hInv1 hReachFid hH1fid
          Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv1d⟩)
        · have hInv2 := freshModInvZ_erase hInv1 hReachFid
            (hFreshNotP2 fidp hG.fidFresh ⟨eoF4, hH4fid⟩)
            (fun o0 h0 => by rw [hH4fid] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastF)
          refine Or.inr ⟨[], fidp, eoF4, rfl, by simp [LkHeapMap.insert], ?_⟩
          rw [empty_erase_z, hFidPay4]
          dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
          rcases hNgRel with rfl | ⟨hnpFr0, _, _, hnpNeFv, hnpNeFid, onp, boxM, scM, hH'np,
              hnpOth, hnpPay, hBM⟩
          · exact lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv2) hNgLive
              (lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv2) (Or.inr (Or.inl hBoxK))
                (Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv2⟩))
          · obtain ⟨onp0, hH0np, hpayNp0, _, hothNp0, _⟩ := hext'0.1 ngPfx' onp trivial hH'np
            have hProtNp : S_prot1 ngPfx' :=
              heapReach_step_ctor_child_z hwf0 hProtFid hH0fid hFidPay0 hFidOth0 (by simp)
            obtain ⟨onp2, hH2np, hpayNp2, _, hothNp2, _⟩ := hst2.1 ngPfx' onp0 hProtNp hH0np
            obtain ⟨onp4, hH4np, hpayNp4, _, hothNp4, _⟩ := hext24.1 ngPfx' onp2 trivial hH2np
            have hNpPay4 : onp4.pay = .ctor [ngPfx, boxM] scM :=
              hpayNp4.trans (hpayNp2.trans (hpayNp0.trans hnpPay))
            have hReachNp : HeapReach H4 (fun q => q = fv) ngPfx' :=
              heapReach_step_ctor_child_z hwf4 hReachFid hH4fid hFidPay4 hFidOth4 (by simp)
            have hnpNotSkip : ¬ (ngPfx' = 0#64 ∨ isTaggedScalar ngPfx' = true) := fun h =>
              h.elim (hwf4 ngPfx' onp4 hH4np).1 fun hs => by
                rw [(hwf4 ngPfx' onp4 hH4np).2] at hs; cases hs
            have hH2np' : ((H4.erase fv).erase fidp) ngPfx' = some onp4 := by
              simp [LkHeapMap.erase, hnpNeFid, hnpNeFv, hH4np]
            refine lkDecChild_of_some_z hnpNotSkip hH2np' (fun hlastNp => ⟨?_, ?_⟩) (fun _ =>
              let hInv3d := freshModInvZ_decShared hInv2 hReachNp hH2np'
              lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv3d) (Or.inr (Or.inl hBoxK))
                (Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv3d⟩))
            · have hInv3 := freshModInvZ_erase hInv2 hReachNp
                (hFreshNotP2 ngPfx' hnpFr0 ⟨onp4, hH4np⟩)
                (fun o0 h0 => by rw [hH4np] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastNp)
              refine lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv3) (Or.inr (Or.inl hBoxK)) ?_
              refine Or.inr ⟨[], ngPfx', onp4, rfl, by simp [LkHeapMap.insert], ?_⟩
              rw [empty_erase_z, hNpPay4]
              dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
              exact lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv3) hNgLive
                (lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv3) (Or.inr (Or.inl hBM))
                  ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv3⟩)
            · have hInv3f := freshModInvZ_freeze hInv2 hReachNp hH2np'
                (fun o0 h0 => by rw [hH4np] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastNp)
              exact lkDecChild_noop_stuck_z hStuck (hCurStuck4 _ hInv3f) (Or.inr (Or.inl hBoxK))
                (Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv3f⟩)
        · have hInv1f := freshModInvZ_freeze hInv1 hReachFid hH1fid
            (fun o0 h0 => by rw [hH4fid] at h0; cases h0; exact lkRcNeStuck_of_last_z hlastF)
          exact Or.inl ⟨rfl, rfl, freshModInvZ_to_decStep hH4fv hlastFv hInv1f⟩
      · exact Or.inr (Or.inr (Or.inl ⟨eoFv4, hH4fv, hgtFv⟩))
    exact ⟨hDropFv4, fun H5 _ _ hst5 =>
      lkHandlesSafe_of_allStuck_z hStuck (lkDecStep_pres_allStuck_z hStuck hextH4 hst5)
        fun x hx => hfpS.2 x (hl3 x hx)⟩
  exact ⟨⟨hPos, hFvBeforeCur', hCur'BeforeFv⟩, hReachCur, hNotReachCur'⟩

/-- **Candid `0`-Hypothesis Obstruction (`obstruct_lctxScopeExtPosH_fv_union`, Audit Fact 1!):**
`SF-E1`'s `SfAssemblyStructAlgExt.mkCdeclFresh_ok` asked for
`LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur'`, which is **PROVABLY FALSE**
on real C0 `LkLctxPushGeom` even when `H = empty` (`LkAllStuck H`!) and `cur = 1#64`!

Reason: `fv` (`rc = 1#32`) and `dp` (`rc = 1#32`, inside `cur'`) SHARE `fidp` (`rc = 2#32`), and
`fidp ∈ HeapReach H' (S ∪ {fv})`. Taking `S0 := {1#64, fidp}` and `hs1 := [fv], hs2 := []`:
- `LkHandlesSafe H' S0 [fv, cur]` holds (dropping `fv` lowers `fidp.rc` from `2` to `1`, leaving
  `fidp` live and `cur = 1#64` scalar),
- YET `LkHandlesSafe H' S0 [fv, cur']` is **FALSE**: the real C0 `lk_dec(rt, fv)` step lowers
  `fidp.rc` to `1#32`, after which dropping `cur'` frees `cur' → dp → fidp`, erasing `fidp ∈ S0`! -/
private theorem obstruct_lctxScopeExtPosH_fv_union_core :
    ∃ (H H' : LkHeapMap) (S : BitVec 64 → Prop) (cur cur' dp fv fidp ngPfx : BitVec 64),
      LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkAllStuck H ∧ LiveFootprint H S ∧ S cur ∧
      LkLiveObjAtH H ngPfx ∧ LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧
      LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx ∧
      LkLctxScopeExtPosH H' S cur cur' ∧
      ¬ LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur' := by
  let cur : BitVec 64 := 1#64
  let ngPfx : BitVec 64 := 1#64
  let cur' : BitVec 64 := 0x2000#64
  let dp : BitVec 64 := 0x2040#64
  let fv : BitVec 64 := 0x2080#64
  let fidp : BitVec 64 := 0x20c0#64
  let oFid : LkHeapObj :=
    { hdr := { rc := 2#32, csSz := 32#16, other := 2#8, tag := 2#8 }
      cap := 32, pay := .ctor [1#64, 1#64] [] }
  let oFv : LkHeapObj :=
    { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 1#8 }
      cap := 32, pay := .ctor [fidp] [] }
  let oDp : LkHeapObj :=
    { hdr := { rc := 1#32, csSz := 41#16, other := 4#8, tag := 0#8 }
      cap := 48, pay := .ctor [1#64, fidp, 1#64, 1#64] [0] }
  let oHead : LkHeapObj :=
    { hdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 0#8 }
      cap := 32, pay := .ctor [dp, 1#64] [] }
  let H : LkHeapMap := LkHeapMap.empty
  let H' : LkHeapMap := (((H.insert fidp oFid).insert fv oFv).insert dp oDp).insert cur' oHead
  let S : BitVec 64 → Prop := fun p => p = 1#64
  have hHfid : H' fidp = some oFid := by
    simp [H', H, LkHeapMap.insert, cur', dp, fv, fidp]
  have hHfv : H' fv = some oFv := by
    simp [H', H, LkHeapMap.insert, cur', dp, fv, fidp]
  have hHdp : H' dp = some oDp := by
    simp [H', H, LkHeapMap.insert, cur', dp, fv, fidp]
  have hHcur' : H' cur' = some oHead := by
    simp [H', H, LkHeapMap.insert, cur', dp, fv, fidp]
  have hwfH : LkHeapWf H := fun _ _ h => by cases h
  have hndH : LkHeapNoDanglingH H := fun _ _ h => by cases h
  have hStuckH : LkAllStuck H := fun _ _ _ h => by cases h
  have hfpS : LiveFootprint H S := by
    refine ⟨fun q c hq hc => ?_, fun q hq => by subst hq; exact Or.inr (Or.inl (by decide))⟩
    subst hq
    rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;> exact absurd hns (by decide)
  have hwfH' : LkHeapWf H' := by
    intro q o hq; dsimp only [H', H] at hq
    by_cases h1 : q = cur'; · subst h1; exact ⟨by decide, by decide⟩
    simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
    by_cases h2 : q = dp; · subst h2; exact ⟨by decide, by decide⟩
    simp only [h2, ↓reduceIte] at hq
    by_cases h3 : q = fv; · subst h3; exact ⟨by decide, by decide⟩
    simp only [h3, ↓reduceIte] at hq
    by_cases h4 : q = fidp; · subst h4; exact ⟨by decide, by decide⟩
    simp [h4, LkHeapMap.empty] at hq
  have hndH' : LkHeapNoDanglingH H' := by
    intro q o hq c hc; dsimp only [H', H] at hq
    by_cases h1 : q = cur'
    · subst h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [oHead, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨oDp, hHdp⟩)
      · exact Or.inr (Or.inl (by decide))
    simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
    by_cases h2 : q = dp
    · subst h2; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [oDp, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨oFid, hHfid⟩)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
    simp only [h2, ↓reduceIte] at hq
    by_cases h3 : q = fv
    · subst h3; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [oFv, LkObjPayload.children, List.mem_singleton] at hc; subst hc
      exact Or.inr (Or.inr ⟨oFid, hHfid⟩)
    simp only [h3, ↓reduceIte] at hq
    by_cases h4 : q = fidp
    · subst h4; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [oFid, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    simp [h4, LkHeapMap.empty] at hq
  have hGeom : LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx :=
    { ext := ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h _ _ => by cases h)⟩
      headFresh := rfl, dpFresh := rfl, fvFresh := rfl, fidFresh := rfl
      headNeDp := by decide, headNeFv := by decide, headNeFid := by decide
      dpNeFv := by decide, dpNeFid := by decide, fvNeFid := by decide
      headObj := ⟨oHead, [], hHcur', rfl, by decide, rfl⟩
      dpObj := ⟨oDp, 1#64, [1#64, 1#64], [0], hHdp, rfl, by decide, rfl, by decide, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact Or.inl (by decide)⟩
      fvObj := ⟨oFv, [], hHfv, rfl, by decide, rfl⟩
      fidObj := ⟨oFid, 1#64, 1#64, [], hHfid, rfl, by decide, rfl, by decide, Or.inl rfl⟩
      oldStuck := fun _ _ h => by cases h }
  have hPosS : LkLctxScopeExtPosH H' S cur cur' :=
    (lkLctxPushGeom_to_scopeExtPosH_S hndH hwfH' hStuckH hfpS rfl hGeom
      (Or.inr (Or.inl (by decide)))).2.2.1
  refine ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, hwfH, hndH, hStuckH, hfpS, rfl,
    Or.inr (Or.inl (by decide)), hwfH', hndH', hGeom, hPosS, fun hOver => ?_⟩
  let S0 : BitVec 64 → Prop := fun p => p = 1#64 ∨ p = fidp
  have hFidEdge : TwoZoneEdge H' LkPersistMap.empty fv fidp :=
    Or.inl ⟨1, [fidp], [], ⟨by decide, by decide, Or.inl ⟨oFv, hHfv, rfl, rfl, rfl⟩⟩, by simp⟩
  have hS0Sub : ∀ p, S0 p → HeapReach H' (fun q => S q ∨ q = fv) p := by
    intro p hp; rcases hp with rfl | rfl
    · exact TwoZoneReach.root (Or.inl rfl)
    · exact TwoZoneReach.step (TwoZoneReach.root (Or.inr rfl)) hFidEdge
  have hSafeCur : LkHandlesSafe H' S0 ([fv] ++ cur :: []) := by
    intro H0 hwf0 _ hext0
    obtain ⟨oFv0, hH0fv, hpayFv0, _, _, _⟩ := hext0.1 fv oFv trivial hHfv
    obtain ⟨oFid0, hH0fid, hpayFid0, _, _, _⟩ := hext0.1 fidp oFid trivial hHfid
    have hFidGt1 : lkRcGt 1 oFid0.hdr.rc :=
      hext0.2 fidp oFid oFid0 1 hHfid hH0fid (Or.inl ⟨by decide, by decide⟩)
    have hFidNotLast : lkRcIsLastRef oFid0.hdr.rc = false := by
      rcases hFidGt1 with ⟨hlt, hub⟩ | hsk
      · unfold lkRcIsLastRef; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => by rw [h] at hlt; exact absurd hlt (by decide),
          fun h => by rw [h] at hub; exact absurd hub (by decide)⟩
      · rw [hsk]; decide
    have hNotReachFv : ¬ HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ [cur], p = x) fv := by
      have hClosed : ∀ {w}, HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ [cur], p = x) w →
          w = 1#64 ∨ w = fidp := by
        intro w hw; induction hw with
        | root hr0 =>
          rcases hr0 with (rfl | rfl) | ⟨x, hx, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
        | step _ hch ih =>
          rcases ih with rfl | rfl
          · rcases hch with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
              exact absurd hns (by decide)
          · rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hmem⟩ |
                ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hmem⟩
            · rw [hH0fid] at ho1; cases ho1; rw [hpayFid0] at hp1; injection hp1 with hos _
              subst hos; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> exact Or.inl rfl
            · cases hp1
            · rw [hH0fid] at ho1; cases ho1; rw [hpayFid0] at hp1; cases hp1
            · cases hp1
      intro hr
      rcases hClosed hr with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    have hDropFv : LkDecDropSafe H0 (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ [cur], p = x)) fv := by
      by_cases hlast : lkRcIsLastRef oFv0.hdr.rc = true
      · refine Or.inr (Or.inr (Or.inr ⟨oFv0, 0, hH0fv, hlast, ?_⟩))
        dsimp only [LkWorklistDropOomSafe, LkDecChildrenOomPost]; rw [hpayFv0]
        dsimp only [oFv, LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost,
          LkPersistMap.empty]
        rw [ite_eq_right (by decide)]
        have hFide : (H0.erase fv) fidp = some oFid0 := by
          simp [LkHeapMap.erase, show fidp ≠ fv by decide, hH0fid]
        rw [hFide]; dsimp only; rw [ite_eq_right (by rw [hFidNotLast]; decide)]
        have hDecEq : (H0.erase fv).decSharedAt fidp =
            (H0.erase fv).insert fidp { oFid0 with hdr := lkDecRc1 oFid0.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hFide]
        rw [hDecEq]
        refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro q o hq ho
          have hqne : q ≠ fv := fun h => hNotReachFv (h ▸ hq)
          by_cases hqf : q = fidp
          · subst hqf; rw [hH0fid] at ho; cases ho
            refine ⟨{ oFid0 with hdr := lkDecRc1 oFid0.hdr },
              by simp [LkHeapMap.insert], rfl, ?_, ?_, ?_⟩ <;>
              (have hf := lkDecRc1_fields_f oFid0.hdr; simp [hf])
          · exact ⟨o, by simp [LkHeapMap.insert, LkHeapMap.erase, hqf, hqne, ho],
              rfl, rfl, rfl, rfl⟩
        · intro q o0 o1 ho0 ho1
          by_cases hqf : q = fidp
          · subst hqf; rw [hH0fid] at ho0; cases ho0
            simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho1; subst ho1; rfl
          · simp only [LkHeapMap.insert, hqf, ↓reduceIte] at ho1
            by_cases hqv : q = fv
            · subst hqv; simp [LkHeapMap.erase] at ho1
            · simp only [LkHeapMap.erase, hqv, ↓reduceIte] at ho1
              rw [ho0] at ho1; cases ho1; rfl
        · intro q o hq hnr
          have hqv : q ≠ fv := fun h => hnr (h ▸ TwoZoneReach.root rfl)
          have hqf : q ≠ fidp := fun h => hnr (h ▸ TwoZoneReach.step (TwoZoneReach.root rfl)
            (Or.inl ⟨oFv0.hdr.tag.toNat, [fidp], [],
              ⟨(hwf0 fv oFv0 hH0fv).1, (hwf0 fv oFv0 hH0fv).2,
               Or.inl ⟨oFv0, hH0fv, rfl, by
                 have h1 := hext0.1 fv oFv trivial hHfv
                 rw [hH0fv] at h1; rcases h1 with ⟨_, h1, _, _, hoth, _⟩
                 cases h1; rw [hoth]; rfl, hpayFv0⟩⟩, by simp⟩))
          simp [LkHeapMap.insert, LkHeapMap.erase, hqf, hqv, hq]
        · intro oA hoA hgt1
          rw [hH0fv] at hoA; cases hoA
          rcases hgt1 with ⟨hlt, hub⟩ | hsk
          · simp only [lkRcIsLastRef, Bool.or_eq_true, beq_iff_eq] at hlast
            rcases hlast with h1 | hm
            · rw [h1] at hlt; exact absurd hlt (by decide)
            · rw [hm] at hub; exact absurd hub (by decide)
          · rw [hsk] at hlast; exact absurd hlast (by decide)
        · intro q o hq hsk
          have hqv : q ≠ fv := fun h => by
            subst h; rw [hH0fv] at hq; cases hq; rw [hsk] at hlast; exact absurd hlast (by decide)
          by_cases hqf : q = fidp
          · subst hqf; rw [hH0fid] at hq; cases hq
            have hdec := lkDecRc1_stuck_f oFid0.hdr hsk
            simp [LkHeapMap.insert, hdec]
          · simp [LkHeapMap.insert, LkHeapMap.erase, hqf, hqv, hq]
      · have hgt : lkRcGt 1 oFv0.hdr.rc := by
          have hgt0 := hext0.2 fv oFv oFv0 0 hHfv hH0fv (Or.inl ⟨by decide, by decide⟩)
          rcases hgt0 with ⟨hlt, hub⟩ | hsk
          · have hne1 : oFv0.hdr.rc ≠ 1#32 := fun h => hlast (by simp [lkRcIsLastRef, h])
            exact Or.inl ⟨by
              have : oFv0.hdr.rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
          · exact Or.inr hsk
        exact Or.inr (Or.inr (Or.inl ⟨oFv0, hH0fv, hgt⟩))
    refine ⟨hDropFv, fun H1 _ _ _ H2 _ _ _ => ⟨Or.inr (Or.inl (by decide)), fun _ _ _ _ => trivial⟩⟩
  have hBad := hOver S0 [fv] [] hS0Sub
    (fun x hx => by simp at hx; subst hx; exact TwoZoneReach.root (Or.inr rfl)) hSafeCur
  -- Execute literal real C0 `lk_dec(rt, fv)` step: erase `fv`, drop `fidp.rc` `2#32 → 1#32`!
  let oFid1 : LkHeapObj := { oFid with hdr := lkDecRc1 oFid.hdr }
  let H1 : LkHeapMap := (H'.erase fv).insert fidp oFid1
  have h1Fid : H1 fidp = some oFid1 := by simp [H1, LkHeapMap.insert]
  have h1Dp : H1 dp = some oDp := by
    simp [H1, LkHeapMap.insert, LkHeapMap.erase, dp, fv, fidp, hHdp]
  have h1Cur' : H1 cur' = some oHead := by
    simp [H1, LkHeapMap.insert, LkHeapMap.erase, cur', fv, fidp, hHcur']
  have hwf1 : LkHeapWf H1 := by
    intro q o hq; dsimp only [H1] at hq
    by_cases hqf : q = fidp
    · subst hqf; exact ⟨by decide, by decide⟩
    simp only [LkHeapMap.insert, hqf, ↓reduceIte] at hq
    by_cases hqv : q = fv
    · subst hqv; simp [LkHeapMap.erase] at hq
    simp only [LkHeapMap.erase, hqv, ↓reduceIte] at hq; exact hwfH' q o hq
  have hnd1 : LkHeapNoDanglingH H1 := by
    intro q o hq c hc
    have hnotFv : c ≠ fv := by
      dsimp only [H1] at hq
      by_cases hqf : q = fidp
      · subst hqf; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        simp only [oFid1, oFid, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl <;> decide
      simp only [LkHeapMap.insert, hqf, ↓reduceIte] at hq
      by_cases hqv : q = fv
      · subst hqv; simp [LkHeapMap.erase] at hq
      simp only [LkHeapMap.erase, hqv, ↓reduceIte] at hq
      dsimp only [H', H] at hq
      by_cases h1 : q = cur'
      · subst h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        simp only [oHead, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
      by_cases h2 : q = dp
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        simp only [oDp, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> decide
      simp only [h2, ↓reduceIte] at hq
      simp [hqv, hqf, LkHeapMap.empty] at hq
    have hpayOld : ∃ o0, H' q = some o0 ∧ o.pay = o0.pay := by
      dsimp only [H1] at hq
      by_cases hqf : q = fidp
      · subst hqf; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨oFid, hHfid, rfl⟩
      simp only [LkHeapMap.insert, hqf, ↓reduceIte] at hq
      by_cases hqv : q = fv
      · subst hqv; simp [LkHeapMap.erase] at hq
      simp only [LkHeapMap.erase, hqv, ↓reduceIte] at hq; exact ⟨o, hq, rfl⟩
    obtain ⟨o0, ho0, hpy⟩ := hpayOld
    rcases hndH' q o0 ho0 c (hpy ▸ hc) with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hcf : c = fidp
      · subst hcf; exact Or.inr (Or.inr ⟨oFid1, h1Fid⟩)
      · exact Or.inr (Or.inr ⟨oc, by
          simp [H1, LkHeapMap.insert, LkHeapMap.erase, hcf, hnotFv, hoc]⟩)
  have hStepFv : LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ [cur'], p = x)) fv H' H1 := by
    have hNoFv : ∀ {w}, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ [cur'], p = x) w → w ≠ fv := by
      have hSet : ∀ {w}, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ [cur'], p = x) w →
          w = 1#64 ∨ w = fidp ∨ w = cur' ∨ w = dp := by
        intro w hw; induction hw with
        | root hr =>
          rcases hr with (rfl | rfl) | ⟨x, hx, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inr (Or.inl rfl))
        | step _ hch ih =>
          rcases ih with rfl | rfl | rfl | rfl
          · rcases hch with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
              exact absurd hns (by decide)
          · rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hm⟩ |
                ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hm⟩
            · rw [hHfid] at ho1; cases ho1; injection hp1 with hos _; subst hos
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact Or.inl rfl
            · cases hp1
            · rw [hHfid] at ho1; cases ho1; cases hp1
            · cases hp1
          · rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hm⟩ |
                ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hm⟩
            · rw [hHcur'] at ho1; cases ho1; injection hp1 with hos _; subst hos
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inl rfl
            · cases hp1
            · rw [hHcur'] at ho1; cases ho1; cases hp1
            · cases hp1
          · rcases hch with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hm⟩ |
                ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hm⟩
            · rw [hHdp] at ho1; cases ho1; injection hp1 with hos _; subst hos
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inl rfl
            · cases hp1
            · rw [hHdp] at ho1; cases ho1; cases hp1
            · cases hp1
      intro w hw; rcases hSet hw with rfl | rfl | rfl | rfl <;> decide
    refine ⟨fun q o hq ho => ?_, fun q o0 o1 ho0 ho1 => ?_, fun q o hq hnr => ?_,
      fun oA hoA hgt1 => ?_, fun q o hq hsk => ?_⟩
    · have hqv := hNoFv hq
      by_cases hqf : q = fidp
      · subst hqf; rw [hHfid] at ho; cases ho
        exact ⟨oFid1, h1Fid, rfl, by decide, by decide, by decide⟩
      · exact ⟨o, by simp [H1, LkHeapMap.insert, LkHeapMap.erase, hqf, hqv, ho], rfl, rfl, rfl, rfl⟩
    · dsimp only [H1] at ho1
      by_cases hqf : q = fidp
      · subst hqf; rw [hHfid] at ho0; cases ho0
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho1; subst ho1; rfl
      simp only [LkHeapMap.insert, hqf, ↓reduceIte] at ho1
      by_cases hqv : q = fv
      · subst hqv; simp [LkHeapMap.erase] at ho1
      simp only [LkHeapMap.erase, hqv, ↓reduceIte] at ho1; rw [ho0] at ho1; cases ho1; rfl
    · have hqv : q ≠ fv := fun h => hnr (h ▸ TwoZoneReach.root rfl)
      have hqf : q ≠ fidp := fun h => hnr (h ▸ TwoZoneReach.step (TwoZoneReach.root rfl) hFidEdge)
      simp [H1, LkHeapMap.insert, LkHeapMap.erase, hqf, hqv, hq]
    · rw [hHfv] at hoA; cases hoA
      rcases hgt1 with ⟨hlt, _⟩ | hsk
      · exact absurd hlt (by decide)
      · exact absurd hsk (by decide)
    · dsimp only [H', H] at hq
      by_cases h1 : q = cur'
      · subst h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hsk (by decide)
      simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
      by_cases h2 : q = dp
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hsk (by decide)
      simp only [h2, ↓reduceIte] at hq
      by_cases h3 : q = fv
      · subst h3; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hsk (by decide)
      simp only [h3, ↓reduceIte] at hq
      by_cases h4 : q = fidp
      · subst h4; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hsk (by decide)
      simp [h4, LkHeapMap.empty] at hq
  -- Now extract `LkDecDropSafe H1 (HeapReach H1 S0) cur'` and derive contradiction!
  have hDropCur' :=
    ((hBad H' hwfH' hndH' (LkHeapExt.refl H')).2 H1 hwf1 hnd1 hStepFv H1 hwf1 hnd1
      (LkHeapExt.refl H1)).1
  rcases hDropCur' with h0 | hsc | ⟨oA, hoA, hgt1⟩ | ⟨eo, steps, heo, _, hwork⟩
  · exact absurd h0 (by decide)
  · exact absurd hsc (by decide)
  · rw [h1Cur'] at hoA; cases hoA
    rcases hgt1 with ⟨hlt, _⟩ | hsk
    · exact absurd hlt (by decide)
    · exact absurd hsk (by decide)
  · rw [h1Cur'] at heo; cases heo
    -- Trace the non-OOM branch: `cur'` erases `dp`, `dp` erases `fidp`!
    have hFid1Last : lkRcIsLastRef oFid1.hdr.rc = true := by decide
    cases steps with
    | zero =>
      dsimp only [LkWorklistDropOomSafe, oHead, LkObjPayload.children, LkDecChildrenOomPost,
        LkDecChildOomPost, LkPersistMap.empty] at hwork
      rw [ite_eq_right (by decide)] at hwork
      have hDpE : (H1.erase cur') dp = some oDp := by
        simp [LkHeapMap.erase, show dp ≠ cur' by decide, h1Dp]
      rw [hDpE] at hwork; dsimp only at hwork; rw [ite_eq_left (by decide)] at hwork
      have hNonOom := hwork.1
      rw [ite_eq_left (by decide)] at hNonOom
      cases hNonOom.1
    | succ s1 =>
      dsimp only [LkWorklistDropOomSafe, oHead, LkObjPayload.children, LkDecChildrenOomPost,
        LkDecChildOomPost, LkPersistMap.empty] at hwork
      rw [ite_eq_right (by decide)] at hwork
      have hDpE : (H1.erase cur') dp = some oDp := by
        simp [LkHeapMap.erase, show dp ≠ cur' by decide, h1Dp]
      rw [hDpE] at hwork; dsimp only at hwork; rw [ite_eq_left (by decide)] at hwork
      have hNonOom := hwork.1
      rw [ite_eq_left (by decide)] at hNonOom
      rcases hNonOom with ⟨hqNil, _, _⟩ | ⟨Q1, nxt1, o1, hqEq, ho1, hw1⟩
      · cases hqNil
      · have hQ1 : Q1 = [] ∧ nxt1 = dp := by
          cases Q1 with
          | nil => simpa using hqEq.symm
          | cons _ _ => simp at hqEq
        obtain ⟨rfl, rfl⟩ := hQ1
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho1; subst ho1
        -- Now pop `dp`: non-OOM branch erases `fidp` (`rc = 1#32`!)!
        cases s1 with
        | zero =>
          dsimp only [LkWorklistDropOomSafe, oDp, LkObjPayload.children, LkDecChildrenOomPost,
            LkDecChildOomPost, LkPersistMap.empty] at hw1
          rw [ite_eq_left (by decide), ite_eq_right (by decide)] at hw1
          have hFidE : ((H1.erase cur').erase dp) fidp = some oFid1 := by
            simp [LkHeapMap.erase, show fidp ≠ dp by decide, show fidp ≠ cur' by decide, h1Fid]
          rw [hFidE] at hw1; dsimp only at hw1; rw [hFid1Last, ite_eq_left rfl] at hw1
          have h2 := hw1.1
          rw [ite_eq_left (by decide), ite_eq_left (by decide)] at h2
          cases h2.1
        | succ s2 =>
          dsimp only [LkWorklistDropOomSafe, oDp, LkObjPayload.children, LkDecChildrenOomPost,
            LkDecChildOomPost, LkPersistMap.empty] at hw1
          rw [ite_eq_left (by decide), ite_eq_right (by decide)] at hw1
          have hFidE : ((H1.erase cur').erase dp) fidp = some oFid1 := by
            simp [LkHeapMap.erase, show fidp ≠ dp by decide, show fidp ≠ cur' by decide, h1Fid]
          rw [hFidE] at hw1; dsimp only at hw1; rw [hFid1Last, ite_eq_left rfl] at hw1
          have h2 := hw1.1
          rw [ite_eq_left (by decide), ite_eq_left (by decide)] at h2
          rcases h2 with ⟨hqNil, _, _⟩ | ⟨Q2, nxt2, o2, hqEq2, ho2, hw2⟩
          · cases hqNil
          · have hQ2 : Q2 = [] ∧ nxt2 = fidp := by
              cases Q2 with
              | nil => simpa using hqEq2.symm
              | cons _ _ => simp at hqEq2
            obtain ⟨rfl, rfl⟩ := hQ2
            simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho2; subst ho2
            -- `fidp` has only scalar children `[1#64, 1#64]`, so worklist terminates immediately
            -- with `H_final = (((H1.erase cur').erase dp).erase fidp)` where `H_final fidp = none`!
            have hFinal : LkDecStep (HeapReach H1 (fun p => S0 p ∨ ∃ x ∈ ([] : List (BitVec 64)),
                p = x)) cur' H1 (((H1.erase cur').erase dp).erase fidp) := by
              cases s2 with
              | zero =>
                dsimp only [LkWorklistDropOomSafe, oFid1, oFid, LkObjPayload.children,
                  LkDecChildrenOomPost, LkDecChildOomPost, LkPersistMap.empty] at hw2
                rw [ite_eq_left (by decide), ite_eq_left (by decide)] at hw2
                exact hw2.2.2
              | succ _ =>
                dsimp only [LkWorklistDropOomSafe, oFid1, oFid, LkObjPayload.children,
                  LkDecChildrenOomPost, LkDecChildOomPost, LkPersistMap.empty] at hw2
                rw [ite_eq_left (by decide), ite_eq_left (by decide)] at hw2
                rcases hw2 with ⟨_, _, hst⟩ | ⟨_, _, _, hq3, _, _⟩
                · exact hst
                · cases (List.append_eq_nil_iff.mp hq3.symm).2
            obtain ⟨oFin, hFin, _⟩ := hFinal.1 fidp oFid1
              (TwoZoneReach.root (Or.inl (Or.inr rfl))) h1Fid
            simp [LkHeapMap.erase] at hFin

/-- **Candid `0`-Hypothesis Obstruction (`obstruct_lctxScopeExtPosH_fv_union`, Audit Fact 1!):**
Historical/mathematical proof that `SF-E1`'s legacy over-wide
`LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur'` is **PROVABLY FALSE**
on real C0 `LkLctxPushGeom` even when `H = empty` (`LkAllStuck H`!) and `cur = 1#64`!
Now superseded across `SF-D5a` & `SF-E1` by `LkLctxPushBagSafeH H' S cur cur' fv` (see
`obstruct_lctxScopeExtPosH_fv_union_vs_pushBagSafe`). -/
theorem obstruct_lctxScopeExtPosH_fv_union :
    ∃ (H H' : LkHeapMap) (S : BitVec 64 → Prop) (cur cur' dp fv fidp ngPfx : BitVec 64),
      LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkAllStuck H ∧ LiveFootprint H S ∧ S cur ∧
      LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧
      LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx ∧
      LkLctxScopeExtPosH H' S cur cur' ∧
      ¬ LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur' :=
  let ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10⟩ :=
    obstruct_lctxScopeExtPosH_fv_union_core
  ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **`0`-Hypothesis Joint Positive/Negative Contrast
(`obstruct_lctxScopeExtPosH_fv_union_vs_pushBagSafe`):**
On the exact same concrete `LkLctxPushGeom` where the legacy over-wide
`LkLctxScopeExtPosH H' (HeapReach H' (S ∪ {fv})) cur cur'` fails, BOTH `LkLctxScopeExtPosH H' S`
AND the tightened real-C0 **`LkLctxPushBagSafeH H' S cur cur' fv`** HOLD! -/
theorem obstruct_lctxScopeExtPosH_fv_union_vs_pushBagSafe :
    ∃ (H H' : LkHeapMap) (S : BitVec 64 → Prop) (cur cur' dp fv fidp ngPfx : BitVec 64),
      LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkAllStuck H ∧ LiveFootprint H S ∧ S cur ∧
      LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧
      LkLctxPushGeom H H' cur cur' dp fv fidp ngPfx ∧
      LkLctxScopeExtPosH H' S cur cur' ∧
      LkLctxPushBagSafeH H' S cur cur' fv ∧
      ¬ LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur' :=
  let ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, h1, h2, h3, h4, h5, hng, h6, h7, h8, h9, h10⟩ :=
    obstruct_lctxScopeExtPosH_fv_union_core
  ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    (lkLctxPushGeom_to_pushBagSafeH h2 h6 h3 h4 h5 h8 hng).1, h10⟩

/-! ## 2. All `5/5` `AlgLctx` Real-C0 Discharges on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!) -/

/-- `LocalCtx`-enabled core assembly invariant (`SfAssemblyLctxCoreH`): wraps `SfAlgLctxInvAt`
(live `lkNameGenMem`, exact `LkRcInv`, global `LkNameGenModel` freshness, `SfFVarStorePrefCoh`)
with `Fr.headPin`, projecting directly to `SfAssemblyInvHCore` and projected from
`SfAssemblyLctxInvH`! -/
@[expose] def SfAssemblyLctxCoreH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfAlgLctxInvAt cfg Ψ fvSt ng H (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m ∧
  (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

theorem SfAssemblyLctxInvH.to_lctxCore {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfAssemblyLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m :=
  ⟨h.1, h.2.2.2.2⟩

theorem SfAssemblyLctxCoreH.to_core {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps k m}
    (h : SfAssemblyLctxCoreH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m := by
  rcases h with ⟨⟨_, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, _, hndV, hch, hlp, hrlp, hng, _, _, _, _, _, hmem⟩, hp⟩
  have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) := by
    funext p; unfold rcFull; omega
  exact ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hEq.symm ▸ hrc, hEq.symm ▸ hRlive⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩

/-- **Target 19/25 (`lk_lctx_validate_fvars`):** read-only real compiled C0 discharge on
`SfAssemblyLctxCoreH` inside `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!). -/
theorem sfZeroAlg_validateFvars_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {Δ lps k num fvars m} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr} {Rf : Mem 64 → Prop}
    {Q : Post [i32]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hnum : num ≠ 0#64 → fvars ≠ 0#64 →
      fvPtrs.length = num.toNat ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      (array64 fvars fvPtrs ⋆ Rf) m ∧ ListRel (LiveExprIn H) fvPtrs fvEs)
    (hQ : ∀ r, (r = 0#32 ∨ r = 1#32) → (num = 0#64 → r = 1#32) →
      (num ≠ 0#64 → fvars = 0#64 → r = 0#32) →
      (num ≠ 0#64 → fvars ≠ 0#64 →
        (r = 1#32 ↔ ∀ e ∈ fvEs, ∃ fid e', e = .fvar fid ∧
          vLCtxLookupFVar Δ.entries fid = some e')) → Q (r, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algLctx Ψ).2.2.1 _ _ _ _ (sfa_validateFvars_ok hm.1 hnum hQ)

/-- **Target 19/25 (`lk_lctx_validate_fvars`, `u64VecMem` form):** direct `u64VecMem` discharge
inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_validateFvars_u64Vec_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A P hpPin Δ lps k m}
    {fd fs fc : BitVec 64} {fCapB : Nat} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr}
    {Q : Post [i32]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R
      ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, hpPin⟩ Δ lps k m)
    (hrel : ListRel (LiveExprIn H) fvPtrs fvEs)
    (hQ : ∀ r, (r = 0#32 ∨ r = 1#32) → (fs = 0#64 → r = 1#32) →
      (fs ≠ 0#64 → fd ≠ 0#64 →
        (r = 1#32 ↔ ∀ e ∈ fvEs, ∃ fid e', e = .fvar fid ∧
          vLCtxLookupFVar Δ.entries fid = some e')) → Q (r, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.base.tc + 8#64, fs, fd, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algLctx Ψ).2.2.1 _ _ _ _ (sfa_validateFvars_u64Vec_ok hm.1 hrel hQ)

/-- **Target 20/25 (`lk_lctx_mk_cdecl_fresh`):** real compiled C0 discharge directly in
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), yielding **`LkLctxPushGeom`**, **`LkLctxScopeExtPosH H' S`**,
**`LkLctxPushBagSafeH H' S head head' fv`** (matching `SfAssemblyStructAlgExt.mkCdeclFresh_ok`!),
`HeapReach H' (fun p => p = head') head`, `¬ HeapReach H' (fun p => S p ∨ p = fv) head'`,
`cell64 (tc + 8) head'`, `LkLiveObjAtH H' head'`, `BorrowStepH`, `FreshOwnedH`, `LctxPushOwnedC`,
AND updated `SfAssemblyLctxCoreH`! -/
theorem sfZeroAlg_mkCdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {S : BitVec 64 → Prop} {Δ lps k m} {bnP dP : BitVec 64} {biW : BitVec 32}
    {nm : LkName} {dE : LkExpr} {bi : LkBinderInfo} {A' : VExpr} {uA : VLevel} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S)
    (hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h)
    (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE) (hbi : biW = bi.toU8.setWidth 32)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE A') (hBu : InBound (uA.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA))
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → BorrowStepH S H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        (∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) ∧
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLiveObjAtH H' head' ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ LkLctxPushBagSafeH H' S head head' fv ∧
        HeapReach H' (fun p => p = head') head ∧
        ¬ HeapReach H' (fun p => S p ∨ p = fv) head' ∧
        FreshOwnedH H H' S fv ∧ LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
          ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, bnP, dP] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' bnP nm ∧
        LiveExprIn H' dP dE ∧ LiveExprIn H' fv (.fvar fid) ∧ vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid)) →
      Q (fv, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False) := by
  have hndH := hm.1.to_noDangling
  apply (sfFullCompiledTcEnv_algLctx Ψ).1
  refine sfa_mkCdeclFresh_ok hMeta hst24 hm.1 hbn hd hbi hlc hcoh htr hBu hAT
    fun fv H' m' hle hOom hOk => ?_
  by_cases hfv0 : fv = 0#64
  · obtain ⟨hStPres, ng', hng', hInv'⟩ := hOom hfv0
    have hext : LkHeapExt H H' :=
      ⟨fun q o _ hq => ⟨o, hStPres q o hq (hStuck q o trivial hq), rfl, rfl, rfl, rfl⟩,
       fun q o o' _ hq hq' hgt => by
         rw [hStPres q o hq (hStuck q o trivial hq)] at hq'; cases hq'; exact hgt⟩
    exact hQ fv H' m' hle (borrowStepH_of_heapExt hext)
      (fun _ => ⟨ng', hng', hInv', fun _ h => by cases h⟩) (fun h => absurd hfv0 h)
  · obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, hmHead', hG, hNgPfx, hInv', hCH,
      hCD, hIdx, hFid, hBn', hD', hFv', hFr, hAvoid, _⟩ := hOk hfv0
    obtain ⟨hBor, hSc, hPos, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExtPosH_S hndH hInv'.to_heapWf
      hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
    obtain ⟨hBagSafe, hReachHead, hNotReachHead'⟩ := lkLctxPushGeom_to_pushBagSafeH hndH
      hInv'.to_heapWf hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
    have hLiveHead' : LkLiveObjAtH H' head' :=
      let ⟨eoH, _, hH'h, _⟩ := hG.headObj; Or.inr (Or.inr ⟨eoH, hH'h⟩)
    exact hQ fv H' m' hle hBor (fun h => absurd h hfv0) fun _ =>
      ⟨head, head', dp, idxp, fidp, ngPfx, idx, hmHead, hmHead', hLiveHead', hG, hSc, hPos,
        hBagSafe, hReachHead, hNotReachHead', hFrFv, hPush,
        ⟨hInv', fun _ h => by cases h⟩, hCH, hCD, hIdx, hFid, hBn', hD', hFv', hFr, hAvoid⟩

/-- **Direct Real-C0 Discharge of `SfAssemblyStructAlgExt.mkCdeclFresh_ok` (`0` `Γrem`!):**
On `SfAssemblyLctxCoreH` + `LkAllStuck H` directly inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!),
`sfZeroAlg_mkCdeclFresh_ok` directly discharges EVERY SINGLE postcondition clause of the tightened
`SfAssemblyStructAlgExt.mkCdeclFresh_ok` 1-to-1 — including hoisted `BorrowStepH S H H'` on BOTH
`fv = 0#64` (OOM) and `fv ≠ 0#64` (success), `FreshOwnedH`, `cell64 (tc + 8) cur'`,
`LkLiveObjAtH H' cur'`, `HeapReach H' (fun p => p = cur') cur`,
`cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur'`,
**`LkLctxPushBagSafeH H' S cur cur' fv`**, `vLCtxFreshFVar`, `LiveExprIn H' fv (.fvar fid)`! -/
theorem sfZeroAlg_mkCdeclFresh_discharges_structAlgExt_post {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {S : BitVec 64 → Prop} {Δ lps k cur bn nmN bd bi dE d' u m} {biE : LkBinderInfo}
    {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hcur : ∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S) (hScur : S cur)
    (hbn : LiveNameIn H bn nmN) (hd : LiveExprIn H bd dE) (hbi : bi = biE.toU8.setWidth 32)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE d') (hBu : InBound (u.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u))
    (hQ : ∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfAssemblyLctxCoreH cfg Ψ
             (fun id => if id = fid then some (.cdecl dE) else fvSt id)
             (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
             ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False) := by
  have hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h := by
    intro h ⟨R0, h0⟩
    obtain ⟨Rcur, hc⟩ := hcur
    have heq : h = cur := Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hc))
    exact heq ▸ hScur
  refine sfZeroAlg_mkCdeclFresh_ok hMeta hst24 hm hStuck hfpS hShead hbn hd hbi hlc hcoh htr hBu
    hAT fun fv H' m' _ hBor hOom hOk => hQ fv H' m' hBor ?_
  by_cases hfv0 : fv = 0#64
  · exact Or.inl ⟨hfv0, hOom hfv0⟩
  · obtain ⟨head, head', _, _, _, _, _, ⟨R0, h0⟩, ⟨R', h'⟩, hLiveH', _, _, _, hBag, hReach,
      hNotReach, hFrFv, _, hCore', _, _, _, _, _, _, hFv', hFresh, _⟩ := hOk hfv0
    obtain ⟨Rcur, hc⟩ := hcur
    have heq : head = cur := Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hc))
    subst heq
    exact Or.inr ⟨hfv0, hFrFv, head', R', (lkNgenNextPure ng).1, h', hLiveH', hReach,
      Or.inr hNotReach, hBag, hFresh, hFv', hCore'⟩

/-- **Target 21/25 (`lk_lctx_mk_ldecl_fresh`):** real compiled C0 discharge directly in
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), yielding **`LkLctxPushGeom`**, **`LkLctxScopeExtPosH H' S`**,
**`LkLctxPushBagSafeH H' S head head' fv`**, `BorrowStepH`, `FreshOwnedH`, `LctxPushOwnedC`, AND
updated `SfAssemblyLctxCoreH`! -/
theorem sfZeroAlg_mkLdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {S : BitVec 64 → Prop} {Δ lps k m} {lnP tyP valP : BitVec 64}
    {nm : LkName} {tyE valE : LkExpr} {ty' val' : VExpr} {uTy : VLevel} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S)
    (hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h)
    (hln : LiveNameIn H lnP nm) (hty : LiveExprIn H tyP tyE) (hval : LiveExprIn H valP valE)
    (hlcT : UnivTcFullCicBase.lkExprLC tyE) (hlcV : UnivTcFullCicBase.lkExprLC valE)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (uTy.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty')
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
        (∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) ∧
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLiveObjAtH H' head' ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ LkLctxPushBagSafeH H' S head head' fv ∧
        HeapReach H' (fun p => p = head') head ∧
        ¬ HeapReach H' (fun p => S p ∨ p = fv) head' ∧
        FreshOwnedH H H' S fv ∧ LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
          ⟨Fr.tcFr, none⟩ (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, lnP, tyP, valP] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' lnP nm ∧
        LiveExprIn H' tyP tyE ∧ LiveExprIn H' valP valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid)) →
      Q (fv, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False) := by
  have hndH := hm.1.to_noDangling
  apply (sfFullCompiledTcEnv_algLctx Ψ).2.1
  refine sfa_mkLdeclFresh_ok hMeta hst24 hm.1 hln hty hval hlcT hlcV hcohT hcohV htrT htrV hBu
    hTyS hValT fun fv H' m' hle hOom hOk => hQ fv H' m' hle
      (fun h0 => let ⟨ng', hng', hInv'⟩ := hOom h0; ⟨ng', hng', hInv', fun _ h => by cases h⟩)
      fun hfv0 => ?_
  obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, hmHead', hG, hNgPfx, hInv', hCH, hCD,
    hIdx, hFid, hLn', hTy', hVal', hFv', hFr, hAvoid, _⟩ := hOk hfv0
  obtain ⟨hBor, hSc, hPos, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExtPosH_S hndH hInv'.to_heapWf
    hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  obtain ⟨hBagSafe, hReachHead, hNotReachHead'⟩ := lkLctxPushGeom_to_pushBagSafeH hndH
    hInv'.to_heapWf hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  have hLiveHead' : LkLiveObjAtH H' head' :=
    let ⟨eoH, _, hH'h, _⟩ := hG.headObj; Or.inr (Or.inr ⟨eoH, hH'h⟩)
  exact ⟨head, head', dp, idxp, fidp, ngPfx, idx, hmHead, hmHead', hLiveHead', hG, hBor, hSc, hPos,
    hBagSafe, hReachHead, hNotReachHead', hFrFv, hPush,
    ⟨hInv', fun _ h => by cases h⟩, hCH, hCD, hIdx, hFid, hLn', hTy', hVal', hFv', hFr, hAvoid⟩

/-- **Target 22a/25 (`lk_lctx_mk_pi` Lam, `0` extra callee hyps on `LkExprBindFastOk`, Audit Fact
4!):** executes directly inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_mkPiLam_fast_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R A P hpPin sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R
      ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, hpPin⟩
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m →
      LiveLamBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E) (hdomR : LkExprBindFastOk r1E)
    (hdomBs : ∀ x ∈ bs, LkExprBindFastOk x.2.2.1)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if res = 0#64 then R else rcAdd1 R res)
        ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, none⟩
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algLctx Ψ).2.2.2.2.1 _ _ _ _
    (sfa_mkPiLam_ok (lkAlgExprBindCallees_fast cfg Ψ) hm.1 hlb hnd hr1 hdomR hdomBs hrel hfvReach
      fun res H' m' hle hm' hres => hQ res H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-- **Target 22b/25 (`lk_lctx_mk_pi` Let, `0` extra callee hyps on `LkExprBindFastOk`, Audit Fact
4!):** executes directly inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_mkPiLet_fast_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R A P hpPin sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R
      ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, hpPin⟩
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
        Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m →
      LiveLetBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E) (hdomR : LkExprBindFastOk r1E)
    (hdomBs : ∀ x ∈ bs, LkExprBindFastOk x.2.2.1 ∧ LkExprBindFastOk x.2.2.2.1)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if res = 0#64 then R else rcAdd1 R res)
        ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, none⟩
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLetPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 1#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algLctx Ψ).2.2.2.2.1 _ _ _ _
    (sfa_mkPiLet_ok (lkAlgExprBindCallees_fast cfg Ψ) hm.1 hlb hnd hr1 hdomR hdomBs hrel hfvReach
      fun res H' m' hle hm' hres => hQ res H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-- **Target 23/25 (`lk_lctx_mk_lambda`, `0` extra callee hyps on `LkExprBindFastOk`, Audit Fact
4!):** executes directly inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), returning `TrExprS` (and
full `denVOfHC` on `.proj`-free heaps) for `VExpr.lams doms r'`! -/
theorem sfZeroAlg_lctxMkLambda_fast_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {Δ Δn : VLCtx} {lps k m} {num fvars r : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {rE : LkExpr} {r' : VExpr} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δn lps k m)
    (harr : ∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64) (hnum : num.toNat = ptrs.length)
    (hfit : ptrs.length * 8 < 2 ^ 64) (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p) (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : UnivTcFullCicBase.lkExprLC rE)
    (hdomR : LkExprBindFastOk rE)
    (hdomAll : ∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → LkExprBindFastOk e)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algLctx Ψ).2.2.2.2.2 _ _ _ _
    (sfa_lctxMkLambda_defEq_ok (lkAlgExprBindCallees_fast cfg Ψ) hm.1 harr hnum0 hnum hfit hlen
      hrel hfvReach hpush hr hlc hdomR hdomAll htr
      fun lam H' m' hle hm' hres => hQ lam H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-- **Target 22/25 + 23/25 General Callee Lift (`sfZeroAlg_lctxMkLambda_gen_wp`, Audit Fact 4!):**
for general fvar-containing domains `Dom` supplied with `LkAlgExprBindCallees`, real compiled
`lk_lctx_mk_lambda.body` executes directly on `SfAssemblyLctxCoreH`! -/
theorem sfZeroAlg_lctxMkLambda_gen_wp (Γ : Env) {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec))
    {fvSt ng H R} {Fr : SfAssemblyFrame} {Δ Δn : VLCtx} {lps k m} {num fvars r : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {rE : LkExpr} {r' : VExpr} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δn lps k m)
    (harr : ∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64) (hnum : num.toNat = ptrs.length)
    (hfit : ptrs.length * 8 < 2 ^ 64) (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p) (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : UnivTcFullCicBase.lkExprLC rE) (hdomR : Dom rE)
    (hdomAll : ∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → Dom e)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    Func.wp Γ lk_lctx_mk_lambda.body
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  lk_lctx_mk_lambda_ext_wp Γ hc.absMono hc.hasMono hc.lowMono hBind _ m Q (fun _ _ _ _ => False)
    (sfa_lctxMkLambda_defEq_ok hc hm.1 harr hnum0 hnum hfit hlen hrel hfvReach hpush hr hlc hdomR
      hdomAll htr fun lam H' m' hle hm' hres => hQ lam H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-! ## 3. Exact Real-C0 `SfZeroAlgStructExt`, `2/2` `AlgLevel` + `15/15` `DefEqDelta`, & `25/25`
Master Certificate -/

/-- **Exact Real-C0 `SfZeroAlgStructExt` Boundary (Wave-E4 Fix!):**
Directly matches the tightened real-C0 `SfAssemblyStructAlgExt.mkCdeclFresh_ok` contract
(**`LkLctxPushBagSafeH H' S head head' fv`** + `LkLctxScopeExtPosH H' S head head'` +
`HeapReach H' (fun p => p = head') head` + `¬ HeapReach H' (fun p => S p ∨ p = fv) head'` +
`cell64 (tc + 8) head'` + `LkLiveObjAtH H' head'` + `LkLctxPushGeom` + `LctxPushOwnedC`),
discharged directly from `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
structure SfZeroAlgStructExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  mkCdeclFresh_realC0 : ∀ fvSt ng H R (Fr : SfAssemblyFrame) S Δ lps k bnP dP biW nm dE
      (bi : LkBinderInfo) A' uA m (Q : Post [i64]),
    SfUnifiedCicMeta InBound bud env oc lkenv → cfg.base.st + 24#64 ≠ 0#64 →
    SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δ lps k m →
    LkAllStuck H → LiveFootprint H S →
    (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h) →
    LiveNameIn H bnP nm → LiveExprIn H dP dE → biW = bi.toU8.setWidth 32 →
    UnivTcFullCicBase.lkExprLC dE →
    (∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE) →
    TrExprS env lkenv lps Δ dE A' → InBound (uA.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA) →
    (∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → BorrowStepH S H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp fidp ngPfx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLiveObjAtH H' head' ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ LkLctxPushBagSafeH H' S head head' fv ∧
        HeapReach H' (fun p => p = head') head ∧
        ¬ HeapReach H' (fun p => S p ∨ p = fv) head' ∧
        FreshOwnedH H H' S fv ∧ LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
          ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) A') lps k m') →
      Q (fv, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct real-C0 construction of `SfZeroAlgStructExt cfg Ψ` on zero-shadowing
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, exact `LkLctxPushBagSafeH H' S head head' fv`!). -/
theorem sfZeroAlg_structExt_of_fullEnv {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfZeroAlgStructExt cfg Ψ where
  mkCdeclFresh_realC0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMeta hst24 hm hStuck hfpS
      hShead hbn hd hbi hlc hcoh htr hBu hAT hQ =>
    sfZeroAlg_mkCdeclFresh_ok hMeta hst24 hm hStuck hfpS hShead hbn hd hbi hlc hcoh htr hBu hAT
      fun fv H' m' hle hBor hOom hOk => hQ fv H' m' hle hBor hOom fun hfv0 =>
        let ⟨head, head', dp, _, fidp, ngPfx, _, _, hmHead', hLiveH', hG, hSc, hPos, hBag,
          hReach, hNotReach, hFrFv, hPush, ⟨hInv', _⟩, _⟩ := hOk hfv0
        ⟨head, head', dp, fidp, ngPfx, hmHead', hLiveH', hG, hSc, hPos, hBag, hReach,
          hNotReach, hFrFv, hPush, ⟨hInv', fun _ h => by cases h⟩⟩

/-- **Target 24/25 (`lk_level_is_equivalent`, `SF-E3-AlgLevel`):**
real compiled `lk_level_is_equivalent` on `SfAssemblyInvHExt` directly inside zero-shadowing
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `LkBaseWorld`, `0` `lkLevelSize < 2^60`!)! -/
theorem sfZeroAlg_levelEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k u1 u2 u1E u2E m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hu1 : LiveLevelIn H u1 u1E) (hu2 : LiveLevelIn H u2 u2E)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvHExt cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) :=
  Or.inr (Or.inr (sfAssemblyExt_levelEquiv_ok hm hfp hu1 hu2 hQ))

/-- **Target 25/25 (`lk_tc_level_list_equiv`, `SF-E3-AlgLevel`):**
real compiled `lk_tc_level_list_equiv` on `SfAssemblyInvHExt` directly inside zero-shadowing
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `LkBaseWorld`, `0` `lkLevelSize < 2^60`!)! -/
theorem sfZeroAlg_levelListEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k tl sl l1 l2 m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m)
    (h1 : LiveLevelsIn H tl l1) (h2 : LiveLevelsIn H sl l2)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfAssemblyInvHExt cfg Ψ H' Fr Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.base.tc, tl, sl, ()) m Q (fun _ _ _ _ => False) :=
  Or.inr (Or.inr (sfAssemblyExt_levelListEquiv_ok hm h1 h2 hQ))

/-- **Zero-Mock `15/15` `TcDeltaLowerOpsCastH` (`SF-D5b`)** directly on `SfAssemblyInvHExt` +
zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` `hcic`, `0` `Γrem`, `0` mocks!)! -/
theorem sfZeroAlg_tcDeltaLowerOpsCastH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvHExt cfg Ψ) (sfFullCompiledTcEnv Ψ) :=
  let h := sfAssemblyExt_tcDeltaLowerOpsCastH_of_compiled cfg Ψ
  { inv_wf := h.inv_wf
    inv_noDangling := h.inv_noDangling
    inv_ptrs := h.inv_ptrs
    ctorGet_const0 := fun _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_const0 _ _ _ _ _ _ _ _ _ _ hm he hQ))
    ctorGet_const1 := fun _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_const1 _ _ _ _ _ _ _ _ _ _ hm he hQ))
    ctorGet_fvar0 := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_fvar0 _ _ _ _ _ _ _ _ _ hm he hQ))
    ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_proj0 _ _ _ _ _ _ _ _ _ _ _ hm he hQ))
    ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_proj1 _ _ _ _ _ _ _ _ _ _ _ hm he hQ))
    ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.ctorGet_proj2 _ _ _ _ _ _ _ _ _ _ _ hm he hQ))
    tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.tag_expr_ok _ _ _ _ _ _ _ _ _ hm he hQ))
    nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inr (Or.inr (h.nameEq_ok _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ))
    natBeq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inr (Or.inr (h.natBeq_ok _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ))
    levelListEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inr (Or.inr (h.levelListEquiv_ok _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ))
    getAppFn_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.getAppFn_ok _ _ _ _ _ _ _ _ _ hm he hQ))
    isDelta_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inr (Or.inr (h.isDelta_ok _ _ _ _ _ _ _ _ _ hm he hQ))
    cinfoName_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
      Or.inr (Or.inr (h.cinfoName_ok _ _ _ _ _ _ _ _ _ hm hc hQ))
    cinfoHints_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
      Or.inr (Or.inr (h.cinfoHints_ok _ _ _ _ _ _ _ _ _ hm hc hQ))
    rhCompare_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inr (Or.inr (h.rhCompare_ok _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ))
    rhIsRegular_ok := fun _ _ _ _ _ _ _ _ _ hm hr hQ =>
      Or.inr (Or.inr (h.rhIsRegular_ok _ _ _ _ _ _ _ _ _ hm hr hQ))
    psetContains_fail_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hpt h1 h2 hQ =>
      Or.inr (Or.inr (h.psetContains_fail_ok _ _ _ _ _ _ _ _ _ _ _ hm hpt h1 h2 hQ)) }

/-- **Zero-Mock `15/15` `TcDeltaLowerOpsCastH` + `5/5` `TcLowerDefEqDeltaPartCastH` (`SF-D5b`)**
directly on `SfAssemblyInvHExt` + zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks!)!
-/
theorem sfZeroAlg_tcLowerDefEqDeltaPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hcic : UnivTcFullCicCic.TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvHExt cfg Ψ) cfg.base.M
      (sfFullCompiledTcEnv Ψ)) :
    TcLowerDefEqDeltaPartCastH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.tc (SfAssemblyInvHExt cfg Ψ) (sfFullCompiledTcEnv Ψ) :=
  tcLowerDefEqDeltaPartCastH_of_lower hdm (tcLowerCicDeltaCastOpsH_of_cicInvH hcic)
    (sfZeroAlg_tcDeltaLowerOpsCastH_of_compiled cfg Ψ)

/-- Master certificate proving ALL **`25/25`** merged real-C0 algebraic targets across ALL FOUR
Wave-E3 algebraic tracks (`7` `AlgNatRec` + `11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel`) are:
1. literally members of `lkSfFullMod.fns`,
2. disjoint from all `102` cyclic `lkTcFullRecMod.fns`,
3. ALL `7 + 11 + 5 (+ mk_binding) + 2` `.Has`-discharged inside zero-shadowing
   `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks!), AND
4. backed by `SfZeroAlgStructExt` with exact `LkLctxPushBagSafeH H' S head head' fv`! -/
theorem sfZeroAlg_all25_certified {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    (∀ f ∈ sfAlgAll25TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    ((sfFullCompiledTcEnv Ψ).Has "lk_nat_succ" UnivAlgNatRecWpMpzAdd.lkNatSuccViewSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_expr_to_nat_val"
       UnivAlgNatRecWpNat.lkExprToNatValLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_nat_lit_to_ctor"
       UnivAlgNatRecWpNat.lkNatLitToCtorLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_reduce_nat_binop"
       UnivAlgNatRecWpNat.lkReduceNatBinopLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_get_rec_rule_for"
       TypeChecker.EngineWpState2.lkTcGetRecRuleForSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_constructor_app"
       (TypeChecker.EngineWpState2.lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_quot_name"
       TypeChecker.EngineWpState2.lkTcIsQuotNameSpec) ∧
    SfAlgExprUnifiedBundle (sfFullCompiledTcEnv Ψ) ∧
    ((sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_binding"
       (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_pi"
       (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_lambda"
       (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec)) ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_level_list_equiv"
      (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec) ∧
    SfZeroAlgStructExt cfg Ψ :=
  let hL := sfFullCompiledTcEnv_algLevel Ψ
  ⟨sfAlgAll25Targets_mem_lkSfFullMod, sfFullCompiledTcEnv_disjoint_fullRec,
   sfFullCompiledTcEnv_algNatRec Ψ, sfFullCompiledTcEnv_algExpr Ψ,
   sfFullCompiledTcEnv_algLctx Ψ, hL.1, hL.2, sfZeroAlg_structExt_of_fullEnv cfg Ψ⟩

/-- Summary certificate proving ALL `23/23` merged real-C0 NatRec/Expr/LocalCtx targets are:
1. literally members of `lkSfFullMod.fns`,
2. disjoint from all `102` cyclic `lkTcFullRecMod.fns`,
3. ALL `7 + 11 + 5 (+ mk_binding)` `.Has`-discharged inside zero-shadowing
   `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks!), AND
4. backed by `SfZeroAlgStructExt` with exact `LkLctxPushBagSafeH H' S head head' fv`! -/
theorem sfZeroAlg_all23_certified {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    (∀ f ∈ sfAlgAll23TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    ((sfFullCompiledTcEnv Ψ).Has "lk_nat_succ" UnivAlgNatRecWpMpzAdd.lkNatSuccViewSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_expr_to_nat_val"
       UnivAlgNatRecWpNat.lkExprToNatValLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_nat_lit_to_ctor"
       UnivAlgNatRecWpNat.lkNatLitToCtorLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_reduce_nat_binop"
       UnivAlgNatRecWpNat.lkReduceNatBinopLiveSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_get_rec_rule_for"
       TypeChecker.EngineWpState2.lkTcGetRecRuleForSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_constructor_app"
       (TypeChecker.EngineWpState2.lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_quot_name"
       TypeChecker.EngineWpState2.lkTcIsQuotNameSpec) ∧
    SfAlgExprUnifiedBundle (sfFullCompiledTcEnv Ψ) ∧
    ((sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_binding"
       (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_pi"
       (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_lambda"
       (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec)) ∧
    SfZeroAlgStructExt cfg Ψ :=
  ⟨sfAlgAllTargets_mem_lkSfFullMod, sfFullCompiledTcEnv_disjoint_fullRec,
   sfFullCompiledTcEnv_algNatRec Ψ, sfFullCompiledTcEnv_algExpr Ψ,
   sfFullCompiledTcEnv_algLctx Ψ, sfZeroAlg_structExt_of_fullEnv cfg Ψ⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLctxPushGeom_to_scopeExtPosH_S
#assert_std3 lkLctxPushGeom_to_pushBagSafeH
#assert_std3 obstruct_lctxScopeExtPosH_fv_union
#assert_std3 obstruct_lctxScopeExtPosH_fv_union_vs_pushBagSafe
#assert_std3 SfAssemblyLctxCoreH
#assert_std3 SfAssemblyLctxInvH.to_lctxCore
#assert_std3 SfAssemblyLctxCoreH.to_core
#assert_std3 sfZeroAlg_validateFvars_ok
#assert_std3 sfZeroAlg_validateFvars_u64Vec_ok
#assert_std3 sfZeroAlg_mkCdeclFresh_ok
#assert_std3 sfZeroAlg_mkCdeclFresh_discharges_structAlgExt_post
#assert_std3 sfZeroAlg_mkLdeclFresh_ok
#assert_std3 sfZeroAlg_mkPiLam_fast_ok
#assert_std3 sfZeroAlg_mkPiLet_fast_ok
#assert_std3 sfZeroAlg_lctxMkLambda_fast_ok
#assert_std3 sfZeroAlg_lctxMkLambda_gen_wp
#assert_std3 SfZeroAlgStructExt
#assert_std3 sfZeroAlg_structExt_of_fullEnv
#assert_std3 sfZeroAlg_levelEquiv_ok
#assert_std3 sfZeroAlg_levelListEquiv_ok
#assert_std3 sfZeroAlg_tcDeltaLowerOpsCastH_of_compiled
#assert_std3 sfZeroAlg_tcLowerDefEqDeltaPart_of_compiled
#assert_std3 sfZeroAlg_all25_certified
#assert_std3 sfZeroAlg_all23_certified

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
