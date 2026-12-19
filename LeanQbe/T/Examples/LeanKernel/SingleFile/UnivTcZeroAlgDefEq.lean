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

1. **Critical Audit Fact 1 (`SF-E3-AlgLctx-Aud`) — Exact `LkLctxScopeExtPosH` Boundary**:
   - `lkLctxPushGeom_to_scopeExtPosH_S`: proves **`LkLctxScopeExtPosH H' S cur cur'`** (scoped to
     pre-call `S`) + `BorrowStepH` + `FreshOwnedH` + `LctxPushOwnedC` directly from real-C0
     `LkLctxPushGeom` under `LkAllStuck H`!
   - `obstruct_lctxScopeExtPosH_fv_union` (**`0` hypotheses!**): constructs a concrete finite
     `LkLctxPushGeom` satisfying `LkAllStuck H`, `LiveFootprint H S`, AND
     `LkLctxScopeExtPosH H' S cur cur'`, and proves **`¬ LkLctxScopeExtPosH H' (HeapReach H' (fun p
     => S p ∨ p = fv)) cur cur'`** (because `fv` (`rc = 1`) and `dp` (`rc = 1`, inside `cur'`)
     share `fidp` (`rc = 2`), so dropping `[fv, cur']` frees `fidp ∈ HeapReach H' (S ∪ {fv})`!).
2. **All `5/5` `AlgLctx` Real-C0 Discharges on `SfAssemblyLctxCoreH` (`0` `Γrem`!)**:
   - Target 19/25: `sfZeroAlg_validateFvars_ok` & `sfZeroAlg_validateFvars_u64Vec_ok`.
   - Target 20/25: `sfZeroAlg_mkCdeclFresh_ok` (yielding `LkLctxPushGeom`, `LkLctxScopeExtPosH H'
     S`, `BorrowStepH`, `FreshOwnedH`, `LctxPushOwnedC`).
   - Target 21/25: `sfZeroAlg_mkLdeclFresh_ok` (exact let-decl mirror).
   - Target 22/25: `sfZeroAlg_mkPiLam_fast_ok` / `sfZeroAlg_mkPiLet_fast_ok` (`0` extra callee
     hyps on `LkExprBindFastOk`, Audit Fact 4).
   - Target 23/25: `sfZeroAlg_lctxMkLambda_fast_ok` (`0` extra callee hyps on `LkExprBindFastOk`) +
     `sfZeroAlg_lctxMkLambda_gen_wp` (parameterized by `LkAlgExprBindCallees`, Audit Fact 4).
3. **Exact Real-C0 `SfZeroAlgStructExt` Boundary, `2/2` `AlgLevel` + `15/15` `DefEqDelta`, &
   Complete `25/25` Master Certificate**:
   - `SfZeroAlgStructExt` & `sfZeroAlg_structExt_of_fullEnv`: cleanly distinguishes the exact
     real-C0 `LkLctxScopeExtPosH H' S` contract from `SF-E1`'s over-wide `HeapReach H' (S ∪ {fv})`
     scope.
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
theorem obstruct_lctxScopeExtPosH_fv_union :
    ∃ (H H' : LkHeapMap) (S : BitVec 64 → Prop) (cur cur' dp fv fidp ngPfx : BitVec 64),
      LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkAllStuck H ∧ LiveFootprint H S ∧ S cur ∧
      LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧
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
  refine ⟨H, H', S, cur, cur', dp, fv, fidp, ngPfx, hwfH, hndH, hStuckH, hfpS, rfl, hwfH', hndH',
    hGeom, hPosS, fun hOver => ?_⟩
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
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), yielding **`LkLctxPushGeom`**, **`LkLctxScopeExtPosH H' S`**
(Audit Fact 1!), `BorrowStepH`, `FreshOwnedH`, `LctxPushOwnedC`, AND updated `SfAssemblyLctxCoreH`!
-/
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
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ FreshOwnedH H H' S fv ∧
        LctxPushOwnedC H H' S head fv head' ∧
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
    fun fv H' m' hle hOom hOk => hQ fv H' m' hle
      (fun h0 => let ⟨ng', hng', hInv'⟩ := hOom h0; ⟨ng', hng', hInv', fun _ h => by cases h⟩)
      fun hfv0 => ?_
  obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, hG, hNgPfx, hInv', hCH, hCD, hIdx,
    hFid, hBn', hD', hFv', hFr, hAvoid, _⟩ := hOk hfv0
  obtain ⟨hBor, hSc, hPos, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExtPosH_S hndH hInv'.to_heapWf
    hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  exact ⟨head, head', dp, idxp, fidp, ngPfx, idx, hG, hBor, hSc, hPos, hFrFv, hPush,
    ⟨hInv', fun _ h => by cases h⟩, hCH, hCD, hIdx, hFid, hBn', hD', hFv', hFr, hAvoid⟩

/-- **Target 21/25 (`lk_lctx_mk_ldecl_fresh`):** real compiled C0 discharge directly in
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), yielding **`LkLctxPushGeom`**, **`LkLctxScopeExtPosH H' S`**
(Audit Fact 1!), `BorrowStepH`, `FreshOwnedH`, `LctxPushOwnedC`, AND updated `SfAssemblyLctxCoreH`!
-/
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
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ FreshOwnedH H H' S fv ∧
        LctxPushOwnedC H H' S head fv head' ∧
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
  obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, hG, hNgPfx, hInv', hCH, hCD, hIdx,
    hFid, hLn', hTy', hVal', hFv', hFr, hAvoid, _⟩ := hOk hfv0
  obtain ⟨hBor, hSc, hPos, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExtPosH_S hndH hInv'.to_heapWf
    hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  exact ⟨head, head', dp, idxp, fidp, ngPfx, idx, hG, hBor, hSc, hPos, hFrFv, hPush,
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

/-- **Exact Real-C0 `SfZeroAlgStructExt` Boundary (Audit Fact 1!):**
Refinement of `SF-E1`'s `SfAssemblyStructAlgExt.mkCdeclFresh_ok` replacing the provably-false
over-wide scope `LkLctxScopeExtPosH H' (HeapReach H' (S ∪ {fv})) cur cur'`
(`obstruct_lctxScopeExtPosH_fv_union`) with the exact provable real-C0 scope
**`LkLctxScopeExtPosH H' S cur cur'`** + `LkLctxPushGeom` + `LctxPushOwnedC`, discharged directly
from `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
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
    (∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp fidp ngPfx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        LkLctxScopeExtPosH H' S head head' ∧ FreshOwnedH H H' S fv ∧
        LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyLctxCoreH cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
          ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) A') lps k m') →
      Q (fv, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct real-C0 construction of `SfZeroAlgStructExt cfg Ψ` on zero-shadowing
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, exact `LkLctxScopeExtPosH H' S`!). -/
theorem sfZeroAlg_structExt_of_fullEnv {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfZeroAlgStructExt cfg Ψ where
  mkCdeclFresh_realC0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMeta hst24 hm hStuck hfpS
      hShead hbn hd hbi hlc hcoh htr hBu hAT hQ =>
    sfZeroAlg_mkCdeclFresh_ok hMeta hst24 hm hStuck hfpS hShead hbn hd hbi hlc hcoh htr hBu hAT
      fun fv H' m' hle hOom hOk => hQ fv H' m' hle hOom fun hfv0 =>
        let ⟨head, head', dp, _, fidp, ngPfx, _, hG, hBor, hSc, hPos, hFrFv, hPush,
          ⟨hInv', _⟩, _⟩ := hOk hfv0
        ⟨head, head', dp, fidp, ngPfx, hG, hBor, hSc, hPos, hFrFv, hPush,
          ⟨hInv', fun _ h => by cases h⟩⟩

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
4. backed by `SfZeroAlgStructExt` with exact `LkLctxScopeExtPosH H' S`! -/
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
4. backed by `SfZeroAlgStructExt` with exact `LkLctxScopeExtPosH H' S`! -/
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
#assert_std3 obstruct_lctxScopeExtPosH_fv_union
#assert_std3 SfAssemblyLctxCoreH
#assert_std3 SfAssemblyLctxInvH.to_lctxCore
#assert_std3 SfAssemblyLctxCoreH.to_core
#assert_std3 sfZeroAlg_validateFvars_ok
#assert_std3 sfZeroAlg_validateFvars_u64Vec_ok
#assert_std3 sfZeroAlg_mkCdeclFresh_ok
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
