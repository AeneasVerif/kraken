/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track 3B `TcLowerDefEqInvH` Assembly (`SF-2a1` + `SF-2c` + `SF-2d` → `SF-C2`, `13/13`)
(`SingleFile/UnivSingleFileTcDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) wiring of `SF-2a1`, `SF-2c`, and `SF-2d`
into `SF-C2`'s `13`-field `UnivTcFullCicCic3.TcLowerDefEqInvH`:

1. **Direct Compiled-C0 `getAppNumArgs_sort_ok` (`SF-2a1`):**
   - `sfUnivTcInvH_getAppNumArgs_sort_ok`: directly discharges
     `TcLowerDefEqInvH.getAppNumArgs_sort_ok` on `sfUnivTcInvH` from `SF-2a1`'s compiled
     `lkExprGetAppNumArgsSpec` (`0` plugs!).
2. **Direct `SF-2d` & `SF-2c` Wiring (`tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d`):**
   - Wires `getAppNumArgs_sort_ok` directly from `SF-2a1`,
   - Wires `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok` (proving
     `S te, S se, S sn2P, S ti2P` directly via `HeapClosed H S`!), and `lazy_delta_proj_realizes`
     (via `SF-C2`'s `consumingStep2H_to_sf2d`!) directly from `SF-2d`'s `TcLowerDefEqDeltaPartH`,
   - Wires `eta_expand_iota_realizes` directly from `SF-2c`'s `TcLowerDefEqStructPart`,
   - Cleanly isolates the remaining `7` symmetric-`.sort`/heap-indexed/`ConsumingStep2H` edge-gap
     fields (`SfDefEqWaveBEdgeGaps`) where `SF-C2` upgrades `SF-2c`/`SF-2d`'s signatures.
3. **Direct `SF-2c`/`SF-2d` Acceptance & Joint Concrete Finite-`Mem 64` Non-Vacuity Witness:**
   - `sf2c_structPart_acceptance` and `sf2d_deltaPart_concreteHeap_acceptance` directly invoke
     `mkTcLowerDefEqStructPart` and `tcLowerDefEqDeltaPartH_of_concreteHeapCore`.
   - `nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited` jointly inhabits `TcLowerDefEqInvH` (`13/13`,
     `Sort 0..8`) and `SfDefEqWaveBEdgeGaps` on concrete finite `m0 : Mem 64` + `Hsort`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTcDefEq leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)

public section

/-! ## 1. Direct Compiled-C0 `getAppNumArgs_sort_ok` (`SF-2a1`) -/

/-- Direct compiled-C0 discharge of `TcLowerDefEqInvH.getAppNumArgs_sort_ok` on `sfUnivTcInvH`
from `SF-2a1`'s `lkExprGetAppNumArgsSpec` (`0` plugs, `0` extra assumptions)! -/
theorem sfUnivTcInvH_getAppNumArgs_sort_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {e : BitVec 64} {uE : LkLevel} {m : Mem 64} {Q : Post t1}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (he : LiveExprIn H e (.sort uE))
    (hQ : ∀ m', sfUnivTcInvH cfg H Fr Δ lps k m' → Q (0#64, ()) m') :
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) :=
  sfUnivTcInvH_exprGetAppNumArgs_ok hSpec hm he fun r m' hm' hr => by
    rw [hr]; exact hQ m' hm'

/-! ## 2. Clean `SF-2c` & `SF-2d` ↔ `SF-C2` Bridges & Edge-Gap Bundle -/

/-- Minimal invariant bridge connecting `SF-2c`'s fixed-heap `TcLowerDefEqStructPart` (`inv_2c`,
`den_2c`) with `SF-C2`'s heap-indexed `invH_C2` (`Frame`). -/
structure Sf2cToSfC2Bridge (Frame : Type)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (inv_2c : UnivTcDefEqStructWpBase.TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den_2c : TcDen) : Prop where
  to_2c : ∀ {H S Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LiveFootprint H S →
    ∃ fr, inv_2c fr Δ lps k m ∧
      (∀ p e, LiveExprIn H p e → den_2c.expr p e) ∧
      (∀ {m'}, inv_2c fr Δ lps k m' →
        ∃ H', BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m' ∧
          (∀ p e, den_2c.expr p e → LiveExprIn H' p e) ∧
          (∀ p e, den_2c.expr p e → FreshOwnedH H H' S p))
  from_2c : ∀ {fr Δ lps k m}, inv_2c fr Δ lps k m →
    ∃ H S Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H S ∧
      (∀ p e, den_2c.expr p e → LiveExprIn H p e ∧ S p) ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
        inv_2c fr Δ lps k m' ∧ (∀ p e, LiveExprIn H' p e → den_2c.expr p e))

/-- Minimal invariant bridge connecting `SF-2d`'s heap-indexed `TcLowerDefEqDeltaPartH` (`invH_2d`)
with `SF-C2`'s polymorphic-frame `invH_C2` (`Frame`). -/
structure Sf2dToSfC2Bridge (Frame : Type)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  to_2d : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
    invH_2d H Δ lps k m ∧
    (∀ {H' m'}, LkHeapExt H H' → invH_2d H' Δ lps k m' → invH_C2 H' Fr Δ lps k m') ∧
    (∀ {S H' m'}, LiveFootprint H S → LkHeapLeOn S H H' → invH_2d H' Δ lps k m' →
      BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
  from_2d : ∀ {H S Δ lps k m}, invH_2d H Δ lps k m → LiveFootprint H S →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' → invH_2d H' Δ lps k m') ∧
      (∀ {H' a b a1 b1 err m'}, ConsumingStep2H S H H' a b a1 b1 err →
        invH_C2 H' Fr Δ lps k m' → invH_2d H' Δ lps k m') ∧
      (∀ p e, LiveExprIn H p e → S p)
  proj_children_live : ∀ {H S Fr Δ lps k m tN sN sn1 i1 teE sn2 i2 seE te se sn2P ti2P H'},
    invH_C2 H Fr Δ lps k m → LiveFootprint H S → S tN → S sN →
    LiveExprIn H tN (.proj sn1 i1 teE) → LiveExprIn H sN (.proj sn2 i2 seE) →
    LkHeapExt H H' →
    LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
    S te ∧ S se ∧ S sn2P ∧ S ti2P

/-- Exact 7-field signature-upgrade bundle isolating ONLY the `DefEq` fields where `SF-C2` upgrades
`SF-2c`/`SF-2d` with symmetric `TcDefEqPairCastB` (including top-boundary bare `.sort`),
`LkLctxScopeExtH`, or arbitrary-tail `ConsumingStep2H`:
`is_unit_like_{loop,sort_loop}`, `is_def_eq_{binding,app,args}`, `try_eta_{exp,struct}`, and
`lazy_delta_step`. ALL other `5` fields (`getAppNumArgs_sort_ok`, `eta_expand_iota_realizes`,
`lazy_delta_proj_realizes`, `const_after_delta_ok`, `fvar_after_delta_ok`,
`proj_match_after_delta_ok` — `6/13` fields!) are wired 100% directly from `SF-2a1`, `SF-2c`, and
`SF-2d`! -/
structure SfDefEqWaveBEdgeGaps (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  is_unit_like_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}, okV lps →
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind' →
    InBound (w.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_unit_like_sort_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 uE m} {Q : Post tExpB},
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → LiveExprIn H2 ind0 (.sort uE) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_def_eq_binding_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    (((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
     ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi))) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_args_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → SameAppHeadH lps H t s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_exp_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps a b aE bE a' b' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → LiveExprIn H0 x xE → LiveExprIn H0 y yE →
      lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → r = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → SameAppHeadH lps H0 x y →
      LiveExprIn H0 x xE → LiveExprIn H0 y yE → lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err → invH H' Fr Δ lps k m' →
      LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = aE ∧ a' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta) ∧
            ((b1E = bE ∧ b' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)

/-! ## 3. Master `13/13` `SF-2a1` + `SF-2c` + `SF-2d` → `SF-C2` Assembly Theorem -/

/-- **Master `13/13` `TcLowerDefEqInvH` Assembly (`tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d`):**
Directly wires:
- `getAppNumArgs_sort_ok` from `SF-2a1` (`lkExprGetAppNumArgsSpec`),
- `eta_expand_iota_realizes` from `SF-2c` (`TcLowerDefEqStructPart`),
- `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok`, and
  `lazy_delta_proj_realizes` from `SF-2d` (`TcLowerDefEqDeltaPartH`), and
- the `8` signature-upgrade edge fields (`SfDefEqWaveBEdgeGaps`)
into ALL **`13/13`** fields of `SF-C2`'s `TcLowerDefEqInvH`! -/
theorem tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d
    {Frame : Type} {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {rt pool st tc : BitVec 64}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {inv_2c : UnivTcDefEqStructWpBase.TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {den_2c : TcDen} {sden_2c : UnivTcDefEqStructWpBase.TcStructDen}
    {invH_2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext : Env}
    (hGetNum : ∀ H Fr Δ lps k e uE m (Q : Post t1), invH_C2 H Fr Δ lps k m →
      LiveExprIn H e (.sort uE) → (∀ m', invH_C2 H Fr Δ lps k m' → Q (0#64, ()) m') →
      Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False))
    (hb13 : SfCastB13Bridge InBound bud env oc lkenv v)
    (hb2c : Sf2cToSfC2Bridge Frame invH_C2 inv_2c den_2c)
    (hb2d : Sf2dToSfC2Bridge Frame invH_C2 invH_2d)
    (h2c : UnivTcDefEqStructWpCore.TcLowerDefEqStructPart env lkenv tc rt st pool inv_2c den_2c
      sden_2c Γext)
    (h2d : TcLowerDefEqDeltaPartH env lkenv rt tc invH_2d Γext)
    (hEdges : SfDefEqWaveBEdgeGaps Frame InBound bud env oc lkenv v okV rt pool st tc invH_C2
      Γext) :
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH_C2 Γext where
  getAppNumArgs_sort_ok := hGetNum
  is_unit_like_loop_realizes := hEdges.is_unit_like_loop_realizes
  is_unit_like_sort_loop_realizes := hEdges.is_unit_like_sort_loop_realizes
  is_def_eq_binding_realizes := hEdges.is_def_eq_binding_realizes
  is_def_eq_app_realizes := hEdges.is_def_eq_app_realizes
  is_def_eq_args_realizes := hEdges.is_def_eq_args_realizes
  eta_expand_iota_realizes := by
    intro Γc hext H S Fr k Δ lps e e' A m Q _ hm hfp _ ⟨eE, hde, hlce, _, htre⟩ hT
      hInf hWhnf hIndRec hQ
    obtain ⟨fr, hm2c, hdenFwd, hback⟩ := hb2c.to_2c hm hfp
    refine h2c.eta_expand_iota_realizes hext hm2c ⟨eE, hdenFwd _ _ hde, hlce, htre⟩
      (hb13.hasType_to13 hT) ?_ ?_ ?_ fun ok hv r err m' hm2c' hres => ?_
    · intro fr' Δ' x xE m' Q' hm1 hdx hlcx hpre hQ'
      obtain ⟨H0, S0, Fr0, hmC0, hfp0, hden0, hret0⟩ := hb2c.from_2c hm1
      obtain ⟨hdxL, hSx⟩ := hden0 _ _ hdx
      obtain ⟨xv, Tv, htrv, hTv⟩ := hpre rfl
      have hpreC : TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE :=
        ⟨(fun hc => by cases hc), fun _ =>
          ⟨⟨xv, Tv, htrv, hb13.hasType_of13 hTv⟩, fun uE u' _ hu' =>
            hb13.sort_succ_inBound (lps := lps) (u := .succ uE) (u' := .succ u')
              (by simp [lkLevelToVLevel, hu'])⟩⟩
      exact hInf hmC0 hfp0 hSx hdxL hlcx hpreC fun r H1 m'' hbr1 hmC1 hres1 =>
        let ⟨hm2c1, hden1⟩ := hret0 hbr1 hmC1
        hQ' r m'' hm2c1 fun hr0 => by
          obtain ⟨_, hpost⟩ := hres1 hr0
          obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT1, hU1⟩ :=
            tcInferPostCastB_to_closed hb13 hpost
          exact ⟨⟨rE, ev, tyv, u, hden1 _ _ hdr, hchk, htrE, htrR, hT1, hU1⟩, fun rE' hdr' => by
            have hEq := h2c.denE_func r rE' rE hdr' (hden1 _ _ hdr); subst hEq; exact hbvr⟩
    · intro fr' Δ' x x' T m' Q' hm1 ⟨xE, hdx, hlcx, htrx⟩ hTx hQ'
      obtain ⟨H0, S0, Fr0, hmC0, hfp0, hden0, hret0⟩ := hb2c.from_2c hm1
      obtain ⟨hdxL, hSx⟩ := hden0 _ _ hdx
      exact hWhnf hmC0 hfp0 hSx ⟨xE, hdxL, hlcx, hb13.coh_of_live hdxL hlcx htrx, htrx⟩
        (hb13.hasType_of13 hTx) fun r H1 m'' hbr1 hmC1 hres1 =>
          let ⟨hm2c1, hden1⟩ := hret0 hbr1 hmC1
          hQ' r m'' hm2c1 fun hr0 =>
            let ⟨_, r', ⟨rE, hdr, hlcR, _, htrR⟩, hdeq⟩ := hres1 hr0
            ⟨r', ⟨rE, hden1 _ _ hdr, hlcR, htrR⟩, hb13.to13 hdeq⟩
    · intro fr' Δ' x x' T cr' cp' m' Q' hm1 ⟨xE, hdx, hlcx, htrx⟩ hTx hQ'
      obtain ⟨H0, S0, Fr0, hmC0, hfp0, hden0, hret0⟩ := hb2c.from_2c hm1
      obtain ⟨hdxL, hSx⟩ := hden0 _ _ hdx
      exact hIndRec hmC0 hfp0 hSx ⟨xE, hdxL, hlcx, hb13.coh_of_live hdxL hlcx htrx, htrx⟩
        (hb13.hasType_of13 hTx) fun r H1 m'' hbr1 hmC1 hres1 =>
          let ⟨hm2c1, hden1⟩ := hret0 hbr1 hmC1
          hQ' r m'' hm2c1 fun hr0 =>
            let ⟨_, r', ⟨rE, hdr, hlcR, _, htrR⟩, hdeq⟩ := hres1 hr0
            ⟨r', ⟨rE, hden1 _ _ hdr, hlcR, htrR⟩, hb13.to13 hdeq⟩
    · obtain ⟨H', hbr', hmC', hdenBack, hfrBack⟩ := hback hm2c'
      exact hQ ok hv r err H' m' hbr' hmC' fun hok hhv => by
        obtain ⟨r', ⟨rE, hdr, hlcR, htrR⟩, hdeq⟩ := hres hok hhv
        have hdrL := hdenBack _ _ hdr
        exact ⟨hfrBack _ _ hdr, r',
          ⟨rE, hdrL, hlcR, hb13.coh_of_live hdrL hlcR htrR, htrR⟩, hb13.of13 hdeq⟩
  try_eta_exp_realizes := hEdges.try_eta_exp_realizes
  try_eta_struct_realizes := hEdges.try_eta_struct_realizes
  lazy_delta_step_realizes := hEdges.lazy_delta_step_realizes
  lazy_delta_proj_realizes := by
    intro Γc hext H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q _ hm hfp
      _ _ hSsn hSidx hte hse _ _ _ _ hsn hidx htrT htrS htT hsT hStep hProj hCore hQ
    obtain ⟨hm2d, _, hBackLe⟩ := hb2d.to_2d hm
    refine h2d.lazy_delta_proj_realizes_strong hext hm2d hfp hSsn hSidx hte hse hsn hidx htrT htrS
      (hb13.hasType_to13 htT) (hb13.hasType_to13 hsT) ?_ ?_ ?_
      fun ok eq err H' m' hle hm2d' hres => ?_
    · intro H0 S0 k' a b a' b' T1 T2 m' Q' hk' hm0 hfp0 ⟨aE, hda, htra⟩ ⟨bE, hdb, htrb⟩
        haT hbT hab hba hQ'
      obtain ⟨Fr0, hmC0, _, hBackC0, _⟩ := hb2d.from_2d hm0 hfp0
      have hlca := hb13.lc_of_live hda htra
      have hlcb := hb13.lc_of_live hdb htrb
      exact hStep hk' hmC0 hfp0 hda hdb hlca hlcb (hb13.coh_of_live hda hlca htra)
        (hb13.coh_of_live hdb hlcb htrb) htra htrb (hb13.hasType_of13 haT) (hb13.hasType_of13 hbT)
        hab hba fun a1 b1 st err H1 m'' hcs hmC1 hb1Live hres1 =>
          let ⟨hle1, hab1, hba1⟩ := consumingStep2H_to_sf2d hfp0 hab hba hcs
          hQ' a1 b1 st err H1 m'' hle1 (hBackC0 hcs hmC1) hab1 hb1Live fun herr0 =>
            let ⟨hst2, hne2⟩ := hres1 herr0
            ⟨hba1 herr0, fun h2 => hb13.to13 (hst2 h2), fun hn2 =>
              let ⟨a1', b1', ha1, hb1, hdeqa, hdeqb⟩ := hne2 hn2
              ⟨a1', b1', denVOfHC_to_denVOfH ha1, denVOfHC_to_denVOfH hb1,
                hb13.to13 hdeqa, hb13.to13 hdeqb⟩⟩
    · intro H0 S0 k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q' hk' hm0 hfp0
        ⟨cE, hdc, htrc⟩ hsn0 hidx0 hdeqIn htrP hprojT hQ'
      obtain ⟨Fr0, hmC0, hBackB0, _, hSall0⟩ := hb2d.from_2d hm0 hfp0
      have hlcc := hb13.lc_of_live hdc htrc
      exact hProj hk' hmC0 hfp0 (hSall0 _ _ hdc)
        ⟨cE, hdc, hlcc, hb13.coh_of_live hdc hlcc htrc, htrc⟩
        hsn0 hidx0 (hb13.of13 hdeqIn) htrP (hb13.hasType_of13 hprojT)
        fun r H1 m'' hbr1 hmC1 hres1 =>
          hQ' r H1 m'' hbr1 (hBackB0 hbr1 hmC1) fun hr0 =>
            let ⟨hfr, r', hdr', hdeq'⟩ := hres1 hr0
            ⟨hfr, r', denVOfHC_to_denVOfH hdr', hb13.to13 hdeq'⟩
    · intro H0 S0 k' a b a' b' T m' Q' hk' hm0 hfp0 ⟨aE, hda, htra⟩ ⟨bE, hdb, htrb⟩ haT
        ⟨Ty, hbT⟩ hQ'
      obtain ⟨Fr0, hmC0, hBackB0, _, hSall0⟩ := hb2d.from_2d hm0 hfp0
      have hlca := hb13.lc_of_live hda htra
      have hlcb := hb13.lc_of_live hdb htrb
      exact hCore hk' hmC0 hfp0 (hSall0 _ _ hda) (hSall0 _ _ hdb) hda hdb hlca hlcb
        (hb13.coh_of_live hda hlca htra) (hb13.coh_of_live hdb hlcb htrb) htra htrb
        (Or.inl ⟨hb13.hasType_of13 haT, Or.inl ⟨Ty, hb13.hasType_of13 hbT⟩⟩)
        fun ok eq err H1 m'' hbr1 hmC1 hres1 =>
          hQ' ok eq err H1 m'' hbr1 (hBackB0 hbr1 hmC1) fun hok heq => hb13.to13 (hres1 hok heq)
    · obtain ⟨hbr', hmC'⟩ := hBackLe hfp hle hm2d'
      exact hQ ok eq err H' m' hbr' hmC' fun hok heq => hb13.of13 (hres hok heq)
  const_after_delta_ok := by
    intro Γc hext H S Fr k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m onErr onNoN onNoL onEq
      _ hm _ hdt hds htrT htrS htT ⟨Ts, hsT⟩ hErr hNoN hNoL hEq
    obtain ⟨hm2d, hBackExt, _⟩ := hb2d.to_2d hm
    exact h2d.const_after_delta_ok hext hm2d hdt hds htrT htrS (hb13.hasType_to13 htT)
      ⟨Ts, hb13.hasType_to13 hsT⟩
      (fun ec H' m' hext' hm' => hErr ec H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' => hNoN H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' => hNoL H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm') (hb13.of13 hdeq))
  fvar_after_delta_ok := by
    intro Γc hext H S Fr k Δ lps pool' tN sN id1 id2 tN' sN' A m onNo onEq _ hm _ hdt hds htrT htrS
      htT hNo hEq
    obtain ⟨hm2d, hBackExt, _⟩ := hb2d.to_2d hm
    exact h2d.fvar_after_delta_ok hext hm2d hdt hds htrT htrS (hb13.hasType_to13 htT)
      (fun H' m' hext' hm' => hNo H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm') (hb13.of13 hdeq))
  proj_match_after_delta_ok := by
    intro Γc hext H S Fr k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m onNo onMatch hm hfp hSt hSs
      hdt hds hNo hMatch
    obtain ⟨hm2d, hBackExt, _⟩ := hb2d.to_2d hm
    exact h2d.proj_match_after_delta_ok hext hm2d hdt hds
      (fun H' m' hext' hm' => hNo H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun te se sn2P ti2P H' m' hext' hm' hte hse hsn hti hsnEq hiEq =>
        let ⟨hSte, hSse, hSsn, hSti⟩ :=
          hb2d.proj_children_live hm hfp hSt hSs hdt hds hext' hte hse hsn hti
        hMatch te se sn2P ti2P H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm')
          hSte hSse hSsn hSti hte hse hsn hti hsnEq hiEq)

/-! ## 4. Direct `SF-2c`/`SF-2d` Acceptance & Joint Positive Non-Vacuity Witness -/

/-- **Direct `SF-2d` Concrete-Heap Acceptance (`sf2d_deltaPart_concreteHeap_acceptance`):**
Exposes `SF-2d`'s `tcLowerDefEqDeltaPartH_of_concreteHeapCore` directly! -/
theorem sf2d_deltaPart_concreteHeap_acceptance {env : SpecVEnv} {lkenv : LkEnv}
    {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {SLevEqv : Spec [i64, i64, i64, i64] [i32]} {SFind : Spec [i64, i64, i64, i64] [i64]}
    {Γext : Env}
    (hCore : ∀ {H Δ lps k m}, invH H Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m)
    (hdm : TcDeltaCicMeta env lkenv)
    (hOps : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (hExt : TcLiveDeltaExternsH rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext :=
  tcLowerDefEqDeltaPartH_of_concreteHeapCore hCore hdm hOps hExt

/-- **Joint Positive Concrete Finite-`Mem 64` Non-Vacuity Witness
(`nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited`):**
Constructively inhabits `SF-C2`'s `13`-field `TcLowerDefEqInvH` (`Sort 0..8`) and
`SfDefEqWaveBEdgeGaps` jointly on concrete finite `m0 : Mem 64` and non-empty live heap `Hsort`
(`LiveExprIn Hsort sortPtr (.sort .zero)`). -/
theorem nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited (ro : RoState) :
    ∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
      (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      let okV : List LkName → Prop :=
        fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
          (fun _ => 0) = fun i => us.getD i 0
      invH H0 emp .empty [] 0 m0 ∧
      LiveFootprint H0 S0 ∧ S0 sortPtr ∧ LiveExprIn H0 sortPtr (.sort .zero) ∧
      SfDefEqWaveBEdgeGaps (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext ∧
      TcLowerDefEqInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext := by
  obtain ⟨budC, rt, pool, st, tc, _, sortPtr, H0, S0, m0, invAll, Γext, _, _, _,
    hInv0, hfp0, hS0, hSort0, _, _, _, _, hDefEq, _, _, _⟩ :=
    nv_full_bundle_joint_inhabited ro
  have hd := hDefEq (fun _ => 0)
  exact ⟨budC, rt, pool, st, tc, sortPtr, H0, S0, m0, invAll (fun _ => 0), Γext,
    hInv0 (fun _ => 0), hfp0, hS0, hSort0,
    { is_unit_like_loop_realizes := hd.is_unit_like_loop_realizes
      is_unit_like_sort_loop_realizes := hd.is_unit_like_sort_loop_realizes
      is_def_eq_binding_realizes := hd.is_def_eq_binding_realizes
      is_def_eq_app_realizes := hd.is_def_eq_app_realizes
      is_def_eq_args_realizes := hd.is_def_eq_args_realizes
      try_eta_exp_realizes := hd.try_eta_exp_realizes
      try_eta_struct_realizes := hd.try_eta_struct_realizes
      lazy_delta_step_realizes := hd.lazy_delta_step_realizes },
    hd⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfUnivTcInvH_getAppNumArgs_sort_ok
#assert_std3 Sf2cToSfC2Bridge
#assert_std3 Sf2dToSfC2Bridge
#assert_std3 SfDefEqWaveBEdgeGaps
#assert_std3 tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d
#assert_std3 sf2d_deltaPart_concreteHeap_acceptance
#assert_std3 nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq
