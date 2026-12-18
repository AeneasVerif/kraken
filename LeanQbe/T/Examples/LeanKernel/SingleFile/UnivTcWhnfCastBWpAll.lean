/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpNv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Complete `13/13` 19-Rule `IsDefEqCastB` Whnf/Nat/Recursor Bundle, Compiled C0 Bridge,
Obstructions, & `Sort 0..8` Positive Non-Vacuity (`SingleFile/UnivTcWhnfCastBWpAll`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) top-level Wave-D (`SF-D4b`) module
assembling ALL `13/13` non-`Infer` Whnf/Nat/Proj/Recursor/Quot deep-WP proofs directly over
`SF-C2`'s 19-rule `IsDefEqCastB` + `TcCastMeta` + `LkExprLevelsBound` (`Sort 0..8`, `0`
`OmegaInaccessible`) + polymorphic `Frame` (`BorrowStepH` / `FreshOwnedH`):

1. **Complete `13`-Field Bundle & Exact `SF-C2` `TcLowerDeepInvH` Wiring**:
   - `TcLowerDeepWhnfCastBPartH`: all `13/13` fields (`10/13` verbatim `TcLowerDeepInvH`,
     beta-safe Field 7 `TcCalleeWhnfCoreBetaSafeH` with **0** `BetaOneSoundCastB`, and
     `Sort 0..8`-unconditional `sortSafe` Fields 11 & 12 with **0** `hSortBound`).
   - `tcLowerDeepWhnfCastBPartH_of_lower`: proves all `13/13` fields from `TcCastMeta` +
     `WhnfRecCicRulesCastB` + `WhnfCastBLowerExtH` (**0** `BetaOneSoundCastB`!).
   - `TcLowerDeepInferCastBPartH` & `tcLowerDeepInvH_of_infer_and_whnfCastB` (+ `_unbounded`):
     directly produces `UnivTcFullCicCic2.TcLowerDeepInvH` at `Sort 0..8` with **0** `hSortBound`
     and **0** `hRet012` (plugging `to_cnstr_when_{K,structure}_castB_sortSafe_wp` directly into
     Fields 11–12 after `SF-E0` upgraded `TcLowerDeepInvH`!).
2. **Concrete Compiled-C0 Instantiation on `TcConcreteCastInvH`**:
   - Reuses `38/40` real compiled C0 specs from `UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs`
     unconditionally on `TcConcreteCastInvH` (`LkRcAcc` + `LkTwoZoneExtInv` + `lkWhnfCacheMem`),
     explicitly isolating the 2 RC-ownership externs (`TcConcreteRcBridge`) and 21 algebraic
     externs (`WhnfCastBAlgExt`) awaiting `SF-D3`'s `R`-indexed internal-root footprint protection
     (`R_loc ∪ cfg.R_env ⊆ S`).
3. **Wave-E Root-Cause Closures & Remaining Boundary Theorems**:
   - `betaOneSoundCastB_of_wfStd3CastB_piDom` & `betaOneSoundCastB_empty_of_piDom`: derive
     `BetaOneSoundCastB` cleanly from `WFStd3CastB` + `DefEqsLamInvCastB` + `PiDomEqCastB`
     (**0** `type_uniq`, **0** strong `lam_inv`!), replacing `obstruct_betaOneSoundCastB_unsat`
     after tightening `IsDefEqCastB.proj_coherence_prop` to `I.mkRec` projections!
   - `obstruct_lam_inv_quot_sort8`: candid `Sort 8` boundary theorem showing `vQuotLiftDefEq` at
     `u = 8` in `Sort 0..8` yields `.lam (.sort 8) ...` whose domain `.sort 8` is untypable in
     `k ≤ 8` (documenting why global `lam_inv` on `Sort 0..8` with `Quot` requires `u + 1 ≤ 8`).
   - `freshOwnedH_inc_rc3_closed`, `freshOwnedH_stuck_leaf_closed`, & `nv_inc_triple_sort0_closed`:
     constructive positive proofs via `UnivTcDefEqDeltaWpRc.freshOwnedH_of_incAtN_{rc,stuck}` +
     `lkHandlesSafe_replicate_of_rcGt` closing the former `obstruct_freshOwnedH_inc_rc3`,
     `obstruct_concreteRcBridge_unsat`, and `SF-D4a`'s `freshOwnedH_existing_heap_obj_obstruction`!
   - `obstruct_internalRoot_drop_emptyS`: proves independently of `LkDecStep` that `S := False`
     allows dropping an `rc = 1` internal root (`lparams`/`lctx.head`), necessitating `SF-D3`'s
     `R`-indexed `invH` (`R_loc ∪ cfg.R_env ⊆ S`).
4. **Constructive Zero-Hypothesis `Sort 0..8` (`0` `OmegaInaccessible`) Non-Vacuity Witnesses**:
   - `nv_positive_sort08_direct_zero_hyp` (ZERO hypotheses!): fires real compiled C0 specs of
     `reduce_nat`, `quot_rec`, `induct_rec`, and `reduce_proj_core` positively on `p1 = Sort 0`
     in `nv_tcConcreteInvH_nonempty` over `nvCastCompiledΓ` (`40/40` compiled C0 specs).
   - `nv_tcLowerDeepWhnfCastBPartH_structural_wiring` (ZERO hypotheses, ZERO `False → ...`!):
     structural-wiring non-vacuity of `tcLowerDeepWhnfCastBPartH_of_lower` on a concrete non-empty
     `Sort 0` heap + `nv_tcCastMeta_empty` + `whnfRecCicRulesCastB_empty` + `nvWireEnv`! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfCastBWpAll leaked arch imports: {arch.toList}"

public section

/-! ## 1. Complete `13`-Field 19-Rule Bundle & Exact `SF-C2` `TcLowerDeepInvH` Wiring -/

/-- Complete `13/13` non-`Infer` Whnf/Nat/Proj/Recursor/Quot deep-WP bundle over 19-rule
`IsDefEqCastB` + `TcCastMeta` + `LkExprLevelsBound` + polymorphic `Frame` (`Sort 0..8`, **0**
`hSortBound`, **0** `OmegaInaccessible`!). Fields 1–10 and 13 match
`UnivTcFullCicCic2.TcLowerDeepInvH` verbatim; Fields 11–12 use `Sort 0..8`-unconditional
`sortSafe` contracts (`TcCalleeLkInferSortH` + `TcCalleeLkIsDefEqTriH`). -/
structure TcLowerDeepWhnfCastBPartH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  reduce_proj_core_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q},
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S c →
    denVOfHC InBound bud env oc lkenv lps v H Δ c c' → LiveNameIn H sn snN → idx.toNat = idxN →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB →
    TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps proj' A Q →
    leanTcReduceProjCoreSpec Γc (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_op_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LkNatBinOpMatch op fnm →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcReduceBinNatOpSpec Γc (rt, tc, op, e, cs, ()) m Q (fun _ _ _ _ => False)
  reduce_pow_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → fnm = lkStrName2 "Nat" "pow" →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcReducePowSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_shiftLeft_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → fnm = lkStrName2 "Nat" "shiftLeft" →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcReduceShiftLeftSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_pred_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps op e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LkNatPredMatch op fnm →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcReduceBinNatPredSpec Γc (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False)
  reduce_nat_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 op x cs fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatBinOpMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "pow" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "shiftLeft" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 op x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatPredMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (rt, tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcReduceNatSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  whnf_core_app_betaSafe_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.app fE aE) → lkExprLC (.app fE aE) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE) →
    TrExprS env lkenv lps Δ (.app fE aE) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfCoreBetaSafeH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m
  quot_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A → lkenv.quotInit = true →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  mk_nullary_cnstr_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv ty np ty' w m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S ty → IsKTargetInEnv env lkenv H iv np → HeadIsIndValH H ty iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ ty ty' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
    (∀ ok hv nc err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S nc ∧
        ∃ ncE nc' T,
          LiveExprIn H' nc ncE ∧ lkExprLC ncE ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
          TrExprS env lkenv lps Δ ncE nc' ∧
          (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
          (∀ e' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
            InBound (w'.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') →
    leanTcMkNullaryCnstrSpec Γc (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False)
  expand_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv eType e eTy' e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S eType → S e → IsEtaStructInEnv env lkenv H iv →
    HeadIsIndValH H eType iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ eType eTy' →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcExpandEtaStructSpec Γc (rt, tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False)
  to_cnstr_when_K_sortSafe_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv np e flags e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S e → IsKTargetInEnv env lkenv H iv np →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 iv' ty np' ty' w m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 ty → IsKTargetInEnv env lkenv H0 iv' np' →
      HeadIsIndValH H0 ty iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok hv nc err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 nc ∧
          ∃ ncE nc' T,
            LiveExprIn H1 nc ncE ∧ lkExprLC ncE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
            TrExprS env lkenv lps Δ ncE nc' ∧
            (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkInferSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkIsDefEqTriH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False)
  to_cnstr_when_structure_sortSafe_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv e flags e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S e → IsIndValInEnv lkenv H iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 iv' eTy x eTy' x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 eTy → S0 x → IsEtaStructInEnv env lkenv H0 iv' →
      HeadIsIndValH H0 eTy iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ eTy eTy' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' eTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkInferSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ →
    ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False)
  induct_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e cr cp e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkIsPropH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 iv np x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsKTargetInEnv env lkenv H0 iv np →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (rt, tc, iv, np, x, flags, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 iv x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsIndValInEnv lkenv H0 iv →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (rt, tc, iv, x, flags, ()) m' Q'
        (fun _ _ _ _ => False)) →
    OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q →
    leanTcInductiveReduceRecSpec Γc (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)

/-- Assemble ALL `13/13` Whnf/Nat/Proj/Recursor/Quot deep-WP fields over 19-rule `IsDefEqCastB`
directly from `TcCastMeta`, `WhnfRecCicRulesCastB`, and `WhnfCastBLowerExtH` (`Sort 0..8`, **0**
`hSortBound`, **0** `OmegaInaccessible`)! -/
theorem tcLowerDeepWhnfCastBPartH_of_lower
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDeepWhnfCastBPartH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  reduce_proj_core_realizes := fun {_} hext => reduce_proj_core_castB_wp hr hl hext
  reduce_bin_nat_op_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_bin_nat_op_castB_wp hmE hr hl hext
  reduce_pow_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_pow_castB_wp hmE hr hl hext
  reduce_shiftLeft_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_shiftLeft_castB_wp hmE hr hl hext
  reduce_bin_nat_pred_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_bin_nat_pred_castB_wp hmE hr hl hext
  reduce_nat_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_nat_castB_wp hmE hr hl hext
  whnf_core_app_betaSafe_realizes := fun {_} hext => whnf_core_app_castB_betaSafe_wp hmE hl hext
  quot_rec_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact quot_rec_castB_wp hmE hr hl hext
  mk_nullary_cnstr_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact mk_nullary_cnstr_castB_neSort_wp hr hl hext
  expand_eta_struct_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact expand_eta_struct_castB_wp hmE hr hl hext
  to_cnstr_when_K_sortSafe_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact to_cnstr_when_K_castB_sortSafe_wp hmE hr hl hext
  to_cnstr_when_structure_sortSafe_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact to_cnstr_when_structure_castB_sortSafe_wp hmE hr hl hext
  induct_rec_realizes := fun {_} hext => induct_rec_castB_wp hmE hr hl hext

/-- Complementary `8`-field `Infer` + `instantiate1` slice of `UnivTcFullCicCic2.TcLowerDeepInvH`
(owned by `SF-D4a`), combined directly with our `13/13` Whnf/Nat/Recursor proofs in
`tcLowerDeepInvH_of_infer_and_whnfCastB`. -/
structure TcLowerDeepInferCastBPartH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e nm ls io m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.const nm ls) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.const nm ls) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.lam nm dom body bi) →
    lkExprLC (.lam nm dom body bi) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.lam nm dom body bi) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.forallE nm dom body bi) →
    lkExprLC (.forallE nm dom body bi) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.forallE nm dom body bi) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fE aE m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.app fE aE) → lkExprLC (.app fE aE) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true (.app fE aE) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v (some true) →
    TcCalleeEnsurePiH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm ty val body nd m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.letE nm ty val body nd) →
    lkExprLC (.letE nm ty val body nd) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.letE nm ty val body nd) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e io sn idx pe m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.proj sn idx pe) → lkExprLC (.proj sn idx pe) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.proj sn idx pe) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m
    (Q : Post t1), okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H fb bodyE → LiveExprIn H arg aE →
    lkExprLC (.forallE nm domE bodyE bi) → lkExprLC aE →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' → InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.app fE aE) res) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ H S Fr Δ lps k lb lv nm ty val body nd e' A m (Q : Post t1),
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H lb body → LiveExprIn H lv val → lkExprLC (.letE nm ty val body nd) →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ res r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

/-- Machine-checked direct construction of `UnivTcFullCicCic2.TcLowerDeepInvH` combining `SF-D4a`
(`TcLowerDeepInferCastBPartH`) with ALL `13/13` `SF-D4b` Whnf/Nat/Proj/Recursor/Quot proofs
unconditionally at `Sort 0..8` (**0** `hSortBound`, **0** `hRet012`, plugging
`to_cnstr_when_{K,structure}_castB_sortSafe_wp` directly into Fields 11–12!). -/
theorem tcLowerDeepInvH_of_infer_and_whnfCastB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hInfP : TcLowerDeepInferCastBPartH Frame InBound bud env oc lkenv v okV
      rt pool st tc invH Γext)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hbeta : BetaOneSoundCastB InBound bud env oc v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  infer_const_realizes := hInfP.infer_const_realizes
  infer_lambda_realizes := hInfP.infer_lambda_realizes
  infer_pi_realizes := hInfP.infer_pi_realizes
  infer_app_io_realizes := hInfP.infer_app_io_realizes
  infer_let_realizes := hInfP.infer_let_realizes
  infer_proj_realizes := hInfP.infer_proj_realizes
  inst1_app_sound := hInfP.inst1_app_sound
  inst1_let_sound := hInfP.inst1_let_sound
  reduce_proj_core_realizes := fun {_} hext => reduce_proj_core_castB_wp hr hl hext
  reduce_bin_nat_op_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_bin_nat_op_castB_wp hmE hr hl hext
  reduce_pow_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_pow_castB_wp hmE hr hl hext
  reduce_shiftLeft_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_shiftLeft_castB_wp hmE hr hl hext
  reduce_bin_nat_pred_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_bin_nat_pred_castB_wp hmE hr hl hext
  reduce_nat_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact reduce_nat_castB_wp hmE hr hl hext
  whnf_core_app_realizes := fun {_} hext => whnf_core_app_castB_wp hmE hbeta hl hext
  quot_rec_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact quot_rec_castB_wp hmE hr hl hext
  mk_nullary_cnstr_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact mk_nullary_cnstr_castB_neSort_wp hr hl hext
  expand_eta_struct_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact expand_eta_struct_castB_wp hmE hr hl hext
  to_cnstr_when_K_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact to_cnstr_when_K_castB_sortSafe_wp hmE hr hl hext
  to_cnstr_when_structure_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact to_cnstr_when_structure_castB_sortSafe_wp hmE hr hl hext
  induct_rec_realizes := fun {_} hext => induct_rec_castB_wp hmE hr hl hext

/-- Unbounded (`InBound := fun _ => True`) specialization of
`tcLowerDeepInvH_of_infer_and_whnfCastB`. -/
theorem tcLowerDeepInvH_of_infer_and_whnfCastB_unbounded
    {Frame bud env oc lkenv v okV rt pool st tc invH Γext}
    (hInfP : TcLowerDeepInferCastBPartH Frame (fun _ => True) bud env oc lkenv v okV
      rt pool st tc invH Γext)
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB (fun _ => True) bud env oc lkenv v)
    (hbeta : BetaOneSoundCastB (fun _ => True) bud env oc v)
    (hl : WhnfCastBLowerExtH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDeepInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext :=
  tcLowerDeepInvH_of_infer_and_whnfCastB hInfP hmE hr hbeta hl

/-! ## 2. Compiled-C0 Instantiation on `TcConcreteCastInvH` (`38/40` Unconditional Specs) -/

/-- Concrete polymorphic frame parameter pairing a scratch `AllocMap` and framed separation
predicate `F` for `TcConcreteCastInvH`. -/
structure ConcreteCastBFrame where
  A : AllocMap
  F : Mem 64 → Prop
  hFr : LkExtFramed A F

/-- Concrete heap-indexed invariant bridging `SF-2b2`'s `TcConcreteInvH` (`LkRcAcc` +
`LkTwoZoneExtInv` + `lkWhnfCacheMem`) into `SF-C2`'s polymorphic-`Frame` `invH` interface!
Note: because `SF-C2`'s `invH` signature is not indexed by caller footprint `S`, this wrapper
existentially hides `R_loc` (`lparams`, `lctx.head`, `whnf_cache`) and `cfg.R_env`; all `38/40`
non-RC-dropping compiled C0 specs discharge unconditionally, while RC-dropping / consuming ops
additionally require `SF-D3`'s `R`-indexed `invH` (`R_loc ∪ cfg.R_env ⊆ S`, proved necessary in
`obstruct_internalRoot_drop_emptyS`) AND `SF-D3`'s generalized `LkDecStep` (proved necessary in
`obstruct_freshOwnedH_inc_rc3` & `obstruct_concreteRcBridge_unsat`). -/
@[expose] def TcConcreteCastInvH (cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg)
    (H : LkHeapMap) (Fr : ConcreteCastBFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ R : BitVec 64 → Nat,
    (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R Fr.A Δ lps k ⋆ Fr.F) m

/-- Concrete `VecBuf` witness backed by `BufTok` / `bufA` / `bufF` (`u64VecMem`). -/
@[expose] def concreteVecBuf (Fr : ConcreteCastBFrame) (data : BitVec 64)
    (ptrs : List (BitVec 64)) (Fr1 : ConcreteCastBFrame) : Prop :=
  ∃ capB : Nat,
    UnivTcWhnfDeepWpBase.BufTok Fr.A data capB ptrs ∧
    Fr1.A = UnivTcWhnfDeepWpBase.bufA Fr.A data capB ∧
    Fr1.F = UnivTcWhnfDeepWpBase.bufF data capB ptrs Fr.F

private theorem borrowStepH_of_lkHeapExt {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hext : LkHeapExt H H') : BorrowStepH S H H' :=
  ⟨hext.1.to_on, fun _ _ _ _ _ h => lkHandlesSafe_mono_ext hext h⟩

private theorem tcConcreteInvH_diag_upd_local {cfg H R A Δ lps k F m}
    (hm : (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ (err pad : BitVec 32) (e1 e2 nm : BitVec 64) (Rd : Mem 64 → Prop),
      (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆ Rd) m ∧
      ∀ err' e1' e2' nm' m',
        (lkKernelDiagMem (cfg.tc + 72#64) err' pad e1' e2' nm' ⋆ Rd) m' →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hNoSyn, hcs, hRlive,
    R_loc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cA, stRest,
    hrc, hRlocLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hm1⟩
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (UnivTcWhnfDeepWpInstBase.allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       UnivTcWhnfDeepWpInstBase.lkWhnfCacheMem H R_loc (cfg.st + 88#64) cA ⋆
       UnivTcWhnfDeepWpInstBase.lkEnvLiveMemCov H cfg.R_env cfg.envP cfg.lkenv ⋆ stRest)) m1 := by
    fperm hm1
  obtain ⟨mTZ, mOth, hu1, hd1, hTZ, hOth⟩ := sep_iff.mp hm1S
  let RestOth : Mem 64 → Prop :=
    (cell64 cfg.tc cfg.st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) head numIdx cfg.pool ⋆
     cell (t := i32) (cfg.tc + 32#64) defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) eagerRed ⋆
     cell64 (cfg.tc + 40#64) lparams ⋆ cell64 (cfg.tc + 48#64) recDepth ⋆
     cell64 (cfg.tc + 56#64) maxRecDepth ⋆ cell64 (cfg.tc + 64#64) fl ⋆
     cell64 (cfg.tc + 104#64) hooks ⋆ cell64 (cfg.tc + 112#64) natMax) ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    UnivTcWhnfDeepWpInstBase.lkWhnfCacheMem H R_loc (cfg.st + 88#64) cA ⋆
    UnivTcWhnfDeepWpInstBase.lkEnvLiveMemCov H cfg.R_env cfg.envP cfg.lkenv ⋆ stRest
  have hOthSplit : (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆ RestOth) mOth := by
    unfold lkTypeCheckerMem at hOth; dsimp only [RestOth]; fperm hOth
  have hsplit : (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆
      (Eq mTZ ⋆ RestOth ⋆ Eq m2)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, hOthSplit⟩, rfl⟩
    fperm h0
  refine ⟨err, pad, e1, e2, nm, Eq mTZ ⋆ RestOth ⋆ Eq m2, hsplit, fun err' e1' e2' nm' m' hm' => ?_⟩
  have hre : ((Eq mTZ ⋆ (lkKernelDiagMem (cfg.tc + 72#64) err' pad e1' e2' nm' ⋆ RestOth)) ⋆
      Eq m2) m' := by fperm hm'
  obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
  refine sep_iff.mpr ⟨m1', m2, hu', hd',
    ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hNoSyn, hcs, hRlive,
      R_loc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err', pad,
      e1', e2', nm', hooks, natMax, cA, stRest,
      hrc, hRlocLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, ?_⟩, hF⟩
  have h1' := sep_mono (fun _ h => h ▸ hTZ) hm1'
  unfold lkTypeCheckerMem; dsimp only [RestOth] at h1'; fperm h1'

private theorem tcConcreteInvH_diag_slot_local {cfg H R A Δ lps k F m}
    (hm : (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    (∃ old1 R1, (cell64 (cfg.tc + 80#64) old1 ⋆ R1) m ∧ ∀ v m',
      (cell64 (cfg.tc + 80#64) v ⋆ R1) m' →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') ∧
    (∃ old2 R2, (cell64 (cfg.tc + 88#64) old2 ⋆ R2) m ∧ ∀ v m',
      (cell64 (cfg.tc + 88#64) v ⋆ R2) m' →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') ∧
    (∃ old3 R3, (cell64 (cfg.tc + 96#64) old3 ⋆ R3) m ∧ ∀ v m',
      (cell64 (cfg.tc + 96#64) v ⋆ R3) m' →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') := by
  obtain ⟨err, pad, e1, e2, nm, Rd, hdiag, hre⟩ := tcConcreteInvH_diag_upd_local hm
  have ha80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  unfold lkKernelDiagMem at hdiag; rw [ha80, ha88, ha96] at hdiag
  refine ⟨⟨e1, _, by fperm hdiag, fun v m' hm' => hre err v e2 nm m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨e2, _, by fperm hdiag, fun v m' hm' => hre err e1 v nm m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨nm, _, by fperm hdiag, fun v m' hm' => hre err e1 e2 v m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩⟩

private theorem tcConcreteCastInvH_setErr_ext {cfg H S Fr Δ lps k c e1 e2 nm m Q X}
    (hm : TcConcreteCastInvH cfg H Fr Δ lps k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) m Q X := by
  obtain ⟨R, hmR⟩ := hm
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ :=
    tcConcreteInvH_diag_upd_local hmR
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (borrowStepH_refl_b S H) ⟨R, hmR⟩
  · rw [ite_eq_right herr]; intro m1 hm1
    have hinv1 := hre c curE1 curE2 curNm m1 hm1
    have hlive : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun he hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := he.1 _ ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    have hStepNm : ∀ {Hb : LkHeapMap} {Rb : BitVec 64 → Nat} {mb : Mem 64}, LkHeapExt H Hb →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg Hb Rb Fr.A Δ lps k ⋆ Fr.F) mb →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) mb
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
        else Q () mb) := fun {Hb} {Rb} {mb} heB hinvB => by
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine UnivTcWhnfDeepWpInstBase.tcConcreteInvH_inc hinvB (hlive heB hnm) fun m6 hm6 => ?_
        obtain ⟨_, _, oldN, R6, h6, hupd6⟩ := tcConcreteInvH_diag_slot_local hm6
        exact ⟨oldN, R6, h6, fun m7 hm7 =>
          hQ (Hb.incAtN nm 1) m7
            (borrowStepH_of_lkHeapExt (LkHeapExt.trans heB (lkHeapExt_of_incAtN Hb nm)))
            ⟨_, hupd6 nm m7 hm7⟩⟩
      · rw [ite_eq_right hnm0]; exact hQ Hb mb (borrowStepH_of_lkHeapExt heB) ⟨Rb, hinvB⟩
    have hStepE2 : ∀ {Ha : LkHeapMap} {Ra : BitVec 64 → Nat} {ma : Mem 64}, LkHeapExt H Ha →
        (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg Ha Ra Fr.A Δ lps k ⋆ Fr.F) ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
        else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
        else Q () ma) := fun {Ha} {_} {_} heA hinvA => by
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine UnivTcWhnfDeepWpInstBase.tcConcreteInvH_inc hinvA (hlive heA he2) fun m4 hm4 => ?_
        obtain ⟨_, ⟨old2, R4, h4, hupd4⟩, _⟩ := tcConcreteInvH_diag_slot_local hm4
        exact ⟨old2, R4, h4, fun m5 hm5 =>
          hStepNm (LkHeapExt.trans heA (lkHeapExt_of_incAtN Ha e2)) (hupd4 e2 m5 hm5)⟩
      · rw [ite_eq_right he20]; exact hStepNm heA hinvA
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine UnivTcWhnfDeepWpInstBase.tcConcreteInvH_inc hinv1 he1 fun m2 hm2 => ?_
      obtain ⟨⟨old1, R2, h2, hupd2⟩, _, _⟩ := tcConcreteInvH_diag_slot_local hm2
      exact ⟨old1, R2, h2, fun m3 hm3 =>
        hStepE2 (lkHeapExt_of_incAtN H e1) (hupd2 e1 m3 hm3)⟩
    · rw [ite_eq_right he10]; exact hStepE2 (LkHeapExt.refl H) hinv1

/-- The 2 RC-ownership externs (`lk_inc` returning `FreshOwnedH`, `lk_dec` dropping `LkDecDropSafe`
via `LkDecStep`) cleanly isolated for `SF-D3`'s TWO concrete-instantiation upgrades:
(1) generalized `LkDecStep` (`∀ n, lkRcGt (n+1) → lkRcGt n`, proved necessary by
`obstruct_freshOwnedH_inc_rc3` & `obstruct_concreteRcBridge_unsat : ¬ TcConcreteRcBridge ...`), and
(2) `R`-indexed `invH` / internal-root footprint protection (`R_loc ∪ cfg.R_env ⊆ S`, proved
necessary independently of `LkDecStep` by `obstruct_internalRoot_drop_emptyS`)!
Meanwhile all `38/40` other real compiled C0 specs from `LkWhnfRecCompiledSpecs` discharge
unconditionally in `whnfCastBLowerExtH_of_compiled`. -/
structure TcConcreteRcBridge (cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg) (Γext : Env) : Prop where
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o →
      TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False)

/-- Remaining `21` guarded algebraic/allocating externs on `TcConcreteCastInvH` over 19-rule
`IsDefEqCastB` (complementing the `38/40` unconditional compiled C0 specs + `TcConcreteRcBridge`).
Note: discharging the 7 consuming ops (`litMkNat_ok`, `exprMkLit_ok`, `exprMkConst_ok`,
`exprMkApp_ok`, `exprMkProj_ok`, `mkAppSlice_ok`, `applyRevArgs_ok`) from compiled C0 on
`TcConcreteCastInvH` likewise requires `SF-D3`'s `R`-indexed `invH` (`R_loc ∪ cfg.R_env ⊆ S`,
per `obstruct_internalRoot_drop_emptyS`). -/
structure WhnfCastBAlgExt (InBound : Nat → Prop) (bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat)
    (okV : List LkName → Prop) (cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg) (Γext : Env) : Prop where
  mapInsert_ok : ∀ H S Fr Δ lps k kE kEE val valE m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H kE kEE → LiveExprIn H val valE →
    (okV lps ∧ ∃ e' r' A,
      denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ kE e' ∧
      denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ val r' ∧
      IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (cfg.rt, cfg.pool, cfg.st + 88#64, kE, val, ()) m Q
      (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a aE b bE m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  envFindRt_ok : ∀ H S Fr Δ lps k envP nm nmN m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    (∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m) → envP ≠ 0#64 → LiveNameIn H nm nmN →
    (∀ ci H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        cfg.lkenv.find? nmN = some ciV) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (cfg.rt, cfg.pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ H S Fr Δ lps k rvP rv maj majE m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) → Q (rP, ()) m') →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (cfg.tc, rvP, maj, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_tc_is_constructor_app" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H Fr Δ lps k nm nmN m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveNameIn H nm nmN →
    (∀ r,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ val,
      (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
        (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
        ∀ e', TrExprS cfg.env cfg.lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H Fr Δ lps k fnm nm m (Q : Post [i32]),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveNameIn H fnm nm →
    (∀ op,
      (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    Γext "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ H S Fr Δ lps k op v1 v2 n1 n2 m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H S Fr Δ lps k v0 n m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H v0 n →
    (∀ v1 H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    Γext "lk_nat_succ" t3 t1 (cfg.rt, cfg.pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H S Fr Δ lps k val n m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveNatIn H val n → LkDecDropSafe H S val →
    (∀ lit H' m', ConsumingStep1H S H H' val lit → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (lit ≠ 0#64 → LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (cfg.rt, val, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveLitIn H lit l → LkDecDropSafe H S lit →
    (∀ e H' m', ConsumingStep1H S H H' lit e → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (e ≠ 0#64 → LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (cfg.rt, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (cfg.rt, cfg.pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H S Fr Δ lps k nm nmN lvls us m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveLevelsIn H lvls us →
    (∀ u ∈ us, u.DepthBounded) → LkHandlesSafe H S [nm, lvls] →
    (∀ r H' m', Consuming2To1H S H H' nm lvls r → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (cfg.rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', Consuming2To1H S H H' f a r → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (cfg.rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H S Fr Δ lps k nm nmN idxP idx e eE m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE → LkHandlesSafe H S [nm, e] →
    (∀ r H' m', Consuming2To1H S H H' nm e r → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (cfg.rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt m (Q : Post t1),
    concreteVecBuf FrBase data ptrs Fr1 → TcConcreteCastInvH cfg H Fr1 Δ lps k m →
    LiveFootprint H S → (data = 0#64 → argEs = []) → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → TcConcreteCastInvH cfg H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) m (Q : Post t1),
    concreteVecBuf FrBase data revPtrs Fr1 → TcConcreteCastInvH cfg H Fr1 Δ lps k m →
    LiveFootprint H S → data ≠ 0#64 → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → TcConcreteCastInvH cfg H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H S FrBase Fr1 Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) m (Q : Post t1),
    concreteVecBuf FrBase data revPtrs Fr1 → TcConcreteCastInvH cfg H Fr1 Δ lps k m →
    LiveFootprint H S → data ≠ 0#64 → LiveExprIn H body bodyE →
    bodyE.structLooseBVarRange ≤ mCnt.toNat →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      lkExprLC argEs[i] ∧ TrExprCohSub InBound bud cfg.env oc cfg.lkenv lps v Δ argEs[i] ∧
      TrExprS cfg.env cfg.lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    (∀ b1 b2,
      TrExprS cfg.env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 →
      TrExprS cfg.env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b2 →
      TrExprSCohB InBound bud cfg.env oc cfg.lkenv lps v
        (doms.foldl (fun acc d => acc.pushLam none d) Δ)
        (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 b2) →
    TrExprS cfg.env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r
          (body'.instList (argVs.take mCnt.toNat))) → Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1
      (cfg.rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H S Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    TcConcreteCastInvH cfg H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lps0.length < 2 ^ 64 → us.length < 2 ^ 64 →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) →
    (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', BorrowStepH S H H' → TcConcreteCastInvH cfg H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (cfg.rt, cfg.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

private theorem sep_mono_r_all {P Q1 Q2 : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q1) m) (hq : ∀ m2, Q1 m2 → Q2 m2) : (P ⋆ Q2) m :=
  let ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h; sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq m2 h2⟩

private theorem bufA_swap_all (A : AllocMap) (d1 : BitVec 64) (c1 : Nat) (d2 : BitVec 64)
    (c2 : Nat) (h1 : d1 ≠ 0#64)
    (hfresh2 : d2 ≠ 0#64 → (UnivTcWhnfDeepWpBase.bufA A d1 c1) d2 = none) :
    UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA A d1 c1) d2 c2 =
      UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA A d2 c2) d1 c1 := by
  by_cases h2 : d2 = 0#64
  · simp [UnivTcWhnfDeepWpBase.bufA, h2]
  · have hne : d1 ≠ d2 := fun heq => by
      subst heq; have := hfresh2 h2
      simp [UnivTcWhnfDeepWpBase.bufA, h1, AllocMap.insert] at this
    simp only [UnivTcWhnfDeepWpBase.bufA, h1, h2, ↓reduceIte]
    funext p; by_cases hp1 : p = d1
    · subst hp1; simp [AllocMap.insert, hne]
    · by_cases hp2 : p = d2
      · subst hp2; simp [AllocMap.insert, Ne.symm hne]
      · simp [AllocMap.insert, hp1, hp2]

/-- Construct the full 19-rule `WhnfCastBLowerExtH` on concrete `TcConcreteCastInvH cfg`,
discharging **`38/40` real compiled C0 specs unconditionally** from
`UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs` (`0` mocks!), isolating ONLY the 2 RC-ownership
transitions in `TcConcreteRcBridge` (awaiting `SF-D3`) + `21` guarded algebraic externs in
`WhnfCastBAlgExt`! -/
def whnfCastBLowerExtH_of_compiled {InBound bud oc v okV}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg} {Γext : Env}
    (hc : UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs Γext)
    (hrc : TcConcreteRcBridge cfg Γext)
    (ha : WhnfCastBAlgExt InBound bud oc v okV cfg Γext) :
    WhnfCastBLowerExtH ConcreteCastBFrame InBound bud cfg.env oc cfg.lkenv v okV
      cfg.rt cfg.pool cfg.st cfg.tc (TcConcreteCastInvH cfg) Γext where
  VecBuf := concreteVecBuf
  vecBuf_nil := fun Fr => ⟨0, fun h => absurd rfl h,
    by simp [UnivTcWhnfDeepWpBase.bufA], by simp [UnivTcWhnfDeepWpBase.bufF]⟩
  vecBuf_rd64 := fun {H Fr Fr1 Δ lps k data ptrs m} hbuf hm hd0 {i} hi => by
    obtain ⟨capB, _, hA, hF⟩ := hbuf
    obtain ⟨R, hmR⟩ := hm
    rw [hA, hF] at hmR
    exact UnivTcWhnfDeepWpBase.bufF_rd64 hmR hd0 hi
  vecBuf_swap := fun {Fr Fr1 Fr2 d1 p1 d2 p2} hb1 hb2 hd1 H Δ lps k m hm => by
    obtain ⟨c1, htok1, hA1, hF1⟩ := hb1
    obtain ⟨c2, htok2, hA2, hF2⟩ := hb2
    have hAsw : UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA Fr.A d1 c1) d2 c2 =
        UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA Fr.A d2 c2) d1 c1 :=
      bufA_swap_all Fr.A d1 c1 d2 c2 hd1 fun hd2 => (hA1 ▸ htok2 hd2).1
    have htok2' : UnivTcWhnfDeepWpBase.BufTok Fr.A d2 c2 p2 := fun hd2 => by
      have ⟨hnone, h16, h8, hlt⟩ := hA1 ▸ htok2 hd2
      have hne : d2 ≠ d1 := fun h => by
        subst h; simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at hnone
      simp only [UnivTcWhnfDeepWpBase.bufA, hd1, ↓reduceIte, AllocMap.insert, hne] at hnone
      exact ⟨hnone, h16, h8, hlt⟩
    have htok1' : UnivTcWhnfDeepWpBase.BufTok (UnivTcWhnfDeepWpBase.bufA Fr.A d2 c2) d1 c1 p1 := by
      intro _
      have ⟨hnone, h16, h8, hlt⟩ := htok1 hd1
      by_cases hd2 : d2 = 0#64
      · simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte]; exact ⟨hnone, h16, h8, hlt⟩
      · have hne : d1 ≠ d2 := fun h => by
          have := (hA1 ▸ htok2 hd2).1
          subst h; simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at this
        simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte, AllocMap.insert, hne]
        exact ⟨hnone, h16, h8, hlt⟩
    let Fr1' : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr.A d2 c2, UnivTcWhnfDeepWpBase.bufF d2 c2 p2 Fr.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr.hFr htok2'⟩
    let Fr2' : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr1'.A d1 c1, UnivTcWhnfDeepWpBase.bufF d1 c1 p1 Fr1'.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr1'.hFr htok1'⟩
    refine ⟨Fr1', Fr2', ⟨c2, htok2', rfl, rfl⟩, ⟨c1, htok1', rfl, rfl⟩, ?_, ?_⟩
    · obtain ⟨R, hmR⟩ := hm
      rw [hA2, hA1, hF2, hF1] at hmR
      refine ⟨R, ?_⟩
      dsimp only [Fr2', Fr1']; rw [← hAsw]
      exact sep_mono_r_all hmR fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mp h
    · intro H' m' ⟨R, hmR'⟩
      refine ⟨R, ?_⟩
      rw [hA2, hA1, hF2, hF1, hAsw]
      exact sep_mono_r_all hmR' fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mpr h
  inv_wf := fun ⟨_, hmR⟩ => (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hmR).2.1
  inv_noDangling := fun ⟨_, hmR⟩ => (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hmR).2.2.1
  inv_ptrs := fun _ _ _ _ _ _ ⟨_, hmR⟩ =>
    let ⟨R1, R2, R3, R4, h1, h2, h3, h4⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_ptrs hmR
    ⟨cfg.envP, R1, R2, R3, R4, h1, h2, h3, h4⟩
  inv_err := fun _ _ _ _ _ _ ⟨_, hmR⟩ => UnivTcWhnfDeepWpInstBase.tcConcreteInvH_err hmR
  inv_rec_exit := fun _ _ _ _ _ _ ⟨R, hmR⟩ =>
    let ⟨rd, Re, hmr, hupd⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_rec_exit hmR
    ⟨rd, Re, hmr, fun m' hm' => ⟨R, hupd m' hm'⟩⟩
  inv_nat_depth := fun _ _ _ _ _ _ ⟨R, hmR⟩ =>
    let ⟨nd, Re, hmn, hupd⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_nat_depth hmR
    ⟨nd, Re, hmn, fun w m' hm' => ⟨R, hupd w m' hm'⟩⟩
  inv_nat_max := fun _ _ _ _ _ _ ⟨_, hmR⟩ => UnivTcWhnfDeepWpInstBase.tcConcreteInvH_nat_max hmR
  inc_ok := hrc.inc_ok
  dec_drop_ok := hrc.dec_drop_ok
  dec_one_ok := fun _ _ _ _ _ _ _ ⟨R, hmR⟩ hQ =>
    hc.has_dec _ _ _ _ (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_dec_one hmR
      fun r m' hm' => hQ r m' ⟨R, hm'⟩)
  setErr_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm _ h1 h2 h3 hQ =>
    hc.has_setErr _ _ _ _ (tcConcreteCastInvH_setErr_ext hm h1 h2 h3 hQ)
  mapInsert_ok := ha.mapInsert_ok
  exprEqv_ok := ha.exprEqv_ok
  natSizeInBytes_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hn hQ =>
    hc.has_natSizeInBytes _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_natSizeInBytes hmR hn hQ)
  checkNatSize_ok := fun _ _ _ _ _ _ _ _ ⟨R, hmR⟩ hQ =>
    hc.has_checkNatSize _ _ _ _ (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_checkNatSize hmR
      fun r m' hm' => hQ r m' ⟨R, hm'⟩)
  getCountArg_ok := fun _ _ _ _ _ _ _ _ _ ⟨R, hmR⟩ _ hQ =>
    hc.has_getCountArg _ _ _ _ (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_getCountArg hmR
      fun r m' hm' => hQ r m' ⟨R, hm'⟩)
  tag_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hHe hQ =>
    hc.has_tag _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_tag hmR hHe hQ)
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hHo hpay hi hQ =>
    hc.has_ctorGet _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_ctorGet hmR hHo hpay hi hQ)
  getAppFn_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ he hQ =>
    hc.has_getAppFn _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppFn hmR he hQ)
  getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ he hQ =>
    hc.has_getAppNumArgs _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppNumArgs hmR he hQ)
  u64VecAlloc_ok := fun _ Fr _ _ _ n _ _ ⟨R, hmR⟩ hQ =>
    hc.has_u64VecAlloc _ _ _ _ (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_u64VecAlloc hmR
      fun raw m' h0 h1 => hQ raw m' (fun hr0 => ⟨R, h0 hr0⟩) fun hrNe => by
        obtain ⟨hnle, hNone, capB, old, h16, h8, hlt, holdLen, hm'⟩ := h1 hrNe
        have htok : UnivTcWhnfDeepWpBase.BufTok Fr.A raw capB old :=
          fun _ => ⟨hNone, h16, holdLen.symm ▸ h8, hlt⟩
        let Fr1 : ConcreteCastBFrame :=
          ⟨UnivTcWhnfDeepWpBase.bufA Fr.A raw capB, UnivTcWhnfDeepWpBase.bufF raw capB old Fr.F,
            UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr.hFr htok⟩
        exact ⟨hnle, old, Fr1, holdLen, ⟨capB, htok, rfl, rfl⟩,
          ⟨R, by
            simpa [Fr1, UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hrNe] using hm'⟩⟩)
  u64VecFillFwd_ok := fun _ Fr Fr1 _ _ _ _ _ data n old _ _ hbuf ⟨R, hmR⟩ he hd0 hold hnlt
      hsp hQ => by
    obtain ⟨capB, htok, hA1, hF1⟩ := hbuf
    have ⟨hNone, h16, h8, hlt⟩ := htok hd0
    rw [hA1, hF1] at hmR
    simp only [UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hmR
    refine hc.has_u64VecFillFwd _ _ _ _
      (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_u64VecFillFwd hmR he hold hnlt (hold ▸ h8) hlt hsp
        fun hd m' hres => hQ hd m' ?_)
    obtain ⟨hdE, argEs, argPtrs, hlenE, hlenP, heq, hna, hdHd, hrHd, hdenArgs, hm'⟩ := hres
    have htok2 : UnivTcWhnfDeepWpBase.BufTok Fr.A data capB argPtrs :=
      fun _ => ⟨hNone, h16, by rw [hlenP, ← hold]; exact h8, hlt⟩
    let Fr2 : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr.A data capB, UnivTcWhnfDeepWpBase.bufF data capB argPtrs Fr.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr.hFr htok2⟩
    exact ⟨hdE, argEs, argPtrs, Fr2, hlenE, hlenP, heq, hna, hdHd, hrHd, hdenArgs,
      ⟨capB, htok2, rfl, rfl⟩,
      ⟨R, by simpa [Fr2, UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hd0] using hm'⟩⟩
  u64VecFillRev_ok := fun _ Fr Fr1 _ _ _ _ _ data n old _ _ hbuf ⟨R, hmR⟩ he hd0 hold hnlt
      hsp hQ => by
    obtain ⟨capB, htok, hA1, hF1⟩ := hbuf
    have ⟨hNone, h16, h8, hlt⟩ := htok hd0
    rw [hA1, hF1] at hmR
    simp only [UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hmR
    refine hc.has_u64VecFillRev _ _ _ _
      (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_u64VecFillRev hmR he hold hnlt (hold ▸ h8) hlt hsp
        fun hd m' hres => hQ hd m' ?_)
    obtain ⟨hdE, argEs, revPtrs, hlenE, hlenP, heq, hdHd, hrHd, hdenArgs, hm'⟩ := hres
    have htok2 : UnivTcWhnfDeepWpBase.BufTok Fr.A data capB revPtrs :=
      fun _ => ⟨hNone, h16, by rw [hlenP, ← hold]; exact h8, hlt⟩
    let Fr2 : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr.A data capB, UnivTcWhnfDeepWpBase.bufF data capB revPtrs Fr.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr.hFr htok2⟩
    exact ⟨hdE, argEs, revPtrs, Fr2, hlenE, hlenP, heq, hdHd, hrHd, hdenArgs,
      ⟨capB, htok2, rfl, rfl⟩,
      ⟨R, by simpa [Fr2, UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hd0] using hm'⟩⟩
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ _ _ hbuf ⟨R, hmR⟩ hQ => by
    obtain ⟨capB, htok, hA1, hF1⟩ := hbuf; rw [hA1, hF1] at hmR
    exact hc.has_u64VecFree _ _ _ _
      (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_u64VecFree htok hmR fun m' hm' => hQ m' ⟨R, hm'⟩)
  envFindRt_ok := ha.envFindRt_ok
  nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ haN hbN hQ =>
    hc.has_nameEq _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_nameEq hmR haN hbN hQ)
  cinfoIsCtor_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hci hQ =>
    hc.has_cinfoIsCtor _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_cinfoIsKind hmR hci fun r hr =>
        hQ r fun hne => (hr hne).2.1 rfl)
  cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hci hQ =>
    hc.has_cinfoIsInduct _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_cinfoIsKind hmR hci fun r hr =>
        hQ r fun hne => (hr hne).1 rfl)
  cinfoIsRec_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hci hQ =>
    hc.has_cinfoIsRec _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_cinfoIsKind hmR hci fun r hr =>
        hQ r fun hne => (hr hne).2.2 rfl)
  cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hci hQ =>
    hc.has_cinfoVal _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_cinfoVal hmR hci hQ)
  cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hci hQ =>
    hc.has_cinfoLparams _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_cinfoLparams hmR hci hQ)
  cvalName_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hcv hQ =>
    hc.has_cvalName _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_cvalName hmR hcv hQ)
  ctorValInduct_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hcv hQ =>
    hc.has_ctorValInduct _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_ctorValInduct hmR hcv hQ)
  ctorValNparams_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hcv hQ =>
    hc.has_ctorValNparams _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_ctorValNparams hmR hcv hQ)
  ctorValNfields_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hcv hQ =>
    hc.has_ctorValNfields _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_ctorValNfields hmR hcv hQ)
  inductValCtors_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hiv hQ =>
    hc.has_inductValCtors _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_inductValCtors hmR hiv hQ)
  inductValHasEta_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hiv hQ =>
    hc.has_inductValHasEta _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_inductValHasEta hmR hiv hQ)
  inductValHasLargeElim_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hiv hQ =>
    hc.has_inductValHasLargeElim _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_inductValHasLargeElim hmR hiv hQ)
  recValRules_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hQ =>
    hc.has_recValRules _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValRules hmR hrv hQ)
  recValGetMajorInduct_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hlt hQ =>
    hc.has_recValMajorInduct _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValMajorInduct hmR hrv hlt hQ)
  recValGetMajorIdx_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hlt hQ =>
    hc.has_recValMajorIdx _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValMajorIdx hmR hrv hlt hQ)
  recValK_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hQ =>
    hc.has_recValK _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValK hmR hrv hQ)
  recValNparams_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hQ =>
    hc.has_recValNparams _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValNparams hmR hrv hQ)
  recValNmotives_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hQ =>
    hc.has_recValNmotives _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValNmotives hmR hrv hQ)
  recValNminors_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hrv hQ =>
    hc.has_recValNminors _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recValNminors hmR hrv hQ)
  recRuleNfields_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hr hQ =>
    hc.has_recRuleNfields _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recRuleNfields hmR hr hQ)
  recRuleRhs_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hr hQ =>
    hc.has_recRuleRhs _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_recRuleRhs hmR hr hQ)
  getRecRuleFor_ok := ha.getRecRuleFor_ok
  isCtorApp_ok := ha.isCtorApp_ok
  isQuotName_ok := ha.isQuotName_ok
  listHead_ok := fun _ _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hxs hQ =>
    hc.has_listHead _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_listHead hmR hxs hQ)
  listLength_ok := fun _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hxs hQ =>
    hc.has_listLength _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_listLength hmR hxs hQ)
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ _ ⟨_, hmR⟩ hn hQ =>
    hc.has_natToU64Sat _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_natToU64Sat hmR hn hQ)
  box_ok := fun _ _ _ _ _ _ _ _ _ hlt hQ =>
    hc.has_box _ _ _ _ (UnivTcWhnfDeepWpInst.tcConcreteInvH_box hlt hQ)
  exprToNatVal_ok := ha.exprToNatVal_ok
  nameIsNatOp_ok := ha.nameIsNatOp_ok
  reduceNatBinop_ok := ha.reduceNatBinop_ok
  natSucc_ok := ha.natSucc_ok
  litMkNat_ok := ha.litMkNat_ok
  exprMkLit_ok := ha.exprMkLit_ok
  strLitToCtor_ok := ha.strLitToCtor_ok
  natLitToCtor_ok := ha.natLitToCtor_ok
  exprMkConst_ok := ha.exprMkConst_ok
  exprMkApp_ok := ha.exprMkApp_ok
  exprMkProj_ok := ha.exprMkProj_ok
  mkAppSlice_ok := ha.mkAppSlice_ok
  applyRevArgs_ok := ha.applyRevArgs_ok
  exprInstantiate_ok := ha.exprInstantiate_ok
  exprInstLparams_ok := ha.exprInstLparams_ok

/-- Complete `13/13` 19-rule `TcLowerDeepWhnfCastBPartH` instantiated on `TcConcreteCastInvH`
directly from `38/40` real compiled C0 specs (`LkWhnfRecCompiledSpecs`) + `TcConcreteRcBridge` +
`WhnfCastBAlgExt`! -/
theorem tcLowerDeepWhnfCastBPartH_of_compiled {InBound bud oc v okV}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg} {Γext : Env}
    (hmE : TcCastMeta InBound bud cfg.env oc cfg.lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud cfg.env oc cfg.lkenv v)
    (hc : UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs Γext)
    (hrc : TcConcreteRcBridge cfg Γext)
    (ha : WhnfCastBAlgExt InBound bud oc v okV cfg Γext) :
    TcLowerDeepWhnfCastBPartH ConcreteCastBFrame InBound bud cfg.env oc cfg.lkenv v okV
      cfg.rt cfg.pool cfg.st cfg.tc (TcConcreteCastInvH cfg) Γext :=
  tcLowerDeepWhnfCastBPartH_of_lower hmE hr (whnfCastBLowerExtH_of_compiled hc hrc ha)

/-! ## 3. Wave-E Root-Cause Closures & Remaining Boundary Theorems -/

/-- **Wave-E Root-Cause Closure 1 (`betaOneSoundCastB_of_wfStd3CastB_piDom`):**
After tightening `IsDefEqCastB.proj_coherence_prop` to `I.mkRec` projections, `BetaOneSoundCastB`
is no longer refuted by `proj_coherence_prop` and derives directly from ANY `WFStd3CastB` +
`DefEqsLamInvCastB` + `PiDomEqCastB` (**0** strong `lam_inv`, **0** `type_uniq`!) via
`wfStd3CastB_to_cum` + `isDefEqCastB_beta_one_of_lam_pi_dom`! -/
theorem betaOneSoundCastB_of_wfStd3CastB_piDom {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsLamInvCastB InBound budC env oc → PiDomEqCastB InBound budC env oc v →
        BetaOneSoundCastB InBound budC env oc v) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, _, hApp, _, _⟩ := wfStd3CastB_to_cum hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, fun hLam hPiDom _ _ _ _ _ _ hT =>
    isDefEqCastB_beta_one_of_lam_pi_dom hwfC.closed hApp hLam hwfC.curIdx_lt hPiDom hT⟩

/-- Direct empty-environment specialization replacing the former `obstruct_betaOneSoundCastB_unsat`:
on `Spec.VEnv.empty`, `DefEqsAppInvCastB` and `DefEqsLamInvCastB` hold vacuously (`0` defeqs), so
`BetaOneSoundCastB` follows directly from `PiDomEqCastB` at `Sort 0..8`! -/
theorem betaOneSoundCastB_empty_of_piDom {InBound : Nat → Prop} {budC : VBudget} {v : Nat → Nat}
    (hPiDom : PiDomEqCastB InBound budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) v) :
    BetaOneSoundCastB InBound budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) v := by
  have hcl : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => by cases h), fun _ h => h.elim⟩
  intro _ _ _ _ _ _ hT
  exact isDefEqCastB_beta_one_of_lam_pi_dom hcl (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun h => h.elim) hPiDom hT

/-- **Candid `Sort 8` `Quot` Boundary Theorem (`obstruct_lam_inv_quot_sort8`):**
Under `InBound := fun k => k ≤ 8`, if a `WFStd3CastB` environment contains `Quot` with
`bud.okDefEq vQuotLiftDefEq [8, 0]` (permitted by `AddDeclCastB.quot` since `8 ≤ 8 ∧ 0 ≤ 8`), then
`vQuotLiftDefEq.lhs.instL [8, 0]` is a well-typed `.lam (.sort 8) _` via `IsDefEqCastB.extra`, YET
its domain `.sort 8` has NO `HasTypeCastB (fun k => k ≤ 8) ... (.sort 8) (.sort uA)` derivation
(`8 + 1 ≤ 8` is `False`) — proving that global `lam_inv` on `Sort 0..8` with `Quot` requires
budgeting `vQuotLiftDefEq` at `u + 1 ≤ 8` (i.e. `DefEqsLamInvCastB`)! -/
theorem obstruct_lam_inv_quot_sort8 {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hSort : DefEqsSortInvCastB (fun k => k ≤ 8) bud env)
    (hQ : env.defeqs vQuotLiftDefEq)
    (hOk8 : bud.okDefEq vQuotLiftDefEq [8, 0]) :
    let l8 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    ∃ body T,
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.lam (.sort l8) body) T ∧
      ¬ ∃ uA, uA.eval (fun _ => 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.sort l8) (.sort uA) := by
  let l8 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have hwf8 : ∀ l ∈ [l8, VLevel.zero], l.WF 0 := by
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> trivial
  have hmap : ([l8, VLevel.zero] : List VLevel).map (VLevel.eval (fun _ => 0)) = [8, 0] := rfl
  have hex := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
    (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [l8, .zero])
    hQ rfl hwf8 (hmap ▸ hOk8)
  have hLHS : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (vQuotLiftDefEq.lhs.instL [l8, .zero]) (vQuotLiftDefEq.type.instL [l8, .zero]) :=
    .trans hex (.symm hex)
  refine ⟨_, _, hLHS, ?_⟩
  rintro ⟨uA, _, hS8⟩
  have hle := isDefEqCastB_sort_inv hSort hS8
  have hev8 : l8.eval (fun _ => 0) = 8 := rfl
  rw [hev8] at hle; omega

/-- **Wave-E Root-Cause Closure 2 (`freshOwnedH_inc_rc3_closed` &
`freshOwnedH_stuck_leaf_closed`):**
Under our strengthened exact single-decrement / sticky-preserving
`UnivTcDefEqDeltaWpBase.LkDecStep`, `FreshOwnedH H (H.incAtN o 1) S o` now **HOLDS**
unconditionally both for any unreferenced `rc = 3#32` leaf (closing `obstruct_freshOwnedH_inc_rc3`!)
AND for any stuck leaf (closing `SF-D4a`'s `freshOwnedH_existing_heap_obj_obstruction`!)! -/
theorem freshOwnedH_inc_rc3_closed {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S)
    (ho : H o = some obj) (hrc3 : obj.hdr.rc = 3#32)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true)
    (hunref : ∀ p op, H p = some op → o ∉ op.pay.children) :
    FreshOwnedH H (H.incAtN o 1) S o :=
  freshOwnedH_of_incAtN_rc hwf hnd hfp ho (Or.inl (by rw [hrc3]; exact ⟨by decide, by decide⟩))
    hleaf hunref

theorem freshOwnedH_stuck_leaf_closed {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (hst : obj.hdr.rc = lkRcStuckSt)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    FreshOwnedH H (H.incAtN o 1) S o :=
  freshOwnedH_of_incAtN_stuck (stuckSubgraphH_of_leaf ho hst hleaf)

/-- **Remaining Boundary Theorem (Internal-Root Footprint Scope on `S := False`, independent of
`LkDecStep`):**
For ANY well-formed heap `H` containing a non-scalar leaf object `o` with `rc = 1#32` (such as an
internal root `lparams` or `lctx.head` hidden existentially inside `TcConcreteCastInvH`), the empty
caller footprint `S := fun _ => False` satisfies `LiveFootprint H S`, `LkDecDropSafe H S o`, and
`LkDecStep S o H (H.erase o)`, YET `¬ LkLiveObjAtH (H.erase o) o` — proving **independently of
`LkDecStep`** that `SF-D3` must still scope `S` to protect `R_loc ∪ cfg.R_env` (e.g. `R`-indexed
`invH`)! -/
theorem obstruct_internalRoot_drop_emptyS {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    (hwf : LkHeapWf H) (ho : H o = some obj) (hrc1 : obj.hdr.rc = 1#32)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    let S : BitVec 64 → Prop := fun _ => False
    LiveFootprint H S ∧ LkDecDropSafe H S o ∧ LkDecStep S o H (H.erase o) ∧
    ¬ LkLiveObjAtH (H.erase o) o := by
  intro S
  have hne0 : o ≠ 0#64 := (hwf o obj ho).1
  have hns : isTaggedScalar o = false := (hwf o obj ho).2
  have hfp : LiveFootprint H S := ⟨fun _ _ h _ => h.elim, fun _ h => h.elim⟩
  have hstep : LkDecStep S o H (H.erase o) := lkDecStep_of_free ho hrc1 (fun h => h)
  have hwl : LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S o H) 0 o obj
      (H.erase o) [] LkHeapMap.empty := by
    have go : ∀ (cs : List (BitVec 64)) (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
        (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) → P (H.erase o) [] LkHeapMap.empty →
        LkDecChildrenOomPost LkPersistMap.empty (H.erase o) [] LkHeapMap.empty cs P := by
      intro cs P hsc hP; induction cs with
      | nil => exact hP
      | cons c rest ih =>
        dsimp only [LkDecChildrenOomPost, LkDecChildOomPost]
        rcases hsc c List.mem_cons_self with rfl | hts
        · simpa using ih (fun x hx => hsc x (List.mem_cons_of_mem _ hx))
        · by_cases hc0 : c = 0#64
          · subst hc0; simpa using ih (fun x hx => hsc x (List.mem_cons_of_mem _ hx))
          · simp only [hc0, hts, ↓reduceIte, or_true]
            exact ih (fun x hx => hsc x (List.mem_cons_of_mem _ hx))
    exact go obj.pay.children _ hleaf ⟨rfl, rfl, hstep⟩
  have hdrop : LkDecDropSafe H S o :=
    Or.inr (Or.inr (Or.inr ⟨obj, 0, ho, by simp [lkRcIsLastRef, hrc1], hwl⟩))
  have hnotLive : ¬ LkLiveObjAtH (H.erase o) o := by
    rintro (rfl | hts | ⟨o', ho'⟩)
    · exact hne0 rfl
    · rw [hns] at hts; cases hts
    · simp [LkHeapMap.erase] at ho'
  exact ⟨hfp, hdrop, hstep, hnotLive⟩

/-! ## 4. Constructive Positive `Sort 0..8` (`0` `OmegaInaccessible`) Non-Empty-Heap Non-Vacuity -/

/-- `Spec.VEnv.empty` variant of `UnivTcWhnfDeepWpNv.nvCfg` (identical runtime/tc/state/pool/heap
addresses, `lkenv = {}`, paired with `nv_tcCastMeta_empty` at `InBound := fun k => k ≤ 8`!). -/
@[expose] def nvCastCfg : UnivTcWhnfDeepWpBase.WhnfRecCfg :=
  { UnivTcWhnfDeepWpNv.nvCfg with env := Spec.VEnv.empty }

/-- Constructive non-empty-heap `TcConcreteCastInvH nvCastCfg` witness (`p1 ≠ 0#64`, `.sort .zero`
at `p1`, `c0MultiHeapMod` real memory, `0` hypotheses!) transported cleanly from
`UnivTcWhnfDeepWpNv.nv_tcConcreteInvH_nonempty`. -/
theorem nv_tcConcreteCastInvH_nonempty :
    ∃ (p1 : BitVec 64) (mLive : Mem 64),
      let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
      let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
      p1 ≠ 0#64 ∧ H1 p1 = some UnivTcWhnfDeepWpNv.nvSort0Obj ∧ LiveExprIn H1 p1 (.sort .zero) ∧
      TcConcreteCastInvH nvCastCfg H1 Fr0 .empty [] 5 mLive := by
  obtain ⟨p1, mLive, hp1Ne, hH1, hdSort0, hmInv⟩ := UnivTcWhnfDeepWpNv.nv_tcConcreteInvH_nonempty
  let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
  let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
  refine ⟨p1, mLive, hp1Ne, hH1, hdSort0, UnivTcWhnfDeepWpBase.rcAdd1 (fun _ => 0) p1, ?_⟩
  rw [sep_emp]
  rcases hmInv with ⟨_, hwfH, hndH, hmpz, hmpzB, hNoSyn, hcs, hRlive,
    R_loc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cA, stRest,
    hrc, hRlocLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hm1⟩
  unfold VLCtx.empty LiveVLCtxChainIn at hlc
  exact ⟨.nil, hwfH, hndH, hmpz, hmpzB, hNoSyn, hcs, hRlive,
    R_loc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cA, stRest,
    hrc, hRlocLive, hfl, hlp, hrlp, (by unfold VLCtx.empty LiveVLCtxChainIn; exact hlc),
    hrlc, hdisjA, hm1⟩

/-- Concrete `nvCastCompiledΓ` identical to `UnivTcWhnfDeepWpNv.nvCompiledΓ` on all `40/40`
real compiled C0 specs and `18/21` algebraic externs, ordering the 2-arg OOM drops of
`lk_expr_mk_{const,app,proj}` in `[a, b]` order matching `LkHandlesSafe H S [a, b]`. -/
@[expose] def nvCastCompiledΓ : Env
  | "lk_expr_mk_const", [.bits 64, .bits 64, .bits 64], [.bits 64], (rt, nmP, lvls, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, lvls, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, lvls, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, nmP, ()) m K X ∨
      UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, nmP, ()) m K X
  | "lk_expr_mk_app", [.bits 64, .bits 64, .bits 64], [.bits 64], (rt, f, a, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, a, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, a, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, f, ()) m K X ∨ UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, f, ()) m K X
  | "lk_expr_mk_proj", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      (rt, nmP, _, e, ()), m, Q, X =>
    let K := fun _ m1 =>
      lkDecCoreSpec (rt, e, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X ∨
      UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, e, ()) m1 (fun _ m2 => Q (0#64, ()) m2) X
    lkDecCoreSpec (rt, nmP, ()) m K X ∨
      UnivTcWhnfDeepWpDecOom.lkDecExtUncondSpec (rt, nmP, ()) m K X
  | nm, as, bs, xs, m, Q, X => UnivTcWhnfDeepWpNv.nvCompiledΓ nm as bs xs m Q X

/-- All **40/40** real compiled C0 specs hold definitionally on `nvCastCompiledΓ`! -/
theorem nv_castCompiledSpecs : UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs nvCastCompiledΓ where
  has_inc := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_inc
  has_dec := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_dec
  has_setErr := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_setErr
  has_natSizeInBytes := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_natSizeInBytes
  has_checkNatSize := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_checkNatSize
  has_getCountArg := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_getCountArg
  has_tag := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_tag
  has_ctorGet := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_ctorGet
  has_getAppFn := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_getAppFn
  has_getAppNumArgs := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_getAppNumArgs
  has_u64VecAlloc := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_u64VecAlloc
  has_u64VecFillFwd := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_u64VecFillFwd
  has_u64VecFillRev := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_u64VecFillRev
  has_u64VecFree := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_u64VecFree
  has_nameEq := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_nameEq
  has_cinfoIsCtor := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cinfoIsCtor
  has_cinfoIsInduct := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cinfoIsInduct
  has_cinfoIsRec := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cinfoIsRec
  has_cinfoVal := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cinfoVal
  has_cinfoLparams := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cinfoLparams
  has_cvalName := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_cvalName
  has_ctorValInduct := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_ctorValInduct
  has_ctorValNparams := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_ctorValNparams
  has_ctorValNfields := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_ctorValNfields
  has_inductValCtors := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_inductValCtors
  has_inductValHasEta := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_inductValHasEta
  has_inductValHasLargeElim := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_inductValHasLargeElim
  has_recValRules := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValRules
  has_recValMajorInduct := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValMajorInduct
  has_recValMajorIdx := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValMajorIdx
  has_recValK := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValK
  has_recValNparams := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValNparams
  has_recValNmotives := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValNmotives
  has_recValNminors := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recValNminors
  has_recRuleNfields := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recRuleNfields
  has_recRuleRhs := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_recRuleRhs
  has_listHead := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_listHead
  has_listLength := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_listLength
  has_natToU64Sat := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_natToU64Sat
  has_box := UnivTcWhnfDeepWpNv.nv_compiledSpecs.has_box

/-- **Wave-E Closure of `obstruct_concreteRcBridge_unsat` (`nv_inc_triple_sort0_closed`):**
Iterating `H.incAtN p1 1` three times on `nv_tcConcreteCastInvH_nonempty`'s live leaf `p1` (starting
at `rc = 1#32` → `2#32` → `3#32` → `4#32`) produces `FreshOwnedH` at every step AND yields
`LkHandlesSafe H4 S1 [p1, p1, p1]` via `lkHandlesSafe_replicate_of_rcGt` (directly refuting the
former `not_lkHandlesSafe_triple_leaf` / `obstruct_concreteRcBridge_unsat`!). -/
theorem nv_inc_triple_sort0_closed :
    ∃ (p1 : BitVec 64),
      let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
      let H2 := H1.incAtN p1 1
      let H3 := H2.incAtN p1 1
      let H4 := H3.incAtN p1 1
      let S1 : BitVec 64 → Prop := HeapReach H1 (· = p1)
      FreshOwnedH H1 H2 S1 p1 ∧ FreshOwnedH H2 H3 S1 p1 ∧ FreshOwnedH H3 H4 S1 p1 ∧
      LkHandlesSafe H4 S1 [p1, p1, p1] := by
  obtain ⟨p1, _, _, hH1, hdSort0, hm1⟩ := nv_tcConcreteCastInvH_nonempty
  let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
  let H2 := H1.incAtN p1 1
  let H3 := H2.incAtN p1 1
  let H4 := H3.incAtN p1 1
  let S1 : BitVec 64 → Prop := HeapReach H1 (· = p1)
  have hwf1 : LkHeapWf H1 := (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hm1.choose_spec).2.1
  have hnd1 : LkHeapNoDanglingH H1 :=
    (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hm1.choose_spec).2.2.1
  have hfp1 : LiveFootprint H1 S1 :=
    liveFootprint_reach hnd1 fun _ h => h ▸ UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdSort0
  have hleaf1 : ∀ c ∈ UnivTcWhnfDeepWpNv.nvSort0Obj.pay.children,
      c = 0#64 ∨ isTaggedScalar c = true := fun c hc => by
    have : c = 1#64 := by simpa [UnivTcWhnfDeepWpNv.nvSort0Obj, LkObjPayload.children] using hc
    subst this; exact Or.inr (by decide)
  have hunref1 : ∀ p op, H1 p = some op → p1 ∉ op.pay.children := fun p op hp hm => by
    by_cases hpp : p = p1
    · subst p; dsimp only [H1] at hp; rw [hH1] at hp; cases hp
      rcases hleaf1 p1 hm with h0 | hsc
      · exact (hwf1 p1 _ hH1).1 h0
      · rw [(hwf1 p1 _ hH1).2] at hsc; cases hsc
    · simp [H1, LkHeapMap.insert, LkHeapMap.empty, hpp] at hp
  have hrc1 : lkRcGt 0 UnivTcWhnfDeepWpNv.nvSort0Obj.hdr.rc := by
    left; exact ⟨by decide, by decide⟩
  have hfr12 : FreshOwnedH H1 H2 S1 p1 :=
    freshOwnedH_of_incAtN_rc hwf1 hnd1 hfp1 hH1 hrc1 hleaf1 hunref1
  have hH2 : H2 p1 = some { UnivTcWhnfDeepWpNv.nvSort0Obj with
      hdr := lkIncRcN UnivTcWhnfDeepWpNv.nvSort0Obj.hdr 1 } := by
    dsimp only [H2, H1, LkHeapMap.incAtN]; rw [hH1]; simp [LkHeapMap.insert]
  have hwfInc : ∀ {Ha : LkHeapMap} {oa : LkHeapObj}, LkHeapWf Ha → Ha p1 = some oa →
      LkHeapWf (Ha.incAtN p1 1) := fun {Ha} {oa} hwfA hoA p x hx => by
    unfold LkHeapMap.incAtN at hx; rw [hoA] at hx
    by_cases hp : p = p1
    · subst p; exact hwfA p1 oa hoA
    · simp only [LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hwfA p x hx
  have hndInc : ∀ {Ha : LkHeapMap} {oa : LkHeapObj}, LkHeapNoDanglingH Ha → Ha p1 = some oa →
      LkHeapNoDanglingH (Ha.incAtN p1 1) := fun {Ha} {oa} hndA hoA p x hx q hq => by
    unfold LkHeapMap.incAtN at hx; rw [hoA] at hx
    have hqA : LkLiveObjAtH Ha q := by
      by_cases hp : p = p1
      · subst p; simp only [LkHeapMap.insert, ↓reduceIte] at hx; cases hx; exact hndA p1 oa hoA q hq
      · simp only [LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hndA p x hx q hq
    exact hqA.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := (lkHeapExt_of_incAtN Ha p1).1 q oq trivial hoq
      Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hunrefInc : ∀ {Ha : LkHeapMap} {oa : LkHeapObj},
      (∀ p op, Ha p = some op → p1 ∉ op.pay.children) → Ha p1 = some oa →
      ∀ p op, (Ha.incAtN p1 1) p = some op → p1 ∉ op.pay.children :=
    fun {Ha} {oa} hU hoA p op hp => by
      unfold LkHeapMap.incAtN at hp; rw [hoA] at hp
      by_cases hpp : p = p1
      · subst p; simp only [LkHeapMap.insert, ↓reduceIte] at hp; cases hp; exact hU p1 oa hoA
      · simp only [LkHeapMap.insert, hpp, ↓reduceIte] at hp; exact hU p op hp
  have hwf2 := hwfInc hwf1 hH1
  have hnd2 := hndInc hnd1 hH1
  have hfp2 := liveFootprint_mono_on hfp1 hfr12.1.1
  have hunref2 := hunrefInc hunref1 hH1
  have hrc2 : lkRcGt 1 (lkIncRcN UnivTcWhnfDeepWpNv.nvSort0Obj.hdr 1).rc :=
    lkRcGt_succ_of_incRcN hrc1
  have hfr23 : FreshOwnedH H2 H3 S1 p1 :=
    freshOwnedH_of_incAtN_rc hwf2 hnd2 hfp2 hH2
      (hrc2.elim (fun ⟨h, u⟩ => Or.inl ⟨Nat.lt_trans Nat.zero_lt_one h, u⟩) Or.inr)
      hleaf1 hunref2
  have hH3 : H3 p1 = some { UnivTcWhnfDeepWpNv.nvSort0Obj with
      hdr := lkIncRcN (lkIncRcN UnivTcWhnfDeepWpNv.nvSort0Obj.hdr 1) 1 } := by
    dsimp only [H3, LkHeapMap.incAtN]; rw [hH2]; simp [LkHeapMap.insert]
  have hwf3 := hwfInc hwf2 hH2
  have hnd3 := hndInc hnd2 hH2
  have hfp3 := liveFootprint_mono_on hfp2 hfr23.1.1
  have hunref3 := hunrefInc hunref2 hH2
  have hrc3 : lkRcGt 2 (lkIncRcN (lkIncRcN UnivTcWhnfDeepWpNv.nvSort0Obj.hdr 1) 1).rc :=
    lkRcGt_succ_of_incRcN hrc2
  have hfr34 : FreshOwnedH H3 H4 S1 p1 :=
    freshOwnedH_of_incAtN_rc hwf3 hnd3 hfp3 hH3
      (hrc3.elim (fun ⟨h, u⟩ => Or.inl ⟨Nat.lt_trans (by decide) h, u⟩) Or.inr)
      hleaf1 hunref3
  have hH4 : H4 p1 = some { UnivTcWhnfDeepWpNv.nvSort0Obj with
      hdr := lkIncRcN (lkIncRcN (lkIncRcN UnivTcWhnfDeepWpNv.nvSort0Obj.hdr 1) 1) 1 } := by
    dsimp only [H4, LkHeapMap.incAtN]; rw [hH3]; simp [LkHeapMap.insert]
  have hSafe3 : LkHandlesSafe H4 S1 [p1, p1, p1] :=
    lkHandlesSafe_replicate_of_rcGt 3 hH4 (lkRcGt_succ_of_incRcN hrc3)
  exact ⟨p1, hfr12, hfr23, hfr34, hSafe3⟩

/-- **Constructive Positive `Sort 0..8` (`0` `OmegaInaccessible`, `0` abstract hypotheses!)
Non-Empty-Heap Non-Vacuity Witness:**
On the concrete live `c0MultiHeapMod` heap `H1 = { p1 ↦ nvSort0Obj }` (`p1 ≠ 0#64`, `.sort .zero`,
`InBound := fun k => k ≤ 8` via `nv_tcCastMeta_empty`), fires the REAL compiled C0 specs of
`leanTcReduceNatSpec`, `leanTcQuotReduceRecSpec`, `leanTcInductiveReduceRecSpec`, and
`leanTcReduceProjCoreSpec` positively over `nvCastCompiledΓ` (`40/40` compiled C0 specs)! -/
theorem nv_positive_sort08_direct_zero_hyp :
    ∃ (budC : VBudget) (p1 : BitVec 64) (mLive : Mem 64),
      let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
      let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
      p1 ≠ 0#64 ∧
      TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) ∧
      denVOfHC (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0)
        H1 .empty p1 (.sort .zero) ∧
      TcConcreteCastInvH nvCastCfg H1 Fr0 .empty [] 5 mLive ∧
      leanTcReduceNatSpec nvCastCompiledΓ (nvCastCfg.rt, nvCastCfg.tc, p1, ()) mLive
        (fun res m' => res = (true, false, 0#64, 0#32, ()) ∧ m' = mLive)
        (fun _ _ _ _ => False) ∧
      leanTcQuotReduceRecSpec nvCastCompiledΓ (nvCastCfg.rt, nvCastCfg.tc, p1, ()) mLive
        (fun res m' => res = (true, false, 0#64, 0#32, ()) ∧ m' = mLive)
        (fun _ _ _ _ => False) ∧
      leanTcInductiveReduceRecSpec nvCastCompiledΓ
        (nvCastCfg.rt, nvCastCfg.tc, p1, false, false, ()) mLive
        (fun res m' => res = (true, false, 0#64, 0#32, ()) ∧ m' = mLive)
        (fun _ _ _ _ => False) ∧
      leanTcReduceProjCoreSpec nvCastCompiledΓ
        (nvCastCfg.rt, nvCastCfg.tc, p1, 1#64, 0#64, ()) mLive
        (fun res m' => res = (true, false, 0#64, 0#32, ()) ∧ m' = mLive)
        (fun _ _ _ _ => False) := by
  obtain ⟨budC, hmE⟩ := nv_tcCastMeta_empty
  obtain ⟨p1, mLive, hp1Ne, hH1, hdSort0, hmCast⟩ := nv_tcConcreteCastInvH_nonempty
  obtain ⟨R, hmR⟩ := hmCast
  have hsortT : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (fun _ => rfl) (by decide)
  have hden0 : denVOfHC (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} []
      (fun _ => 0) (LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj) .empty p1
      (.sort .zero) :=
    ⟨.sort .zero, hdSort0, rfl, trExprCohSub_of_noProj trivial, .sort rfl⟩
  refine ⟨budC, p1, mLive, hp1Ne, hmE, hsortT, hden0, ⟨R, hmR⟩, ?_, ?_, ?_, ?_⟩
  · -- `leanTcReduceNatSpec` on `p1 = Sort 0` (`nargs = 0 ≠ 1, 2`)
    dsimp only [leanTcReduceNatSpec]
    refine cCall_intro (nv_castCompiledSpecs.has_getAppNumArgs _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppNumArgs hmR hdSort0 fun n hn => ?_))
    obtain ⟨hdE, args, hsp, hlen, _⟩ := hn
    have hnil : args = [] := by
      cases hrev : args.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hrev
      | cons a init =>
        have hEq : args = init.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hEq, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at hsp; simp [lkMkAppSpine] at hsp
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hlen, hnil]; rfl)
    subst hn0; simp
  · -- `leanTcQuotReduceRecSpec` on `p1 = Sort 0` (`tag = 3 ≠ 4`)
    dsimp only [leanTcQuotReduceRecSpec]
    refine cCall_intro (nv_castCompiledSpecs.has_getAppFn _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppFn hmR hdSort0 fun fn hfn => ?_))
    obtain ⟨hdE, args, hsp, hdFn, _, _⟩ := hfn
    have hnil : args = [] := by
      cases hrev : args.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hrev
      | cons a init =>
        have hEq : args = init.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hEq, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at hsp; simp [lkMkAppSpine] at hsp
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
    rcases hdFn with ⟨_, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine cCall_intro (nv_castCompiledSpecs.has_tag _ _ _ _
        (UnivTcWhnfDeepWpInst.tcConcreteInvH_tag hmR ho ?_))
      have hne4 : o.hdr.tag.setWidth 32 ≠ 4#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_setWidth, ht] at h1
      simp [hne4]
    · cases hp
  · -- `leanTcInductiveReduceRecSpec` on `p1 = Sort 0` (`tag = 3 ≠ 4`)
    dsimp only [leanTcInductiveReduceRecSpec]
    refine cCall_intro (nv_castCompiledSpecs.has_getAppFn _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppFn hmR hdSort0 fun fn hfn => ?_))
    obtain ⟨hdE, args, hsp, hdFn, _, _⟩ := hfn
    have hnil : args = [] := by
      cases hrev : args.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hrev
      | cons a init =>
        have hEq : args = init.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hEq, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at hsp; simp [lkMkAppSpine] at hsp
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
    rcases hdFn with ⟨_, ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine cCall_intro (nv_castCompiledSpecs.has_tag _ _ _ _
        (UnivTcWhnfDeepWpInst.tcConcreteInvH_tag hmR ho ?_))
      have hne4 : o.hdr.tag.setWidth 32 ≠ 4#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_setWidth, ht] at h1
      simp [hne4]
    · cases hp
  · -- `leanTcReduceProjCoreSpec` on `p1 = Sort 0` (`tag = 3 ≠ 9`, `nargs = 0`, `tag = 3 ≠ 4`)
    dsimp only [leanTcReduceProjCoreSpec, leanTcReduceProjCoreBody, collectAppArgsSpec]
    refine cCall_intro (nv_castCompiledSpecs.has_tag _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_tag hmR hH1 ?_))
    have htag3 : UnivTcWhnfDeepWpNv.nvSort0Obj.hdr.tag.setWidth 32 = 3#32 := by decide
    rw [htag3]; simp only [show (3#32 : BitVec 32) ≠ 9#32 by decide, ↓reduceIte]
    refine cCall_intro (nv_castCompiledSpecs.has_getAppNumArgs _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_getAppNumArgs hmR hdSort0 fun n hn => ?_))
    obtain ⟨hdE, args, hsp, hlen, _⟩ := hn
    have hnil : args = [] := by
      cases hrev : args.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hrev
      | cons a init =>
        have hEq : args = init.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hEq, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at hsp; simp [lkMkAppSpine] at hsp
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hlen, hnil]; rfl)
    subst hn0; simp only [↓reduceIte, hp1Ne]
    refine cCall_intro (nv_castCompiledSpecs.has_tag _ _ _ _
      (UnivTcWhnfDeepWpInst.tcConcreteInvH_tag hmR hH1 ?_))
    rw [htag3]; dsimp only; rw [ite_eq_left (by decide)]
    refine cCall_intro (nv_castCompiledSpecs.has_u64VecFree _ _ _ _ ?_)
    dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine cCall_intro (nv_castCompiledSpecs.has_dec _ _ _ _ ?_)
    exact Or.inl (Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact ⟨trivial, rfl⟩))

private def nvWireEnv : Env := fun _ _ _ _ _ _ _ => True

private def nvWireLowerExtH {budC : VBudget} :
    WhnfCastBLowerExtH ConcreteCastBFrame (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvCastCfg.rt nvCastCfg.pool
      nvCastCfg.st nvCastCfg.tc (TcConcreteCastInvH nvCastCfg) nvWireEnv where
  VecBuf := concreteVecBuf
  vecBuf_nil := fun Fr => ⟨0, fun h => absurd rfl h,
    by simp [UnivTcWhnfDeepWpBase.bufA], by simp [UnivTcWhnfDeepWpBase.bufF]⟩
  vecBuf_rd64 := fun {H Fr Fr1 Δ lps k data ptrs m} hbuf hm hd0 {i} hi => by
    obtain ⟨capB, _, hA, hF⟩ := hbuf; obtain ⟨R, hmR⟩ := hm; rw [hA, hF] at hmR
    exact UnivTcWhnfDeepWpBase.bufF_rd64 hmR hd0 hi
  vecBuf_swap := fun {Fr Fr1 Fr2 d1 p1 d2 p2} hb1 hb2 hd1 H Δ lps k m hm => by
    obtain ⟨c1, htok1, hA1, hF1⟩ := hb1; obtain ⟨c2, htok2, hA2, hF2⟩ := hb2
    have hAsw := bufA_swap_all Fr.A d1 c1 d2 c2 hd1 fun hd2 => (hA1 ▸ htok2 hd2).1
    have htok2' : UnivTcWhnfDeepWpBase.BufTok Fr.A d2 c2 p2 := fun hd2 => by
      have ⟨hnone, h16, h8, hlt⟩ := hA1 ▸ htok2 hd2
      have hne : d2 ≠ d1 := fun h => by
        subst h; simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at hnone
      simp only [UnivTcWhnfDeepWpBase.bufA, hd1, ↓reduceIte, AllocMap.insert, hne] at hnone
      exact ⟨hnone, h16, h8, hlt⟩
    have htok1' : UnivTcWhnfDeepWpBase.BufTok (UnivTcWhnfDeepWpBase.bufA Fr.A d2 c2) d1 c1 p1 := by
      intro _; have ⟨hnone, h16, h8, hlt⟩ := htok1 hd1
      by_cases hd2 : d2 = 0#64
      · simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte]; exact ⟨hnone, h16, h8, hlt⟩
      · have hne : d1 ≠ d2 := fun h => by
          have := (hA1 ▸ htok2 hd2).1
          subst h; simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at this
        simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte, AllocMap.insert, hne]
        exact ⟨hnone, h16, h8, hlt⟩
    let Fr1' : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr.A d2 c2, UnivTcWhnfDeepWpBase.bufF d2 c2 p2 Fr.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr.hFr htok2'⟩
    let Fr2' : ConcreteCastBFrame :=
      ⟨UnivTcWhnfDeepWpBase.bufA Fr1'.A d1 c1, UnivTcWhnfDeepWpBase.bufF d1 c1 p1 Fr1'.F,
        UnivTcWhnfDeepWpBase.lkExtFramed_bufF Fr1'.hFr htok1'⟩
    refine ⟨Fr1', Fr2', ⟨c2, htok2', rfl, rfl⟩, ⟨c1, htok1', rfl, rfl⟩, ?_, ?_⟩
    · obtain ⟨R, hmR⟩ := hm; rw [hA2, hA1, hF2, hF1] at hmR
      refine ⟨R, ?_⟩; dsimp only [Fr2', Fr1']; rw [← hAsw]
      exact sep_mono_r_all hmR fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mp h
    · intro H' m' ⟨R, hmR'⟩; refine ⟨R, ?_⟩; rw [hA2, hA1, hF2, hF1, hAsw]
      exact sep_mono_r_all hmR' fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mpr h
  inv_wf := fun ⟨_, hmR⟩ => (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hmR).2.1
  inv_noDangling := fun ⟨_, hmR⟩ => (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hmR).2.2.1
  inv_ptrs := fun _ _ _ _ _ _ ⟨_, hmR⟩ =>
    let ⟨R1, R2, R3, R4, h1, h2, h3, h4⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_ptrs hmR
    ⟨nvCastCfg.envP, R1, R2, R3, R4, h1, h2, h3, h4⟩
  inv_err := fun _ _ _ _ _ _ ⟨_, hmR⟩ => UnivTcWhnfDeepWpInstBase.tcConcreteInvH_err hmR
  inv_rec_exit := fun _ _ _ _ _ _ ⟨R, hmR⟩ =>
    let ⟨rd, Re, hmr, hupd⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_rec_exit hmR
    ⟨rd, Re, hmr, fun m' hm' => ⟨R, hupd m' hm'⟩⟩
  inv_nat_depth := fun _ _ _ _ _ _ ⟨R, hmR⟩ =>
    let ⟨nd, Re, hmn, hupd⟩ := UnivTcWhnfDeepWpInstBase.tcConcreteInvH_nat_depth hmR
    ⟨nd, Re, hmn, fun w m' hm' => ⟨R, hupd w m' hm'⟩⟩
  inv_nat_max := fun _ _ _ _ _ _ ⟨_, hmR⟩ => UnivTcWhnfDeepWpInstBase.tcConcreteInvH_nat_max hmR
  inc_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  dec_drop_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  dec_one_ok := fun _ _ _ _ _ _ _ _ _ => trivial
  setErr_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  mapInsert_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  natSizeInBytes_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  checkNatSize_ok := fun _ _ _ _ _ _ _ _ _ _ => trivial
  getCountArg_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  tag_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  getAppFn_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  u64VecAlloc_ok := fun _ _ _ _ _ _ _ _ _ _ => trivial
  u64VecFillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  u64VecFillRev_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  envFindRt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cinfoIsCtor_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cinfoIsRec_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  cvalName_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  ctorValInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  ctorValNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  ctorValNfields_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  inductValCtors_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  inductValHasEta_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  inductValHasLargeElim_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValRules_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValGetMajorInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValGetMajorIdx_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValK_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValNmotives_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recValNminors_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recRuleNfields_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  recRuleRhs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  getRecRuleFor_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  isCtorApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  isQuotName_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  listHead_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  listLength_ok := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  box_ok := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprToNatVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  nameIsNatOp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  reduceNatBinop_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  natSucc_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  litMkNat_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprMkLit_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  strLitToCtor_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  natLitToCtor_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprMkConst_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprMkApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprMkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  mkAppSlice_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  applyRevArgs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprInstantiate_ok :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exprInstLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- **Structural-Wiring Non-Vacuity Witness (`0` abstract hypotheses, `0` `False → ...`!):**
Matching `UnivTcFullCicSound.lean:1436`'s `nvTopEnv` structural-wiring pattern, inhabits ALL `13/13`
fields of `TcLowerDeepWhnfCastBPartH` directly via `tcLowerDeepWhnfCastBPartH_of_lower` on the
concrete non-empty `c0MultiHeapMod` `Sort 0` heap `H1 = { p1 ↦ nvSort0Obj }` + `TcConcreteCastInvH`
+ `nv_tcCastMeta_empty` (`InBound := fun k => k ≤ 8`, `0` `OmegaInaccessible`) +
`whnfRecCicRulesCastB_empty` (`0` `BetaOneSoundCastB`!) + abstract `nvWireEnv`!
(For compiled C0 spec execution with `0` abstract mocks, see `nv_positive_sort08_direct_zero_hyp`.)
-/
theorem nv_tcLowerDeepWhnfCastBPartH_structural_wiring :
    ∃ (budC : VBudget) (p1 : BitVec 64) (mLive : Mem 64) (Γext : Env),
      let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
      let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
      TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      WhnfRecCicRulesCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) ∧
      TcLowerDeepWhnfCastBPartH ConcreteCastBFrame (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvCastCfg.rt nvCastCfg.pool
        nvCastCfg.st nvCastCfg.tc (TcConcreteCastInvH nvCastCfg) Γext ∧
      p1 ≠ 0#64 ∧ TcConcreteCastInvH nvCastCfg H1 Fr0 .empty [] 5 mLive ∧
      LiveFootprint H1 (HeapReach H1 (· = p1)) ∧
      denVOfHC (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} []
        (fun _ => 0) H1 .empty p1 (.sort .zero) ∧
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) := by
  obtain ⟨budC, hmE⟩ := nv_tcCastMeta_empty
  have hr := whnfRecCicRulesCastB_empty (v := fun _ => 0) hmE
  have hpart := tcLowerDeepWhnfCastBPartH_of_lower hmE hr (nvWireLowerExtH (budC := budC))
  obtain ⟨p1, mLive, hp1Ne, _, hdSort0, hmCast⟩ := nv_tcConcreteCastInvH_nonempty
  let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
  let S1 : BitVec 64 → Prop := HeapReach H1 (· = p1)
  have hnd1 : LkHeapNoDanglingH H1 :=
    (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hmCast.choose_spec).2.2.1
  have hfp1 : LiveFootprint H1 S1 :=
    liveFootprint_reach hnd1 fun _ h => h ▸ UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdSort0
  have hden0 : denVOfHC (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} []
      (fun _ => 0) H1 .empty p1 (.sort .zero) :=
    ⟨.sort .zero, hdSort0, rfl, trExprCohSub_of_noProj trivial, .sort rfl⟩
  have hsortT : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (fun _ => rfl) (by decide)
  exact ⟨budC, p1, mLive, nvWireEnv, hmE, hr, hpart, hp1Ne, hmCast, hfp1, hden0, hsortT⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 TcLowerDeepWhnfCastBPartH
#assert_std3 tcLowerDeepWhnfCastBPartH_of_lower
#assert_std3 TcLowerDeepInferCastBPartH
#assert_std3 tcLowerDeepInvH_of_infer_and_whnfCastB
#assert_std3 tcLowerDeepInvH_of_infer_and_whnfCastB_unbounded
#assert_std3 ConcreteCastBFrame
#assert_std3 TcConcreteCastInvH
#assert_std3 concreteVecBuf
#assert_std3 TcConcreteRcBridge
#assert_std3 WhnfCastBAlgExt
#assert_std3 whnfCastBLowerExtH_of_compiled
#assert_std3 tcLowerDeepWhnfCastBPartH_of_compiled
#assert_std3 betaOneSoundCastB_of_wfStd3CastB_piDom
#assert_std3 betaOneSoundCastB_empty_of_piDom
#assert_std3 obstruct_lam_inv_quot_sort8
#assert_std3 freshOwnedH_inc_rc3_closed
#assert_std3 freshOwnedH_stuck_leaf_closed
#assert_std3 obstruct_internalRoot_drop_emptyS
#assert_std3 nvCastCfg
#assert_std3 nv_tcConcreteCastInvH_nonempty
#assert_std3 nvCastCompiledΓ
#assert_std3 nv_castCompiledSpecs
#assert_std3 nv_inc_triple_sort0_closed
#assert_std3 nv_positive_sort08_direct_zero_hyp
#assert_std3 nv_tcLowerDeepWhnfCastBPartH_structural_wiring

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
