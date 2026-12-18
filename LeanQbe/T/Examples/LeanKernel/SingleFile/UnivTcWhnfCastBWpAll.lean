/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
     directly produces `UnivTcFullCicCic2.TcLowerDeepInvH`, machine-checking 100% signature
     compatibility with `SF-C2`!
2. **Concrete Compiled-C0 Instantiation on `TcConcreteCastInvH`**:
   - Reuses `38/40` real compiled C0 specs from `UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs`
     unconditionally on `TcConcreteCastInvH` (`LkRcAcc` + `LkTwoZoneExtInv` + `lkWhnfCacheMem`),
     explicitly isolating the 2 RC-ownership externs (`TcConcreteRcBridge`) and 21 algebraic
     externs (`WhnfCastBAlgExt`) awaiting `SF-D3`'s generalized `LkDecStep` + `R`-indexed
     internal-root footprint protection (`R_loc ∪ cfg.R_env ⊆ S`).
3. **6 Machine-Checked Boundary Obstruction Theorems**:
   - `obstruct_toCnstrWhenK_sort7_without_inferSort`: `Sort 7 : Sort 8` under `InBound := (· ≤ 8)`
     falsifies `TcInferPreCastB ... true`, proving `TcCalleeLkInferSortH` is necessary.
   - `obstruct_toCnstrWhenK_isDefEq_res3`: concrete `Γbad` returning `3#32` satisfies
     `TcCalleeLkIsDefEqH` yet triggers `deq = true` in `recIsDefEqExt`, proving `LkIsDefEqRet012H`
     (satisfied by `cWrapExpB`) / `TcCalleeLkIsDefEqTriH` is necessary.
   - `obstruct_freshOwnedH_inc_rc3`: under `UnivTcDefEqDeltaWpBase.LkDecStep` (`lkRcGt 2 → 1`),
     `FreshOwnedH H (H.incAtN o 1) S o` is provably `False` for any live non-scalar `rc = 3` leaf.
   - `obstruct_concreteRcBridge_unsat`: proves `¬ TcConcreteRcBridge nvCastCfg nvCastCompiledΓ`
     (iterating `inc_ok` 3 times yields `¬ LkHandlesSafe H4 S1 [p1, p1, p1]`).
   - `obstruct_internalRoot_drop_emptyS`: proves independently of `LkDecStep` that `S := False`
     allows dropping an `rc = 1` internal root (`lparams`/`lctx.head`), necessitating `SF-D3`'s
     `R`-indexed `invH` (`R_loc ∪ cfg.R_env ⊆ S`).
   - `obstruct_betaOneSoundCastB_unsat`: proves `¬ BetaOneSoundCastB (fun k => k ≤ 8) budC
     Spec.VEnv.empty (fun _ _ _ _ _ _ => False) (fun _ => 0)` (due to `IsDefEqCastB`'s
     unrestricted `proj_coherence_prop`), motivating `whnf_core_app_castB_betaSafe_wp`!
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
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
(under `hSortBound` + `hRet012` for Fields 11–12's unpatched `SF-C2` signatures)! -/
theorem tcLowerDeepInvH_of_infer_and_whnfCastB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hInfP : TcLowerDeepInferCastBPartH Frame InBound bud env oc lkenv v okV
      rt pool st tc invH Γext)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hbeta : BetaOneSoundCastB InBound bud env oc v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hSortBound : ∀ {H0 Fr0 Δ0 lps0 k0 m0 p eE uE u'}, invH H0 Fr0 Δ0 lps0 k0 m0 →
      LiveExprIn H0 p eE → lkStripMData eE = .sort uE → lkLevelToVLevel lps0 uE = some u' →
      InBound (u'.eval v + 2))
    (hRet012 : ∀ {Γc}, ExtSub Γext Γc → LkIsDefEqRet012H tc Γc) :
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
    exact mk_nullary_cnstr_castB_wp hr hl hext
  expand_eta_struct_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact expand_eta_struct_castB_wp hmE hr hl hext
  to_cnstr_when_K_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact to_cnstr_when_K_castB_wp hmE hr hl hext hSortBound (hRet012 hext)
  to_cnstr_when_structure_realizes := fun {_} hext => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hfp hSiv hSe hIv hd
    exact to_cnstr_when_structure_castB_wp hmE hr hl hext hm hfp hSiv hSe hIv hd
      (fun h1 h2 => hSortBound hm hd.choose_spec.1 h1 h2)
  induct_rec_realizes := fun {_} hext => induct_rec_castB_wp hmE hr hl hext

/-- Unbounded (`InBound := fun _ => True`) corollary discharging `hSortBound` unconditionally! -/
theorem tcLowerDeepInvH_of_infer_and_whnfCastB_unbounded
    {Frame bud env oc lkenv v okV rt pool st tc invH Γext}
    (hInfP : TcLowerDeepInferCastBPartH Frame (fun _ => True) bud env oc lkenv v okV
      rt pool st tc invH Γext)
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB (fun _ => True) bud env oc lkenv v)
    (hbeta : BetaOneSoundCastB (fun _ => True) bud env oc v)
    (hl : WhnfCastBLowerExtH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext)
    (hRet012 : ∀ {Γc}, ExtSub Γext Γc → LkIsDefEqRet012H tc Γc) :
    TcLowerDeepInvH Frame (fun _ => True) bud env oc lkenv v okV rt pool st tc invH Γext :=
  tcLowerDeepInvH_of_infer_and_whnfCastB hInfP hmE hr hbeta hl (fun _ _ _ _ => trivial) hRet012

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

private theorem lkRcGt_of_incRcN {n : Nat} {h : LeanObjHdr} (hgt : lkRcGt n h.rc) :
    lkRcGt n (lkIncRcN h 1).rc := by
  unfold lkIncRcN
  rcases hgt with ⟨hlt, hub⟩ | hst
  · have hne0 : h.rc ≠ 0#32 := fun h0 => by rw [h0] at hlt; simp at hlt
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hub]
    by_cases h1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left h1]; left
      have hmod : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        simp [BitVec.toNat_ofNat]; omega
      rw [hmod]; omega
    · rw [ite_eq_right h1]; exact Or.inr rfl
  · rw [hst]
    have hne0 : lkRcStuckSt ≠ 0#32 := by decide
    have hge : ¬ lkRcStuckSt.toNat < 2 ^ 31 := by decide
    have hle : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hge, hle]
    exact Or.inr hst

private theorem lkHeapExt_of_incAtN (H : LkHeapMap) (o : BitVec 64) :
    LkHeapExt H (H.incAtN o 1) := by
  refine ⟨lkHeapLe_of_incAtN H o 1, fun p obj obj' n hp hp' hrc => ?_⟩
  unfold LkHeapMap.incAtN at hp'
  cases ho : H o with
  | none => rw [ho] at hp'; dsimp only at hp'; rw [hp] at hp'; cases hp'; exact hrc
  | some oo =>
    rw [ho] at hp'
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte] at hp'; rw [hp] at ho
      cases ho; cases hp'; exact lkRcGt_of_incRcN hrc
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; exact hrc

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

/-! ## 3. Machine-Checked Boundary Obstruction Theorems (`6/6`) -/

/-- **Obstruction 1 (`Sort 7` without `TcCalleeLkInferSortH`):**
Under `InBound := fun k => k ≤ 8`, `Sort 7` IS well-typed (`HasTypeCastB ... (.sort 7) (.sort 8)`,
since `7 + 1 ≤ 8`), YET `TcInferPreCastB (fun k => k ≤ 8) ... true (.sort 7)` is **`False`**
(`¬ (7 + 2 ≤ 8)`). Thus `to_cnstr_when_{K,structure}_castB_sortSafe_wp` genuinely require
`TcCalleeLkInferSortH` (`rank2_lkInfer_sort_ltH` in `SF-C2`) at `Sort 0..8`! -/
theorem obstruct_toCnstrWhenK_sort7_without_inferSort :
    ∃ budC,
      let v7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      let l7 : LkLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [] (.sort v7) (.sort (.succ v7)) ∧
      ¬ TcInferPreCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}
          [] (fun _ => 0) .empty true (.sort l7) := by
  obtain ⟨budC, _⟩ := nv_tcCastMeta_empty
  let v7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let l7 : LkLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hwf7 : v7.WF 0 := by trivial
  have hev7 : v7.eval (fun _ => 0) = 7 := rfl
  have htr7 : lkLevelToVLevel [] l7 = some v7 := rfl
  refine ⟨budC, .sortDF hwf7 hwf7 (fun _ => rfl) (by rw [hev7]; omega), fun hpre => ?_⟩
  have h9 := (hpre.2 rfl).2 l7 v7 rfl htr7
  rw [hev7] at h9; omega

/-- **Obstruction 2 (`TcCalleeLkIsDefEqH` `res = 3#32` Gap in `EngineWpRecursor.recIsDefEqExt`):**
An adversarial `Γbad` whose `"lk_tc_is_def_eq"` always returns `res = 3#32` satisfies
`UnivTcFullCicCic2.TcCalleeLkIsDefEqH` vacuously (`3#32 = 1#32` is `False`!), yet drives
`EngineWpRecursor.recIsDefEqExt` into `onOk true` (`3#32 ≠ 2#32` and `decide (3#32 ≠ 0#32) = true`)
on ANY inputs — proving `TcCalleeLkIsDefEqTriH` (or `LkIsDefEqRet012H`, trivially satisfied by
`cWrapExpB`) is mathematically necessary for `leanTcToCnstrWhenKSpec`! -/
theorem obstruct_toCnstrWhenK_isDefEq_res3
    {Frame InBound bud env oc lkenv tc invH k lps v} :
    let Γbad : Env := fun nm as bs _ m Q _ =>
      match nm, as, bs, Q with
      | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32], Q => Q (3#32, ()) m
      | _, _, _, _ => False
    TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γbad k lps v ∧
    ∀ (t s : BitVec 64) (m : Mem 64) (onErr : BitVec 32 → Mem 64 → Prop)
      (onOk : Bool → Mem 64 → Prop),
      onOk true m → recIsDefEqExt Γbad tc t s onErr onOk m := by
  intro Γbad
  refine ⟨?_, ?_⟩
  · intro H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q' hm _ _ _ _ _ _ _ _ _ _ _ _ hQ
    exact hQ 3#32 H0 m' (borrowStepH_refl_b S0 H0) hm fun h => by cases h
  · intro t s m onErr onOk hok
    dsimp only [recIsDefEqExt]; refine cCall_intro ?_; simpa [Γbad] using hok

private theorem lkDecChildrenOomPost_scalars_eq {H_p : LkPersistMap} :
    ∀ (cs : List (BitVec 64)) {H Q Hq : _} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) →
      LkDecChildrenOomPost H_p H Q Hq cs P → P H Q Hq
  | [], _, _, _, _, _, h => h
  | c :: cs, H, Q, Hq, P, hsc, h => by
    have hc : c = 0#64 ∨ isTaggedScalar c = true := hsc c List.mem_cons_self
    have h1 : LkDecChildrenOomPost H_p H Q Hq cs P := by
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost] at h
      rcases hc with rfl | hts
      · simpa using h
      · by_cases hc0 : c = 0#64
        · subst hc0; simpa using h
        · simp only [hc0, hts, ↓reduceIte, or_true] at h; exact h
    exact lkDecChildrenOomPost_scalars_eq cs (fun x hx => hsc x (List.mem_cons_of_mem _ hx)) h1

/-- Any non-scalar leaf object `o ∈ S` in ANY well-formed heap `H` falsifies
`LkHandlesSafe H S [o, o, o]` unconditionally under `UnivTcDefEqDeltaWpBase.LkDecStep`
(independently of `obj.hdr.rc`, since `LkDecStep` allows `rc → 2 → 1` followed by `LkDecDropSafe`
failing at `rc = 1` on `o ∈ S`)! -/
private theorem not_lkHandlesSafe_triple_leaf {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} {obj : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hSo : S o) (ho : H o = some obj)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    ¬ LkHandlesSafe H S [o, o, o] := by
  intro hSafe3
  have hne0 : o ≠ 0#64 := (hwf o obj ho).1
  have hns : isTaggedScalar o = false := (hwf o obj ho).2
  let mkObj (rc : BitVec 32) : LkHeapObj := { obj with hdr := { obj.hdr with rc := rc } }
  let mkH (rc : BitVec 32) : LkHeapMap := H.insert o (mkObj rc)
  have hwfMk : ∀ rc, LkHeapWf (mkH rc) := fun rc p x hx => by
    by_cases hp : p = o
    · rw [hp] at hx ⊢; simp only [mkH, LkHeapMap.insert, ↓reduceIte] at hx; cases hx
      exact hwf o obj ho
    · simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hwf p x hx
  have hndMk : ∀ rc, LkHeapNoDanglingH (mkH rc) := fun rc p x hx q hq => by
    have hqH : LkLiveObjAtH H q := by
      by_cases hp : p = o
      · rw [hp] at hx; simp only [mkH, LkHeapMap.insert, ↓reduceIte] at hx; cases hx
        exact hnd o obj ho q hq
      · simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hnd p x hx q hq
    exact hqH.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ => by
      by_cases hqo : q = o
      · rw [hqo]; exact Or.inr (Or.inr ⟨mkObj rc, by simp [mkH, LkHeapMap.insert]⟩)
      · exact Or.inr (Or.inr ⟨oq, by simp [mkH, LkHeapMap.insert, hqo, hoq]⟩)
  have hst1 : LkDecStep (HeapReach H (fun p => S p ∨ ∃ x ∈ [o, o], p = x))
      o H (mkH 2#32) := by
    refine ⟨fun p x _ hx => ?_, fun p o0 o' h0 h' => ?_, fun p x hx hnr => ?_, fun o0 h0 _ => ?_⟩
    · by_cases hp : p = o
      · rw [hp] at hx ⊢; rw [ho] at hx; cases hx
        exact ⟨mkObj 2#32, by simp [mkH, LkHeapMap.insert], rfl, rfl, rfl, rfl⟩
      · exact ⟨x, by simp [mkH, LkHeapMap.insert, hp, hx], rfl, rfl, rfl, rfl⟩
    · by_cases hp : p = o
      · rw [hp] at h0 h'; rw [ho] at h0
        simp only [mkH, LkHeapMap.insert, ↓reduceIte] at h'; cases h0; cases h'; rfl
      · simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at h'; rw [h0] at h'; cases h'; rfl
    · have hp : p ≠ o := fun h => hnr (h ▸ TwoZoneReach.root rfl)
      simp [mkH, LkHeapMap.insert, hp, hx]
    · rw [ho] at h0; cases h0
      exact ⟨fun p x hp hx => by simp [mkH, LkHeapMap.insert, hp, hx],
        mkObj 2#32, by simp [mkH, LkHeapMap.insert], fun _ => by
          dsimp only [mkObj]; exact Or.inl ⟨by decide, by decide⟩⟩
  have hSafe2' := (hSafe3 H hwf hnd (LkHeapExt.refl H)).2 (mkH 2#32) (hwfMk 2#32)
    (hndMk 2#32) hst1
  have hst2 : LkDecStep (HeapReach (mkH 2#32) (fun p => S p ∨ ∃ x ∈ [o], p = x))
      o (mkH 2#32) (mkH 1#32) := by
    refine ⟨fun p x _ hx => ?_, fun p o0 o' h0 h' => ?_, fun p x hx hnr => ?_, fun o0 h0 _ => ?_⟩
    · by_cases hp : p = o
      · rw [hp] at hx ⊢; simp only [mkH, LkHeapMap.insert, ↓reduceIte] at hx; cases hx
        exact ⟨mkObj 1#32, by simp [mkH, LkHeapMap.insert], rfl, rfl, rfl, rfl⟩
      · simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at hx ⊢
        exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
    · by_cases hp : p = o
      · rw [hp] at h0 h'; simp only [mkH, LkHeapMap.insert, ↓reduceIte] at h0 h'
        cases h0; cases h'; rfl
      · simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at h0 h'; rw [h0] at h'; cases h'; rfl
    · have hp : p ≠ o := fun h => hnr (h ▸ TwoZoneReach.root rfl)
      simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at hx ⊢; exact hx
    · simp only [mkH, LkHeapMap.insert, ↓reduceIte] at h0; cases h0
      refine ⟨fun p x hp hx => by
        simp only [mkH, LkHeapMap.insert, hp, ↓reduceIte] at hx ⊢; exact hx,
        mkObj 1#32, by simp [mkH, LkHeapMap.insert], fun hgt2 => ?_⟩
      rcases hgt2 with ⟨h2, _⟩ | hst
      · simp [mkObj] at h2
      · exfalso; revert hst; simp [mkObj]; decide
  have hSafe1' := (hSafe2' (mkH 2#32) (hwfMk 2#32) (hndMk 2#32) (LkHeapExt.refl _)).2
    (mkH 1#32) (hwfMk 1#32) (hndMk 1#32) hst2
  have hDrop := (hSafe1' (mkH 1#32) (hwfMk 1#32) (hndMk 1#32) (LkHeapExt.refl _)).1
  rcases hDrop with rfl | hts | ⟨o1, ho1, hgt1⟩ | ⟨eo, steps, heo, _, hwl⟩
  · exact hne0 rfl
  · rw [hns] at hts; cases hts
  · simp only [mkH, LkHeapMap.insert, ↓reduceIte] at ho1; cases ho1
    rcases hgt1 with ⟨h1, _⟩ | hst
    · simp [mkObj] at h1
    · revert hst; simp [mkObj]; decide
  · simp only [mkH, LkHeapMap.insert, ↓reduceIte] at heo; cases heo
    have hpost : LkDecStep (HeapReach (mkH 1#32) (fun p => S p ∨ ∃ x ∈ [], p = x)) o
        (mkH 1#32) ((mkH 1#32).erase o) := by
      cases steps with
      | zero => exact (lkDecChildrenOomPost_scalars_eq _ hleaf hwl).2.2
      | succ _ =>
        rcases lkDecChildrenOomPost_scalars_eq _ hleaf hwl with ⟨_, _, hp⟩ | ⟨_, _, _, hq, _⟩
        · exact hp
        · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hq.symm)
    obtain ⟨o', ho', _⟩ := hpost.1 o (mkObj 1#32) (TwoZoneReach.root (Or.inl hSo))
      (by simp [mkH, LkHeapMap.insert])
    simp [LkHeapMap.erase] at ho'

/-- **Obstruction 3 (`FreshOwnedH H (H.incAtN o 1) S o` under `UnivTcDefEqDeltaWpBase.LkDecStep`):**
Because `LkDecStep` only asserts `lkRcGt 2 → lkRcGt 1` (not `∀ n, lkRcGt (n+1) → lkRcGt n`),
`FreshOwnedH H (H.incAtN o 1) S o` is **provably `False`** for ANY live well-formed heap `H`
containing a non-scalar leaf object `o ∈ S` with `obj.hdr.rc = 3#32`! -/
theorem obstruct_freshOwnedH_inc_rc3 {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S) (hSo : S o)
    (ho : H o = some obj) (hrc3 : obj.hdr.rc = 3#32)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    ¬ FreshOwnedH H (H.incAtN o 1) S o := by
  intro hfr
  have hSafe2 : LkHandlesSafe H S [o, o] := by
    intro H1 hwf1 hnd1 hext1
    obtain ⟨o1, ho1, _, _, _, _⟩ := hext1.1 o obj trivial ho
    have hgt2 : lkRcGt 2 o1.hdr.rc :=
      hext1.2 o obj o1 2 ho ho1 (Or.inl ⟨by rw [hrc3]; decide, by rw [hrc3]; decide⟩)
    refine ⟨Or.inr (Or.inr (Or.inl ⟨o1, ho1, hgt2.elim (fun ⟨h, u⟩ => Or.inl ⟨by omega, u⟩)
      Or.inr⟩)), fun H2 _ _ hst2 => ?_⟩
    obtain ⟨_, o2, ho2, hgt1⟩ := hst2.2.2.2 o1 ho1
      (hgt2.elim (fun ⟨h, u⟩ => Or.inl ⟨by omega, u⟩) Or.inr)
    intro H3 _ _ hext3
    obtain ⟨o3, ho3, _⟩ := hext3.1 o o2 trivial ho2
    exact ⟨Or.inr (Or.inr (Or.inl ⟨o3, ho3, hext3.2 o o2 o3 1 ho2 ho3 (hgt1 hgt2)⟩)),
      fun _ _ _ _ => trivial⟩
  have hSafe3 : LkHandlesSafe (H.incAtN o 1) S [o, o, o] := by
    simpa only [List.nil_append] using hfr.2.2 S [] [o, o] hfp (fun _ h => h)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact hSo) hSafe2
  let Hinc := H.incAtN o 1
  have hwfInc : LkHeapWf Hinc := fun p x hx => by
    unfold Hinc LkHeapMap.incAtN at hx; rw [ho] at hx
    by_cases hp : p = o
    · rw [hp] at hx ⊢; simp only [LkHeapMap.insert, ↓reduceIte] at hx; cases hx; exact hwf o obj ho
    · simp only [LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hwf p x hx
  have hndInc : LkHeapNoDanglingH Hinc := fun p x hx q hq => by
    unfold Hinc LkHeapMap.incAtN at hx; rw [ho] at hx
    have hqH : LkLiveObjAtH H q := by
      by_cases hp : p = o
      · rw [hp] at hx; simp only [LkHeapMap.insert, ↓reduceIte] at hx; cases hx
        exact hnd o obj ho q hq
      · simp only [LkHeapMap.insert, hp, ↓reduceIte] at hx; exact hnd p x hx q hq
    exact hqH.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := (lkHeapExt_of_incAtN H o).1 q oq trivial hoq
      Or.inr (Or.inr ⟨oq', hoq'⟩)
  exact not_lkHandlesSafe_triple_leaf (obj := { obj with hdr := lkIncRcN obj.hdr 1 }) hwfInc
    hndInc hSo (by simp [Hinc, LkHeapMap.incAtN, ho, LkHeapMap.insert]) hleaf hSafe3

/-- **Obstruction 5 (Internal-Root Footprint Scope on `S := False`, independent of `LkDecStep`):**
For ANY well-formed heap `H` containing a non-scalar leaf object `o` with `rc = 1#32` (such as an
internal root `lparams` or `lctx.head` hidden existentially inside `TcConcreteCastInvH`), the empty
caller footprint `S := fun _ => False` satisfies `LiveFootprint H S`, `LkDecDropSafe H S o`, and
`LkDecStep S o H (H.erase o)`, YET `¬ LkLiveObjAtH (H.erase o) o` — proving **independently of
`LkDecStep`** that `SF-D3` must also scope `S` to protect `R_loc ∪ cfg.R_env` (e.g. `R`-indexed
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

private theorem lam_dom_wf_both_empty {InBound : Nat → Prop} {bud : VBudget}
    {U : Nat} {v : Nat → Nat} {Γ e1 e2 T}
    (h : IsDefEqCastB InBound bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    (∀ A b, e1 = .lam A b →
      ∃ u, InBound (u.eval v) ∧
        HasTypeCastB InBound bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ A (.sort u)) ∧
    (∀ A b, e2 = .lam A b →
      ∃ u, InBound (u.eval v) ∧
        HasTypeCastB InBound bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) U v Γ A (.sort u)) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF _ _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | lamDF hBu hA _ =>
    exact ⟨fun _ _ hc => by
        injection hc with hAeq _; subst hAeq; exact ⟨_, hBu, IsDefEqCastB.refl_l hA⟩,
      fun _ _ hc => by
        injection hc with hAeq _; subst hAeq; exact ⟨_, hBu, IsDefEqCastB.refl_r hA⟩⟩
  | forallEDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ A0 b0 a0 _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A b hc => ?_⟩
    cases b0 with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A b hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | forallE _ _ => simp only [VExpr.inst] at hc; cases hc
    | lam A1 b1 =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq _; subst hAeq
      obtain ⟨u0, hBu0, hA1⟩ := ihb.1 A1 b1 rfl
      have hClE : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => by cases h), fun _ h => h.elim⟩
      exact ⟨u0, hBu0, hA1.subst0 hClE (fun h => h.elim) ha⟩
  | eta hBu _ hA ihf _ =>
    exact ⟨fun _ _ hc => by injection hc with hAeq _; subst hAeq; exact ⟨_, hBu, hA⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ _ => exact False.elim hdf
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv hBu hA _ _ ihe =>
    exact ⟨fun A b hc => let ⟨u, hBu0, hA0⟩ := ihe.1 A b hc; ⟨u, hBu0, .ctx_conv hBu hA hA0⟩,
      fun A b hc => let ⟨u, hBu0, hA0⟩ := ihe.2 A b hc; ⟨u, hBu0, .ctx_conv hBu hA hA0⟩⟩
  | lam_congr_dom hBu hA _ _ _ =>
    exact ⟨fun _ _ hc => by
        injection hc with hAeq _; subst hAeq; exact ⟨_, hBu, IsDefEqCastB.refl_l hA⟩,
      fun _ _ hc => by
        injection hc with hAeq _; subst hAeq; exact ⟨_, hBu, IsDefEqCastB.refl_r hA⟩⟩
  | proj_coherence_prop _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | proj_coherence_sort h1c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact False.elim h1c
  | proj_coherence_eqTy h1c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ =>
    exact False.elim h1c

/-- **Obstruction 6 (`BetaOneSoundCastB` Unsatisfiability under `proj_coherence_prop`):**
Because `TcEnvMetaCastCore.IsDefEqCastB.proj_coherence_prop` equates ANY proof of ANY `Prop` to ANY
proof of ANY other `Prop` (`0` `projTy1 ≡ projTy2` and `0` `I.mkRec`-head restriction),
`e2 := fun (g : Prop → Prop) (h : ∀ y : Prop, g y) => h` inherits type `∀ x : Prop, True` via
`proj_coherence_prop`, making `(.app e2 False)` well-typed in `IsDefEqCastB` while its β-reduct
`fun (h : ∀ y : Prop, False y) => h` is provably untypable (`lam_dom_wf_both_empty` +
`isDefEqCastB_pi_inv_both` + `isDefEqCastB_app_inv_both` + `IsDefEqCastB.sound` on
`boundedHierarchy8` + `sPi_ne_USetoid`)! This proves why Wave-E should restrict
`proj_coherence_prop` to `I.mkRec` projections (or use our `whnf_core_app_castB_betaSafe_wp`,
which needs **0** `BetaOneSoundCastB`!). -/
theorem obstruct_betaOneSoundCastB_unsat (budC : VBudget) :
    ¬ BetaOneSoundCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) (fun _ => 0) := by
  intro hbeta
  let vProp : VExpr := .sort .zero
  let vFalse : VExpr := .forallE vProp (.bvar 0)
  let vTrue : VExpr := .forallE vProp (.forallE (.bvar 0) (.bvar 1))
  let P1 : VExpr := .forallE vProp vTrue
  let f : VExpr := .lam vProp (.lam vProp (.lam (.bvar 0) (.bvar 0)))
  let D : VExpr := .forallE vProp vProp
  let Q : VExpr := .forallE vProp (.app (.bvar 1) (.bvar 0))
  let body : VExpr := .lam Q (.bvar 0)
  let P2 : VExpr := .forallE D (.forallE Q (Q.liftN 1 0))
  let e2 : VExpr := .lam D body
  have hProp : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Γ vProp (.sort (.succ .zero)) := fun Γ =>
    .sortDF trivial trivial (fun _ => rfl) (by decide)
  have hToProp : ∀ {Γ e} {l : VLevel},
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Γ e (.sort l) →
      l.WF 0 → l.Equiv .zero →
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Γ e vProp := fun {Γ e l} ht hwf heq =>
    .defeq (u := .succ .zero) (by decide)
      (.symm (.sortDF (l1 := .zero) (l2 := l) trivial hwf (fun w => (heq w).symm) (by decide))) ht
  have hFalse : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] vFalse vProp :=
    hToProp (.forallEDF (by decide) (by decide) (hProp []) (.bvar .zero))
      ⟨trivial, trivial⟩ (fun _ => rfl)
  have hTrue : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Γ vTrue vProp := fun Γ => by
    have hV0 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) (vProp :: Γ) (.bvar 0) (.sort .zero) :=
      .bvar .zero
    have hV1 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) (.bvar 0 :: vProp :: Γ) (.bvar 1) (.sort .zero) :=
      .bvar (.succ .zero)
    have hInner : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) (vProp :: Γ)
        (.forallE (.bvar 0) (.bvar 1)) vProp :=
      hToProp (.forallEDF (by decide) (by decide) hV0 hV1) ⟨trivial, trivial⟩ (fun _ => rfl)
    exact hToProp (.forallEDF (by decide) (by decide) (hProp Γ) hInner)
      ⟨trivial, trivial⟩ (fun _ => rfl)
  have hP1 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] P1 vProp :=
    hToProp (.forallEDF (by decide) (by decide) (hProp []) (hTrue [vProp]))
      ⟨trivial, trivial⟩ (fun _ => rfl)
  have hf : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] f P1 :=
    .lamDF (by decide) (hProp [])
      (.lamDF (by decide) (hProp [vProp]) (.lamDF (by decide) (.bvar .zero) (.bvar .zero)))
  have hD : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] D (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (by decide) (by decide) (hProp []) (hProp [vProp])
  have hQ : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [D] Q vProp := by
    have hB1 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, D] (.bvar 1) (.forallE vProp vProp) :=
      .bvar (.succ .zero)
    have hB0 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, D] (.bvar 0) vProp := .bvar .zero
    have hApp : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, D] (.app (.bvar 1) (.bvar 0)) vProp :=
      .appDF hB1 hB0
    exact hToProp (.forallEDF (by decide) (by decide) (hProp [D]) hApp)
      ⟨trivial, trivial⟩ (fun _ => rfl)
  have hQL : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [Q, D] (Q.liftN 1 0) vProp := by
    have hB2 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, Q, D] (.bvar 2) (.forallE vProp vProp) :=
      .bvar (.succ (.succ .zero))
    have hB0 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, Q, D] (.bvar 0) vProp := .bvar .zero
    have hAppL : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [vProp, Q, D] (.app (.bvar 2) (.bvar 0)) vProp :=
      .appDF hB2 hB0
    exact hToProp (.forallEDF (by decide) (by decide) (hProp [Q, D]) hAppL)
      ⟨trivial, trivial⟩ (fun _ => rfl)
  have hQQ : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [D] (.forallE Q (Q.liftN 1 0)) vProp :=
    hToProp (.forallEDF (by decide) (by decide) hQ hQL) ⟨trivial, trivial⟩ (fun _ => rfl)
  have hP2 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] P2 vProp :=
    hToProp (.forallEDF (by decide) (by decide) hD hQQ)
      ⟨⟨trivial, trivial⟩, trivial⟩ (fun _ => rfl)
  have he2 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] e2 P2 :=
    .lamDF (by decide) hD (.lamDF (by decide) hQ (.bvar .zero))
  have he2P1 : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] e2 P1 :=
    IsDefEqCastB.refl_r (.proj_coherence_prop hP1 hP2 hf he2)
  have hAppT : HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] (.app (.lam D body) vFalse)
      (vTrue.inst vFalse 0) := .appDF he2P1 hFalse
  have hRed := IsDefEqCastB.refl_r (hbeta (lps := []) (Δ := .empty) hAppT)
  have hInstEq : body.inst vFalse 0 = .lam (.forallE vProp (.app vFalse (.bvar 0))) (.bvar 0) := rfl
  rw [hInstEq] at hRed
  have hCl0 : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => by cases h), fun _ h => h.elim⟩
  obtain ⟨u, _, hDomT⟩ := (lam_dom_wf_both_empty hRed).1 _ _ rfl
  obtain ⟨_, _, _, _, _, hBodyT⟩ :=
    (isDefEqCastB_pi_inv_both hCl0 (fun _ _ h => h.elim) (fun h => h.elim) hDomT).1 _ _ rfl
  obtain ⟨X, Y, hFalsePi, _⟩ :=
    (isDefEqCastB_app_inv_both hCl0 (fun _ _ h => h.elim) (fun h => h.elim) hBodyT).1 _ _ rfl
  let M0 : ConstInterp boundedHierarchy8 := ⟨fun _ _ => boundedHierarchy8.empty⟩
  have hM0 : EnvModel boundedHierarchy8 budC Spec.VEnv.empty M0 :=
    ⟨(fun _ _ _ h => by cases h), fun _ _ h => h.elim⟩
  have hUses0 : EnvUsesOnlyDeclared Spec.VEnv.empty :=
    ⟨(fun _ _ h => by cases h), fun _ h => h.elim⟩
  have hRho : Model.CtxRel boundedHierarchy8 M0 (fun _ => 0) [vProp]
      [boundedHierarchy8.propFalse] [boundedHierarchy8.propFalse] := by
    have hS0 := evalExpr_sort_inBound boundedHierarchy8 M0 (fun _ => 0) [] .zero
      boundedHierarchy8.inBound_zero
    refine .cons .nil rfl
      (hS0 ▸ boundedHierarchy8.isSetoid_USetoid 0 boundedHierarchy8.inBound_zero) ?_
    rw [hS0]
    exact (boundedHierarchy8.isSetoid_USetoid 0 boundedHierarchy8.inBound_zero).sEq_refl
      (boundedHierarchy8.mem_USetoid_zero.mpr (boundedHierarchy8.mem_propSet.mpr (Or.inl rfl)))
  obtain ⟨_, hPiSet, _, hSem, _⟩ :=
    IsDefEqCastB.sound hCl0 hUses0 hM0 (fun _ _ h => h.elim) (fun h => h.elim)
      (fun T hT => by
        change T ∈ [vProp] at hT
        simp only [List.mem_singleton] at hT
        subst hT; rfl)
      hFalsePi hRho
  have hResp : boundedHierarchy8.IsRespFam
      (evalExpr boundedHierarchy8 M0 (fun _ => 0) [boundedHierarchy8.propFalse] X)
      (fun x => evalExpr boundedHierarchy8 M0 (fun _ => 0)
        (x :: [boundedHierarchy8.propFalse]) Y) :=
    boundedHierarchy8.isSetoid_sPi_iff.mp hPiSet
  obtain ⟨k, hk, htc⟩ := hSem
  have hNotCompat : ∀ {S1 S2 : boundedHierarchy8.Val}, TypeCompat boundedHierarchy8 S1 S2 →
      ∀ {Sa Ba k0 hk0}, boundedHierarchy8.IsRespFam Sa Ba →
        S1 = boundedHierarchy8.sPi Sa Ba → S2 = boundedHierarchy8.USetoid k0 hk0 → False := by
    intro S1 S2 h; cases h with
    | refl => intro _ _ _ _ hR h1 h2; exact sPi_ne_USetoid hR (h1.symm.trans h2)
    | sort => intro _ _ _ _ hR h1 _; exact sPi_ne_USetoid hR h1.symm
    | sPi _ hRc _ _ _ _ _ => intro _ _ _ _ _ _ h2; exact sPi_ne_USetoid hRc h2
  exact hNotCompat htc hResp rfl rfl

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

private theorem lkIncSpec_step {o : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) : ∃ m', Q () m' := by
  dsimp only [lkIncSpec] at h
  by_cases hsc : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h; exact ⟨m, h⟩
  · rw [ite_eq_right hsc] at h
    obtain ⟨hdr, R, hm, hQ⟩ := h
    have hcell : (cell64 o hdr.toWord ⋆ R) m := hm
    exact ⟨storeMem m i64 o (lkIncRcN hdr 1).toWord,
      hQ _ (store_cell64 (lkIncRcN hdr 1).toWord hcell).2⟩

/-- **Obstruction 4 (`¬ TcConcreteRcBridge nvCastCfg nvCastCompiledΓ`):**
Iterating `TcConcreteRcBridge.inc_ok` 3 times on `nv_tcConcreteCastInvH_nonempty`'s live leaf
`p1` produces `LkHandlesSafe H4 S1 [p1, p1, p1]`, which `not_lkHandlesSafe_triple_leaf` refutes —
proving `TcConcreteRcBridge` is genuinely unsatisfiable under `UnivTcDefEqDeltaWpBase.LkDecStep`
(confirming `SF-D3`'s generalized `LkDecStep` + internal-root unification is necessary)! -/
theorem obstruct_concreteRcBridge_unsat : ¬ TcConcreteRcBridge nvCastCfg nvCastCompiledΓ := by
  intro hrc
  obtain ⟨p1, mLive, _, hH1, hdSort0, hm1⟩ := nv_tcConcreteCastInvH_nonempty
  let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
  let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
  let S1 : BitVec 64 → Prop := HeapReach H1 (· = p1)
  have hnd1 : LkHeapNoDanglingH H1 :=
    (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hm1.choose_spec).2.2.1
  have hfp1 : LiveFootprint H1 S1 :=
    liveFootprint_reach hnd1 fun _ h => h ▸ UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdSort0
  have hSp1 : S1 p1 := TwoZoneReach.root rfl
  have hstep : ∀ {Ha : LkHeapMap} {ma : Mem 64},
      TcConcreteCastInvH nvCastCfg Ha Fr0 .empty [] 5 ma →
      LiveFootprint Ha S1 →
      ∃ Hb mb, BorrowStepH S1 Ha Hb ∧ FreshOwnedH Ha Hb S1 p1 ∧
        TcConcreteCastInvH nvCastCfg Hb Fr0 .empty [] 5 mb := fun {Ha} {ma} hma hfpa => by
    have hinc := hrc.inc_ok Ha S1 Fr0 .empty [] 5 p1 ma
      (fun _ m' => ∃ Hb, BorrowStepH S1 Ha Hb ∧ FreshOwnedH Ha Hb S1 p1 ∧
        TcConcreteCastInvH nvCastCfg Hb Fr0 .empty [] 5 m')
      hma hfpa (hfpa.2 p1 hSp1) (fun Hb m' hbr hfr hmb => ⟨Hb, hbr, hfr, hmb⟩)
    dsimp only [nvCastCompiledΓ, UnivTcWhnfDeepWpNv.nvCompiledΓ, t1] at hinc
    obtain ⟨mb, Hb, hbr, hfr, hmb⟩ := lkIncSpec_step hinc
    exact ⟨Hb, mb, hbr, hfr, hmb⟩
  obtain ⟨H2, m2, hbr12, hfr12, hm2⟩ := hstep hm1 hfp1
  have hfp2 := liveFootprint_mono_on hfp1 hbr12.1
  obtain ⟨H3, m3, hbr23, hfr23, hm3⟩ := hstep hm2 hfp2
  have hfp3 := liveFootprint_mono_on hfp2 hbr23.1
  obtain ⟨H4, m4, hbr34, hfr34, hm4⟩ := hstep hm3 hfp3
  have hSafe1 : LkHandlesSafe H2 S1 [p1] := lkHandlesSafe_singleton_of_fresh hfp1 hfr12
  have hSafe2 : LkHandlesSafe H3 S1 [p1, p1] := by
    simpa only [List.nil_append] using hfr23.2.2 S1 [] [p1] hfp2 (fun _ h => h)
      (fun _ hx => by simp at hx; subst hx; exact hSp1) hSafe1
  have hSafe3 : LkHandlesSafe H4 S1 [p1, p1, p1] := by
    simpa only [List.nil_append] using hfr34.2.2 S1 [] [p1, p1] hfp3 (fun _ h => h)
      (fun _ hx => by simp at hx; rcases hx with rfl | rfl <;> exact hSp1) hSafe2
  have hbr14 := borrowStepH_trans hbr12 (borrowStepH_trans hbr23 hbr34)
  obtain ⟨o4, ho4, hpay4, _, _, _⟩ := hbr14.1 p1 UnivTcWhnfDeepWpNv.nvSort0Obj hSp1 hH1
  have hwf4 : LkHeapWf H4 :=
    (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hm4.choose_spec).2.1
  have hnd4 : LkHeapNoDanglingH H4 :=
    (UnivTcWhnfDeepWpInstBase.tcConcreteInvH_wf hm4.choose_spec).2.2.1
  have hleaf4 : ∀ c ∈ o4.pay.children, c = 0#64 ∨ isTaggedScalar c = true := by
    rw [hpay4]; intro c hc
    have : c = 1#64 := by
      simpa [UnivTcWhnfDeepWpNv.nvSort0Obj, LkObjPayload.children] using hc
    subst this; exact Or.inr (by decide)
  exact not_lkHandlesSafe_triple_leaf hwf4 hnd4 hSp1 ho4 hleaf4 hSafe3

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
#assert_std3 obstruct_toCnstrWhenK_sort7_without_inferSort
#assert_std3 obstruct_toCnstrWhenK_isDefEq_res3
#assert_std3 obstruct_freshOwnedH_inc_rc3
#assert_std3 obstruct_internalRoot_drop_emptyS
#assert_std3 obstruct_betaOneSoundCastB_unsat
#assert_std3 nvCastCfg
#assert_std3 nv_tcConcreteCastInvH_nonempty
#assert_std3 nvCastCompiledΓ
#assert_std3 nv_castCompiledSpecs
#assert_std3 obstruct_concreteRcBridge_unsat
#assert_std3 nv_positive_sort08_direct_zero_hyp
#assert_std3 nv_tcLowerDeepWhnfCastBPartH_structural_wiring

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
