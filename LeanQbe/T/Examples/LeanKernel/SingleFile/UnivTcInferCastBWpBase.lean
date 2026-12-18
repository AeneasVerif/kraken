/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` + `TrExprCastB` `Infer` WP Foundation (`UnivTcInferCastBWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` foundation lifting `SF-2b1`'s `8/8`
`Infer` + `instantiate1` WPs directly onto `SF-C2`'s 19-rule `IsDefEqCastB` + `LkExprLevelsBound`
+ `TcCastMeta` + polymorphic `Frame` + `UnivTcDefEqDeltaWpBase` RC algebra (with ZERO
`SfCastB13Bridge` and ZERO 13-rule `VEnv.IsDefEq` gap):

1. **Universe Bound Arithmetic & Recursive `LkExprSortBound` / `LkExprLevelsBound` Commutation**:
   `inBound_max`, `inBound_imax`, `inBound_imax_succ`, `LkExprSortBound`, and preservation across
   `liftLooseBVarsPure` and `instantiatePure` (including free-variable opening).
2. **Pure 19-Rule `TrProjCastB` & `TrExprCastB` (No `sf_trExprS_letE_proj_13rule_obstruction`)**:
   replaces 13-rule `VEnv.HasType` / `TrProj` in `.letE` and `.proj` with 19-rule `HasTypeCastB` /
   `TrProjCastB`, with full `liftN`, `subst`, `instL`, `ctx_conv`, `lkApps`, `instantiateRev`,
   `abstract`, `deadLet`, `LkExprLevelEquiv` (`trExprCastB_of_levelEquiv_ctx` — ZERO
   `toLevelEquivHeapDen` wrapper!), and `Sort 0..8` consistency (`trExprCastB_consistent_bounded`).
3. **19-Rule `TcCheckRuleCastB19`, `TcInferPreCastB19`, `TcInferPostCastB19`, `TcInferCastBMeta`,
   & `TcEnvProjCastBMeta`**:
   discharged directly from `WFStd3CastB` via `wfStd3CastB_to_cum` + `tcCastMeta_of_wfStd3CastB` +
   `isDefEqCastB_const_inv` (`Sort 0..8`, `0` `OmegaInaccessible`, `0` Church-Rosser).
4. **`SF-C2`-Aligned Owned-Handle RC Algebra & Polymorphic-`Frame` Lower-Layer Interface**:
   `OwnedStateRetC`, `LkHandlesStepC`, `ConsumeToOwnedC`, `LctxPushOwnedC` built directly on
   `UnivTcDefEqDeltaWpBase.{LiveFootprint, LkHandlesSafe, BorrowStepH, FreshOwnedH}`, plus
   polymorphic `(Frame : Type)` `TcLowerDeepInferCastB` (`8/8`), `TcInferCastBLowerExt`, and
   reusable framed CPS helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpBase leaked arch imports: {arch.toList}"


private theorem vLevel_eval_inst_ib (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_ib v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_ib v ls a, vLevel_eval_inst_ib v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vExpr_hasBVar_liftN_gt_ib {e : VExpr} {n k j : Nat} (hjk : j < k) :
    (e.liftN n k).hasBVar j = e.hasBVar j := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hki : k ≤ i
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i + n ≠ j by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
    · simp [VExpr.liftN, hki, VExpr.hasBVar]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.liftN, VExpr.hasBVar, ih1 hjk, ih2 hjk]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.liftN, VExpr.hasBVar, ih1 hjk, ih2 (Nat.succ_lt_succ hjk)]

private theorem vExpr_hasBVar_liftN_in_ib {e : VExpr} {n k j : Nat} (hkj : k ≤ j)
    (hjn : j < k + n) : (e.liftN n k).hasBVar j = false := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hki : k ≤ i
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i + n ≠ j by omega)]
    · simp [VExpr.liftN, hki, VExpr.hasBVar, beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.liftN, VExpr.hasBVar, ih1 hkj hjn, ih2 hkj hjn]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.liftN, VExpr.hasBVar, ih1 hkj hjn, ih2 (by omega : k + 1 ≤ j + 1) (by omega)]

private theorem vExpr_hasBVar_inst_gt_ib {e e0 : VExpr} {k j : Nat} (hjk : j < k) :
    (e.inst e0 k).hasBVar j = e.hasBVar j := by
  induction e generalizing k j with
  | bvar i =>
    by_cases hik : i < k
    · simp [VExpr.inst, hik, VExpr.hasBVar]
    · by_cases heq : i = k
      · subst heq
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.hasBVar,
          beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
        exact vExpr_hasBVar_liftN_in_ib (Nat.zero_le j) (by omega)
      · simp [VExpr.inst, hik, heq, VExpr.hasBVar,
          beq_eq_false_iff_ne.mpr (show i - 1 ≠ j by omega),
          beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
  | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 => simp [VExpr.inst, VExpr.hasBVar, ih1 hjk, ih2 hjk]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.inst, VExpr.hasBVar, ih1 hjk, ih2 (Nat.succ_lt_succ hjk)]

private theorem vExpr_hasBVar_instL_ib (ls : List VLevel) (e : VExpr) (j : Nat) :
    (e.instL ls).hasBVar j = e.hasBVar j := by
  induction e generalizing j with
  | bvar _ | sort _ | const _ _ => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp [VExpr.instL, VExpr.hasBVar, ih1, ih2]

private def vLiftTelC (n : Nat) : List VExpr → Nat → List VExpr
  | [], _ => []
  | d :: ds, k => d.liftN n k :: vLiftTelC n ds (k + 1)

private theorem vLiftTelC_len (n : Nat) (ds : List VExpr) (k : Nat) :
    (vLiftTelC n ds k).length = ds.length := by
  induction ds generalizing k with | nil => rfl | cons _ _ ih => simp [vLiftTelC, ih]

private theorem vLiftTelC_app (n : Nat) (as bs : List VExpr) (k : Nat) :
    vLiftTelC n (as ++ bs) k = vLiftTelC n as k ++ vLiftTelC n bs (k + as.length) := by
  induction as generalizing k with
  | nil => simp [vLiftTelC]
  | cons _ _ ih =>
    simp only [List.cons_append, vLiftTelC, List.length_cons]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_liftN_lamsC (n : Nat) (ds : List VExpr) (body : VExpr) (k : Nat) :
    (VExpr.lams ds body).liftN n k =
      VExpr.lams (vLiftTelC n ds k) (body.liftN n (k + ds.length)) := by
  induction ds generalizing k with
  | nil => simp [VExpr.lams, vLiftTelC]
  | cons d rest ih =>
    change VExpr.lam (d.liftN n k) ((VExpr.lams rest body).liftN n (k + 1)) =
      VExpr.lam (d.liftN n k)
        (VExpr.lams (vLiftTelC n rest (k + 1)) (body.liftN n (k + (rest.length + 1))))
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private def vInstTelC (e0 : VExpr) : List VExpr → Nat → List VExpr
  | [], _ => []
  | d :: ds, k => d.inst e0 k :: vInstTelC e0 ds (k + 1)

private theorem vInstTelC_len (e0 : VExpr) (ds : List VExpr) (k : Nat) :
    (vInstTelC e0 ds k).length = ds.length := by
  induction ds generalizing k with | nil => rfl | cons _ _ ih => simp [vInstTelC, ih]

private theorem vInstTelC_app (e0 : VExpr) (as bs : List VExpr) (k : Nat) :
    vInstTelC e0 (as ++ bs) k = vInstTelC e0 as k ++ vInstTelC e0 bs (k + as.length) := by
  induction as generalizing k with
  | nil => simp [vInstTelC]
  | cons _ _ ih =>
    simp only [List.cons_append, vInstTelC, List.length_cons]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_inst_lamsC (e0 : VExpr) (ds : List VExpr) (body : VExpr) (k : Nat) :
    (VExpr.lams ds body).inst e0 k =
      VExpr.lams (vInstTelC e0 ds k) (body.inst e0 (k + ds.length)) := by
  induction ds generalizing k with
  | nil => simp [VExpr.lams, vInstTelC]
  | cons d rest ih =>
    change VExpr.lam (d.inst e0 k) ((VExpr.lams rest body).inst e0 (k + 1)) =
      VExpr.lam (d.inst e0 k)
        (VExpr.lams (vInstTelC e0 rest (k + 1)) (body.inst e0 (k + (rest.length + 1))))
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private theorem vExpr_instL_lamsC (ls : List VLevel) (ds : List VExpr) (body : VExpr) :
    (VExpr.lams ds body).instL ls = VExpr.lams (ds.map (VExpr.instL ls)) (body.instL ls) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    change VExpr.lam (d.instL ls) ((VExpr.lams rest body).instL ls) =
      VExpr.lam (d.instL ls) (VExpr.lams (rest.map (VExpr.instL ls)) (body.instL ls))
    exact congrArg (VExpr.lam (d.instL ls)) ih

private theorem vExpr_liftN_trLitC (n k : Nat) (l : LkLiteral) : (trLit l).liftN n k = trLit l := by
  have hnat : ∀ m : Nat, (trNatLit m).liftN n k = trNatLit m := fun m => by
    induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]
  cases l with
  | natVal m => exact hnat m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.liftN]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.liftN, hnat, ih]

private theorem vExpr_inst_trLitC (e0 : VExpr) (k : Nat) (l : LkLiteral) :
    (trLit l).inst e0 k = trLit l := by
  have hnat : ∀ m : Nat, (trNatLit m).inst e0 k = trNatLit m := fun m => by
    induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]
  cases l with
  | natVal m => exact hnat m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.inst]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.inst, hnat, ih]

private theorem vExpr_instL_trLitC (ls : List VLevel) (l : LkLiteral) :
    (trLit l).instL ls = trLit l := by
  have hnat : ∀ m : Nat, (trNatLit m).instL ls = trNatLit m := fun m => by
    induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]
  cases l with
  | natVal m => exact hnat m
  | strVal bs =>
    unfold trLit trStrLit; simp only [VExpr.instL, List.map_nil]; congr 1
    generalize lkUtf8CodePoints bs = cps
    induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.instL, VLevel.inst, hnat, ih]

private theorem vLookup_append_tailC {Γ Γtail : List VExpr} {i : Nat} {A : VExpr}
    (h : VLookup Γ i A) : VLookup (Γ ++ Γtail) i A := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

public section

/-! ## 1. `InBoundWf` Arithmetic & `LkExprSortBound` / `LkExprLevelsBound` Commutation -/

theorem inBound_max {InBound : Nat → Prop} {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (max a b) := by
  by_cases h : a ≤ b
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left (Nat.le_of_not_le h)]

theorem inBound_imax {InBound : Nat → Prop} (hwf : InBoundWf InBound) {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (if b = 0 then 0 else max a b) := by
  split
  · exact hwf.1
  · exact inBound_max ha hb

theorem inBound_imax_succ {InBound : Nat → Prop} (hwf : InBoundWf InBound) {a b : Nat}
    (ha : InBound (a + 1)) (hb : InBound (b + 1)) :
    InBound ((if b = 0 then 0 else max a b) + 1) := by
  split
  · exact hwf.2.1
  · rw [show max a b + 1 = max (a + 1) (b + 1) by omega]; exact inBound_max ha hb

/-- Tail-context weakening for all 19 rules of `IsDefEqCastB`. -/
theorem isDefEqCastB_append_tail {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ Γtail : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oc U v (Γ ++ Γtail) e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar (vLookup_append_tailC hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 h1 h2 heq hok => exact .constDF hc hl1 hl2 h1 h2 heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hw hok => exact .extra hdf hlen hw hok
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | @ctx_conv pre _ _ _ _ _ _ _ hBu _ _ ihA ihe =>
    simpa [List.append_assoc] using IsDefEqCastB.ctx_conv (pre := pre) hBu ihA
      (by simpa [List.append_assoc] using ihe)
  | lam_congr_dom hB _ _ ihA ihL => exact .lam_congr_dom hB ihA ihL
  | proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 _ _ _ _ _
      ihe1 iheTy1 ihT1 ihT2 ihp1 ihp2 =>
    exact .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      ihe1 hBu1 iheTy1 ihT1 ihT2 ihp1 ihp2
  | proj_coherence_sort h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 hB1 hB2 _ _ _ _ _ _ _
      ihe1 iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    exact .proj_coherence_sort h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 ihe1 hBu1 hB1 hB2 iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2
  | proj_coherence_eqTy h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 hBs _ _ _ _ _ _ _ _
      ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    exact .proj_coherence_eqTy h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 ihe1 hBu1 hBs iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2

/-- Recursive `.sort` universe ceiling (`Sort 0..6` inside `Sort 0..8`) across all subexpressions
of `eE` (implied by `LkExprLevelsBound`, vacuous at `InBound := fun _ => True`, needed for recursive
`io = true` sub-calls in `infer_{lambda,pi,let,app,proj}`). -/
@[expose] def LkExprSortBound (InBound : Nat → Prop) (lps : List LkName) (v : Nat → Nat) :
    LkExpr → Prop
  | .sort uE => ∀ u', lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 2)
  | .app f a => LkExprSortBound InBound lps v f ∧ LkExprSortBound InBound lps v a
  | .lam _ d b _ => LkExprSortBound InBound lps v d ∧ LkExprSortBound InBound lps v b
  | .forallE _ d b _ => LkExprSortBound InBound lps v d ∧ LkExprSortBound InBound lps v b
  | .letE _ t val b _ =>
    LkExprSortBound InBound lps v t ∧ LkExprSortBound InBound lps v val ∧
      LkExprSortBound InBound lps v b
  | .mdata _ ch | .proj _ _ ch => LkExprSortBound InBound lps v ch
  | .bvar _ | .fvar _ | .mvar _ | .const _ _ | .lit _ => True

theorem lkExprSortBound_top {lps : List LkName} {v : Nat → Nat} :
    ∀ eE : LkExpr, LkExprSortBound (fun _ => True) lps v eE
  | .sort _ => fun _ _ => trivial
  | .app f a => ⟨lkExprSortBound_top f, lkExprSortBound_top a⟩
  | .lam _ d b _ | .forallE _ d b _ => ⟨lkExprSortBound_top d, lkExprSortBound_top b⟩
  | .letE _ t val b _ =>
    ⟨lkExprSortBound_top t, lkExprSortBound_top val, lkExprSortBound_top b⟩
  | .mdata _ ch | .proj _ _ ch => lkExprSortBound_top ch
  | .bvar _ | .fvar _ | .mvar _ | .const _ _ | .lit _ => trivial

theorem lkExprSortBound_of_levelsBound {InBound bud env lps v} {eE : LkExpr}
    (h : LkExprLevelsBound InBound bud env lps v eE) :
    LkExprSortBound InBound lps v eE := by
  induction eE with
  | sort _ => exact h
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih h
  | bvar _ | fvar _ | mvar _ | const _ _ | lit _ => trivial

theorem lkExprSortBound_stripMData {InBound lps v} {eE : LkExpr} {uE u'}
    (hB : LkExprSortBound InBound lps v eE) (hst : lkStripMData eE = .sort uE)
    (huL : lkLevelToVLevel lps uE = some u') : InBound (u'.eval v + 2) := by
  induction eE with
  | mdata _ _ ih => exact ih hB hst
  | sort _ => cases hst; exact hB _ huL
  | _ => cases hst

theorem lkExprLevelsBound_liftLooseBVars {InBound bud env lps v} :
    ∀ {e : LkExpr} {s d : Nat}, LkExprLevelsBound InBound bud env lps v e →
      LkExprLevelsBound InBound bud env lps v (e.liftLooseBVarsPure s d)
  | .bvar _, s, d, _ => by
    unfold LkExpr.liftLooseBVarsPure; split
    · trivial
    · dsimp only; split <;> trivial
  | .fvar _, s, d, _ | .mvar _, s, d, _ | .lit _, s, d, _ => by
    unfold LkExpr.liftLooseBVarsPure; split <;> trivial
  | .sort _, s, d, h | .const _ _, s, d, h => by unfold LkExpr.liftLooseBVarsPure; split <;> exact h
  | .app _ _, s, d, h => by
    rw [liftB_app]
    exact ⟨lkExprLevelsBound_liftLooseBVars h.1, lkExprLevelsBound_liftLooseBVars h.2⟩
  | .lam _ _ _ _, s, d, h => by
    rw [liftB_lam]
    exact ⟨lkExprLevelsBound_liftLooseBVars h.1, lkExprLevelsBound_liftLooseBVars h.2⟩
  | .forallE _ _ _ _, s, d, h => by
    rw [liftB_forallE]
    exact ⟨lkExprLevelsBound_liftLooseBVars h.1, lkExprLevelsBound_liftLooseBVars h.2⟩
  | .letE _ _ _ _ _, s, d, h => by
    rw [liftB_letE]
    exact ⟨lkExprLevelsBound_liftLooseBVars h.1, lkExprLevelsBound_liftLooseBVars h.2.1,
           lkExprLevelsBound_liftLooseBVars h.2.2⟩
  | .mdata _ _, s, d, h => by rw [liftB_mdata]; exact lkExprLevelsBound_liftLooseBVars h
  | .proj _ _ _, s, d, h => by rw [liftB_proj]; exact lkExprLevelsBound_liftLooseBVars h

theorem lkExprLevelsBound_instantiatePure {InBound bud env lps v} {subst : List LkExpr} {rev : Bool}
    (hs : ∀ a ∈ subst, LkExprLevelsBound InBound bud env lps v a) :
    ∀ {e : LkExpr} {off : Nat}, LkExprLevelsBound InBound bud env lps v e →
      LkExprLevelsBound InBound bud env lps v (e.instantiatePure off subst rev)
  | .bvar i, off, _ => by
    unfold LkExpr.instantiatePure
    by_cases hne : subst.isEmpty = true
    · rw [ite_eq_left hne]; trivial
    · rw [ite_eq_right hne]; dsimp only
      by_cases h1 : i < off
      · rw [ite_eq_left h1]; trivial
      · rw [ite_eq_right h1]
        by_cases h2 : i - off < subst.length
        · rw [ite_eq_left h2]
          let idx := if rev then subst.length - 1 - (i - off) else i - off
          have hidx : idx < subst.length := by dsimp only [idx]; split <;> omega
          have hget : subst.getD idx (.bvar 0) = subst[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          have hB : LkExprLevelsBound InBound bud env lps v (subst.getD idx (.bvar 0)) :=
            hget ▸ hs _ (List.getElem_mem hidx)
          split
          · exact hB
          · exact lkExprLevelsBound_liftLooseBVars hB
        · rw [ite_eq_right h2]; trivial
  | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => by
    unfold LkExpr.instantiatePure; split <;> trivial
  | .sort _, _, h | .const _ _, _, h => by unfold LkExpr.instantiatePure; split <;> exact h
  | .app _ _, _, h => by
    rw [instP_app]
    exact ⟨lkExprLevelsBound_instantiatePure hs h.1, lkExprLevelsBound_instantiatePure hs h.2⟩
  | .lam _ _ _ _, _, h => by
    rw [instP_lam]
    exact ⟨lkExprLevelsBound_instantiatePure hs h.1, lkExprLevelsBound_instantiatePure hs h.2⟩
  | .forallE _ _ _ _, _, h => by
    rw [instP_forallE]
    exact ⟨lkExprLevelsBound_instantiatePure hs h.1, lkExprLevelsBound_instantiatePure hs h.2⟩
  | .letE _ _ _ _ _, _, h => by
    rw [instP_letE]
    exact ⟨lkExprLevelsBound_instantiatePure hs h.1, lkExprLevelsBound_instantiatePure hs h.2.1,
           lkExprLevelsBound_instantiatePure hs h.2.2⟩
  | .mdata _ _, _, h => by rw [instP_mdata]; exact lkExprLevelsBound_instantiatePure hs h
  | .proj _ _ _, _, h => by rw [instP_proj]; exact lkExprLevelsBound_instantiatePure hs h

theorem lkExprLevelsBound_instFVars {InBound bud env lps v} {ids : List LkName} {e : LkExpr}
    (h : LkExprLevelsBound InBound bud env lps v e) :
    LkExprLevelsBound InBound bud env lps v (e.instantiatePure 0 (ids.map LkExpr.fvar) true) :=
  lkExprLevelsBound_instantiatePure (fun _ ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; trivial) h

theorem lkExprSortBound_liftLooseBVars {InBound lps v} :
    ∀ {e : LkExpr} {s d : Nat}, LkExprSortBound InBound lps v e →
      LkExprSortBound InBound lps v (e.liftLooseBVarsPure s d)
  | .bvar _, s, d, _ => by
    unfold LkExpr.liftLooseBVarsPure; split
    · trivial
    · dsimp only; split <;> trivial
  | .fvar _, s, d, _ | .mvar _, s, d, _ | .lit _, s, d, _ | .const _ _, s, d, _ => by
    unfold LkExpr.liftLooseBVarsPure; split <;> trivial
  | .sort _, s, d, h => by unfold LkExpr.liftLooseBVarsPure; split <;> exact h
  | .app _ _, s, d, h => by
    rw [liftB_app]
    exact ⟨lkExprSortBound_liftLooseBVars h.1, lkExprSortBound_liftLooseBVars h.2⟩
  | .lam _ _ _ _, s, d, h => by
    rw [liftB_lam]
    exact ⟨lkExprSortBound_liftLooseBVars h.1, lkExprSortBound_liftLooseBVars h.2⟩
  | .forallE _ _ _ _, s, d, h => by
    rw [liftB_forallE]
    exact ⟨lkExprSortBound_liftLooseBVars h.1, lkExprSortBound_liftLooseBVars h.2⟩
  | .letE _ _ _ _ _, s, d, h => by
    rw [liftB_letE]
    exact ⟨lkExprSortBound_liftLooseBVars h.1, lkExprSortBound_liftLooseBVars h.2.1,
           lkExprSortBound_liftLooseBVars h.2.2⟩
  | .mdata _ _, s, d, h => by rw [liftB_mdata]; exact lkExprSortBound_liftLooseBVars h
  | .proj _ _ _, s, d, h => by rw [liftB_proj]; exact lkExprSortBound_liftLooseBVars h

theorem lkExprSortBound_instantiatePure {InBound lps v} {subst : List LkExpr} {rev : Bool}
    (hs : ∀ a ∈ subst, LkExprSortBound InBound lps v a) :
    ∀ {e : LkExpr} {off : Nat}, LkExprSortBound InBound lps v e →
      LkExprSortBound InBound lps v (e.instantiatePure off subst rev)
  | .bvar i, off, _ => by
    unfold LkExpr.instantiatePure
    by_cases hne : subst.isEmpty = true
    · rw [ite_eq_left hne]; trivial
    · rw [ite_eq_right hne]; dsimp only
      by_cases h1 : i < off
      · rw [ite_eq_left h1]; trivial
      · rw [ite_eq_right h1]
        by_cases h2 : i - off < subst.length
        · rw [ite_eq_left h2]
          let idx := if rev then subst.length - 1 - (i - off) else i - off
          have hidx : idx < subst.length := by dsimp only [idx]; split <;> omega
          have hget : subst.getD idx (.bvar 0) = subst[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          have hB : LkExprSortBound InBound lps v (subst.getD idx (.bvar 0)) :=
            hget ▸ hs _ (List.getElem_mem hidx)
          split
          · exact hB
          · exact lkExprSortBound_liftLooseBVars hB
        · rw [ite_eq_right h2]; trivial
  | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ | .const _ _, _, _ => by
    unfold LkExpr.instantiatePure; split <;> trivial
  | .sort _, _, h => by unfold LkExpr.instantiatePure; split <;> exact h
  | .app _ _, _, h => by
    rw [instP_app]
    exact ⟨lkExprSortBound_instantiatePure hs h.1, lkExprSortBound_instantiatePure hs h.2⟩
  | .lam _ _ _ _, _, h => by
    rw [instP_lam]
    exact ⟨lkExprSortBound_instantiatePure hs h.1, lkExprSortBound_instantiatePure hs h.2⟩
  | .forallE _ _ _ _, _, h => by
    rw [instP_forallE]
    exact ⟨lkExprSortBound_instantiatePure hs h.1, lkExprSortBound_instantiatePure hs h.2⟩
  | .letE _ _ _ _ _, _, h => by
    rw [instP_letE]
    exact ⟨lkExprSortBound_instantiatePure hs h.1, lkExprSortBound_instantiatePure hs h.2.1,
           lkExprSortBound_instantiatePure hs h.2.2⟩
  | .mdata _ _, _, h => by rw [instP_mdata]; exact lkExprSortBound_instantiatePure hs h
  | .proj _ _ _, _, h => by rw [instP_proj]; exact lkExprSortBound_instantiatePure hs h

theorem lkExprSortBound_instFVars {InBound lps v} {ids : List LkName} {e : LkExpr}
    (h : LkExprSortBound InBound lps v e) :
    LkExprSortBound InBound lps v (e.instantiatePure 0 (ids.map LkExpr.fvar) true) :=
  lkExprSortBound_instantiatePure (fun _ ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; trivial) h

theorem lkExprSortBound_lkApps_iff {InBound lps v} {hd : LkExpr} {args : List LkExpr} :
    LkExprSortBound InBound lps v (lkApps hd args) ↔
      LkExprSortBound InBound lps v hd ∧ ∀ a ∈ args, LkExprSortBound InBound lps v a := by
  induction args generalizing hd with
  | nil => simp [lkApps]
  | cons a rest ih =>
    change LkExprSortBound InBound lps v (lkApps (.app hd a) rest) ↔ _
    rw [ih]; simp [LkExprSortBound, and_assoc]

/-! ## 2. Pure 19-Rule `TrProjCastB` & `TrExprCastB` (Zero 13-Rule Gap!) -/

/-- 19-rule parameter-peeling judgment for structure projections. -/
inductive TrProjPeelParamsCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) : VExpr → List VExpr → VExpr → Prop where
  | nil {r : VExpr} : TrProjPeelParamsCastB InBound bud env oc U v Γ r [] r
  | cons {r dom body p : VExpr} {ps : List VExpr} {rOut : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      HasTypeCastB InBound bud env oc U v Γ p dom →
      TrProjPeelParamsCastB InBound bud env oc U v Γ (body.inst p 0) ps rOut →
      TrProjPeelParamsCastB InBound bud env oc U v Γ r (p :: ps) rOut

/-- 19-rule single-field recursor projection witness (replacing 13-rule `IsRecProjApp`). -/
@[expose] def IsRecProjAppCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (I : VName) (ls : List VLevel) (params idxs : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields curIdx : Nat) (s : VLevel) (projE projTy : VExpr) : Prop :=
  ∃ (rci : VConstant) (recLs : List VLevel) (motive minor : VExpr)
    (motiveDom : List VExpr) (motiveBody : VExpr) (fieldTys ihTys : List VExpr),
    env.constants I.mkRec = some rci ∧
    (recLs = s :: ls ∨ recLs = ls) ∧
    recLs.length = rci.uvars ∧
    (∀ l ∈ recLs, l.WF U) ∧
    motiveDom.length = idxs.length + 1 ∧
    motive = VExpr.lams motiveDom motiveBody ∧
    InBound (s.eval v) ∧
    IsDefEqCastB InBound bud env oc U v Γ (VExpr.apps motive (idxs ++ [e'])) projTy (.sort s) ∧
    curIdx < nfields ∧
    fieldTys.length = nfields ∧
    (isRec = false → ihTys = []) ∧
    minor = VExpr.lams (fieldTys ++ ihTys) (.bvar (ihTys.length + (nfields - 1 - curIdx))) ∧
    projE = VExpr.apps (.const I.mkRec recLs) (params ++ [motive, minor] ++ idxs ++ [e']) ∧
    HasTypeCastB InBound bud env oc U v Γ projE projTy

/-- 19-rule field-walking judgment for `TrProjCastB`. -/
inductive TrProjFieldsCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (I : VName) (ls : List VLevel) (params idxs : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields : Nat) (isPropType : Prop) :
    VExpr → Nat → Nat → VExpr → VExpr → Prop where
  | done {r dom body projE : VExpr} {curIdx : Nat} {u s : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      InBound (s.eval v) →
      HasTypeCastB InBound bud env oc U v Γ dom (.sort s) →
      (isPropType → HasTypeCastB InBound bud env oc U v Γ dom (.sort .zero)) →
      IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
        projE dom →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isPropType
        r curIdx 0 projE dom
  | stepNonDep {r dom body : VExpr} {curIdx rem : Nat} {projE projTy : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = false →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isPropType
        (body.inst (.sort .zero) 0) (curIdx + 1) rem projE projTy →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isPropType
        r curIdx (rem + 1) projE projTy
  | stepDep {r dom body projCur : VExpr} {curIdx rem : Nat} {projE projTy : VExpr}
      {u s : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = true →
      InBound (s.eval v) →
      HasTypeCastB InBound bud env oc U v Γ dom (.sort s) →
      (isPropType → HasTypeCastB InBound bud env oc U v Γ dom (.sort .zero)) →
      IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
        projCur dom →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isPropType
        (body.inst projCur 0) (curIdx + 1) rem projE projTy →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isPropType
        r curIdx (rem + 1) projE projTy

/-- 19-rule structure projection translation (`TrProjCastB`), eliminating 13-rule `VEnv.IsDefEq`
from `.proj` translation! -/
@[expose] def TrProjCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (sname : LkName) (idx : Nat) (e' eTy projE projTy : VExpr) : Prop :=
  ∃ (iv : LkInductiveVal) (ctorNm : LkName) (cv : LkConstructorVal) (cci : VConstant)
    (ls : List VLevel) (params idxs : List VExpr) (uTy : VLevel) (rFields : VExpr),
    lkenv.find? sname = some (.inductInfo iv) ∧
    iv.ctors = [ctorNm] ∧
    lkenv.find? ctorNm = some (.ctorInfo cv) ∧
    cv.induct = sname ∧
    cv.numParams = iv.numParams ∧
    idx < cv.numFields ∧
    env.constants (lkNameToVName ctorNm) = some cci ∧
    ls.length = cci.uvars ∧
    (∀ l ∈ ls, l.WF U) ∧
    params.length = iv.numParams ∧
    idxs.length = iv.numIndices ∧
    InBound (uTy.eval v) ∧
    IsDefEqCastB InBound bud env oc U v Γ eTy
      (VExpr.apps (.const (lkNameToVName sname) ls) (params ++ idxs)) (.sort uTy) ∧
    TrProjPeelParamsCastB InBound bud env oc U v Γ (cci.type.instL ls) params rFields ∧
    TrProjFieldsCastB InBound bud env oc U v Γ (lkNameToVName sname) ls params idxs e'
      iv.isRec cv.numFields uTy.IsZero rFields 0 idx projE projTy

/-- **Pure 19-Rule Expression Translation (`TrExprCastB`)**:
identical to `Spec.TrExprS` on all 9 non-`letE`/non-`proj` constructors, and directly using
19-rule `HasTypeCastB` and `TrProjCastB` on `.letE` and `.proj` — completely eliminating
`sf_trExprS_letE_proj_13rule_obstruction` and `SfCastB13Bridge`! -/
inductive TrExprCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) : VLCtx → LkExpr → VExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' : VExpr} :
      Δ.lookupBVar i = some e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.bvar i) e'
  | fvar {Δ : VLCtx} {id : LkName} {e' : VExpr} :
      Δ.lookupFVar id = some e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.fvar id) e'
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.sort u) (.sort u')
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel} :
      lkLevelsToVLevels lps us = some us' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.const nm us) (.const (lkNameToVName nm) us')
  | app {Δ : VLCtx} {f a : LkExpr} {f' a' : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ f f' →
      TrExprCastB InBound bud env oc lkenv lps v Δ a a' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.app f a) (.app f' a')
  | lam {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {ty' body' : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none ty') body body' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.lam nm ty body bi) (.lam ty' body')
  | forallE {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty' body' : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none ty') body body' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.forallE nm ty body bi) (.forallE ty' body')
  | letE {Δ : VLCtx} {nm : LkName} {ty val body : LkExpr} {nd : Bool}
      {ty' val' body' : VExpr} {u : VLevel} :
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      TrExprCastB InBound bud env oc lkenv lps v Δ val val' →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLet none ty' val') body body' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.letE nm ty val body nd) body'
  | lit {Δ : VLCtx} {l : LkLiteral} :
      TrExprCastB InBound bud env oc lkenv lps v Δ (.lit l) (trLit l)
  | mdata {Δ : VLCtx} {md : LkMData} {e : LkExpr} {e' : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ e e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.mdata md e) e'
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy →
      TrProjCastB InBound bud env oc lkenv lps.length v Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.proj sname idx e) projE

theorem TrExprCastB.no_mvar {InBound bud env oc lkenv lps v Δ id e'} :
    ¬ TrExprCastB InBound bud env oc lkenv lps v Δ (.mvar id) e' := fun h => by cases h

/-- Unconditional `Sort 0..8` consistency for 19-rule `TrExprCastB` (`0` `OmegaInaccessible`,
`0` Church-Rosser, `<= std3`)! -/
theorem trExprCastB_consistent_bounded {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) .empty e t ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩; exact wfStd3CastB_consistent_bounded hwf hFalse ⟨t, ht⟩

/-- Syntactic predicate asserting `e` has neither `.letE` nor `.proj` subexpressions. -/
@[expose] def lkExprNoLetProj : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a | .lam _ f a _ | .forallE _ f a _ => lkExprNoLetProj f ∧ lkExprNoLetProj a
  | .mdata _ ch => lkExprNoLetProj ch
  | .letE _ _ _ _ _ | .proj _ _ _ => False

theorem lkExprNoLetProj_to_noProj {e : LkExpr} (h : lkExprNoLetProj e) : lkExprNoProj e := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => exact ih h
  | letE _ _ _ _ _ | proj _ _ _ => exact False.elim h

/-- On all `.letE`/`.proj`-free expressions, 19-rule `TrExprCastB` is **literally equivalent**
to `Spec.TrExprS` (ZERO bridge assumptions!). -/
theorem trExprCastB_iff_trExprS_of_noLetProj {InBound bud env oc lkenv lps v} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr}, lkExprNoLetProj e →
      (TrExprCastB InBound bud env oc lkenv lps v Δ e e' ↔ TrExprS env lkenv lps Δ e e') := by
  intro Δ e e' hnp
  constructor
  · intro h; induction h with
    | bvar hl => exact .bvar hl
    | fvar hl => exact .fvar hl
    | sort hu => exact .sort hu
    | const hu => exact .const hu
    | app _ _ ihf iha => exact .app (ihf hnp.1) (iha hnp.2)
    | lam _ _ iht ihb => exact .lam (iht hnp.1) (ihb hnp.2)
    | forallE _ _ iht ihb => exact .forallE (iht hnp.1) (ihb hnp.2)
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih hnp)
    | letE _ _ _ _ _ _ => exact False.elim hnp
    | proj _ _ _ => exact False.elim hnp
  · intro h; induction h with
    | bvar hl => exact .bvar hl
    | fvar hl => exact .fvar hl
    | sort hu => exact .sort hu
    | const hu => exact .const hu
    | app _ _ ihf iha => exact .app (ihf hnp.1) (iha hnp.2)
    | lam _ _ iht ihb => exact .lam (iht hnp.1) (ihb hnp.2)
    | forallE _ _ iht ihb => exact .forallE (iht hnp.1) (ihb hnp.2)
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih hnp)
    | letE _ _ _ _ _ => exact False.elim hnp
    | proj _ _ _ => exact False.elim hnp

/-- Literal syntactic determinism of `TrExprCastB` on all `.proj`-free kernel expressions! -/
theorem trExprCastB_eq_of_noProj {InBound bud env oc lkenv lps v} {Δ : VLCtx} {e : LkExpr}
    {e1 e2 : VExpr} (hnp : lkExprNoProj e)
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ e e2) : e1 = e2 := by
  induction h1 generalizing e2 with
  | bvar hl1 => cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 => cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 => cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 => cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ihf iha => cases h2 with | app hf2 ha2 => rw [ihf hnp.1 hf2, iha hnp.2 ha2]
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 => have hty := iht hnp.1 ht2; subst hty; rw [ihb hnp.2 hb2]
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 => have hty := iht hnp.1 ht2; subst hty; rw [ihb hnp.2 hb2]
  | letE _ _ _ _ _ _ iht ihv ihb =>
    cases h2 with
    | letE ht2 hv2 _ _ _ hb2 =>
      have hty := iht hnp.1 ht2; have hval := ihv hnp.2.1 hv2; subst hty; subst hval
      exact ihb hnp.2.2 hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata hm2 => exact ih hnp hm2
  | proj _ _ _ => exact False.elim hnp

theorem trExprCastB_levelsValid {InBound bud env oc lkenv ps v Δ e e'}
    (h : TrExprCastB InBound bud env oc lkenv ps v Δ e e') : LkExprLevelsValid ps e := by
  induction h with
  | sort hu => exact ⟨_, hu⟩
  | const hus => exact ⟨_, hus⟩
  | app _ _ ihf iha | lam _ _ ihf iha | forallE _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih | proj _ _ _ ih => exact ih
  | bvar _ | fvar _ | lit => trivial

theorem trExprCastB_bvr_le_entries {InBound bud env oc lkenv lps v Δ e e'}
    (h : TrExprCastB InBound bud env oc lkenv lps v Δ e e') :
    e.structLooseBVarRange ≤ Δ.entries.length := by
  induction h with
  | bvar hlu => exact vLCtxLookupBVar_lt hlu
  | fvar _ | sort _ | const _ | lit => exact Nat.zero_le _
  | app _ _ ih1 ih2 => exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLam, List.length_cons] at ih2; exact ⟨ih1, by omega⟩
  | letE _ _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLet, List.length_cons] at ih3; exact ⟨⟨ih1, ih2⟩, by omega⟩
  | mdata _ ih | proj _ _ _ ih => exact ih

theorem trExprCastB_empty_bvr_zero {InBound bud env oc lkenv lps v e e'}
    (h : TrExprCastB InBound bud env oc lkenv lps v .empty e e') :
    e.structLooseBVarRange = 0 :=
  Nat.le_zero.mp (trExprCastB_bvr_le_entries h)

theorem trExprCastB_lkApps_iff {InBound bud env oc lkenv lps v Δ}
    {f : LkExpr} {args : List LkExpr} {e' : VExpr} :
    TrExprCastB InBound bud env oc lkenv lps v Δ (lkApps f args) e' ↔
      ∃ f' args', TrExprCastB InBound bud env oc lkenv lps v Δ f f' ∧
        ListRel (TrExprCastB InBound bud env oc lkenv lps v Δ) args args' ∧
        e' = VExpr.apps f' args' := by
  induction args generalizing f with
  | nil =>
    constructor
    · intro h; exact ⟨e', [], h, .nil, rfl⟩
    · rintro ⟨_, _, hf, hfa, rfl⟩; cases hfa; exact hf
  | cons a rest ih =>
    constructor
    · intro h
      obtain ⟨fa', rest', hfa, hrel, rfl⟩ := ih.mp h
      cases hfa with | app hf ha => exact ⟨_, _ :: rest', hf, .cons ha hrel, rfl⟩
    · rintro ⟨f', args', hf, hrel, rfl⟩
      cases hrel with | cons ha hrel' => exact ih.mpr ⟨.app f' _, _, .app hf ha, hrel', rfl⟩

theorem isRecProjAppCastB_hasType {InBound bud env oc U v Γ I ls params idxs e' isRec nfields
    curIdx s projE projTy}
    (h : IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    HasTypeCastB InBound bud env oc U v Γ projE projTy := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; exact hT

end

/-! ### `TrProjCastB` & `TrExprCastB` Commutation (`liftN`, `subst`, `instL`, `append_tail`,
`ctxConv`) -/

private theorem trProjPeelParamsCastB_liftN {InBound bud env oc U n k v Γ Γ' r rOut ps}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hl : CtxLift k n Γ Γ')
    (h : TrProjPeelParamsCastB InBound bud env oc U v Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U v Γ' (r.liftN n k)
      (ps.map (fun p => p.liftN n k)) (rOut.liftN n k) := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps0 rOut0 u hBu hdeq hp _ ih =>
    have h1 := hdeq.liftN hcl hcur hl; simp only [VExpr.liftN] at h1
    have h2 : (body.inst p 0).liftN n k = (body.liftN n (k + 1)).inst (p.liftN n k) 0 := by
      simpa [Nat.sub_zero] using VExpr.liftN_inst_le body p n 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .cons hBu h1 (hp.liftN hcl hcur hl) ih

private theorem trProjPeelParamsCastB_inst {InBound bud env oc U k v e0 A0 Γ Γ' r rOut ps}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oc U v e0 A0 k Γ Γ')
    (h : TrProjPeelParamsCastB InBound bud env oc U v Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U v Γ' (r.inst e0 k)
      (ps.map (fun p => p.inst e0 k)) (rOut.inst e0 k) := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps0 rOut0 u hBu hdeq hp _ ih =>
    have h1 := hdeq.subst hcl hcur hs; simp only [VExpr.inst] at h1
    have h2 : (body.inst p 0).inst e0 k = (body.inst e0 (k + 1)).inst (p.inst e0 k) 0 := by
      simpa [Nat.sub_zero] using VExpr.inst_inst body p e0 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .cons hBu h1 (hp.subst hcl hcur hs) ih

private theorem trProjPeelParamsCastB_instL {InBound bud env oc U U' v Γ us' r rOut ps}
    (hwf : ∀ l ∈ us', l.WF U')
    (h : TrProjPeelParamsCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0)
      Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) (r.instL us')
      (ps.map (VExpr.instL us')) (rOut.instL us') := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps0 rOut0 u hBu hdeq hp _ ih =>
    have h1 := isDefEqCastB_instL hwf hdeq; simp only [VExpr.instL] at h1
    rw [VExpr.instL_inst] at ih
    exact .cons (by rwa [vLevel_eval_inst_ib]) h1 (isDefEqCastB_instL hwf hp) ih

private theorem trProjPeelParamsCastB_ctxConv {InBound bud env oc U v Γ1 Γ2 r rOut ps}
    (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2)
    (h : TrProjPeelParamsCastB InBound bud env oc U v Γ1 r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U v Γ2 r ps rOut := by
  induction h with
  | nil => exact .nil
  | cons hBu hdeq hp _ ih =>
    exact .cons hBu (isDefEqCastB_ctxConv hcc hdeq) (isDefEqCastB_ctxConv hcc hp) ih

private theorem trProjPeelParamsCastB_append_tail {InBound bud env oc U v Γ Γtail r rOut ps}
    (h : TrProjPeelParamsCastB InBound bud env oc U v Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U v (Γ ++ Γtail) r ps rOut := by
  induction h with
  | nil => exact .nil
  | cons hBu hdeq hp _ ih =>
    exact .cons hBu (isDefEqCastB_append_tail hdeq) (isDefEqCastB_append_tail hp) ih

private theorem isRecProjAppCastB_liftN {InBound bud env oc U n k v Γ Γ' I ls params idxs e'
    isRec nfields curIdx s projE projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hl : CtxLift k n Γ Γ')
    (h : IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U v Γ' I ls (params.map (fun p => p.liftN n k))
      (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields curIdx s
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs, motive.liftN n k, minor.liftN n k,
    vLiftTelC n mDom k, mBody.liftN n (k + mDom.length),
    vLiftTelC n fTys k, vLiftTelC n ihTys (k + fTys.length),
    hrc, hls, hlen, hwf, by rw [vLiftTelC_len, List.length_map, hmd],
    by rw [hmeq, vExpr_liftN_lamsC], hBs,
    by simpa [VExpr.liftN, VExpr.liftN_apps, List.map_append] using hmdef.liftN hcl hcur hl,
    hlt, by rw [vLiftTelC_len, hft], fun hnr => by simp [hih hnr, vLiftTelC], ?_,
    by rw [heq, VExpr.liftN_apps]; simp [VExpr.liftN, List.map_append], hty.liftN hcl hcur hl⟩
  rw [hmin, vExpr_liftN_lamsC, vLiftTelC_app]
  simp [VExpr.liftN, List.length_append, vLiftTelC_len,
    show ¬ (k + (fTys.length + ihTys.length) ≤ ihTys.length + (nfields - 1 - curIdx)) by omega]

private theorem isRecProjAppCastB_inst {InBound bud env oc U k v e0 A0 Γ Γ' I ls params idxs e'
    isRec nfields curIdx s projE projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oc U v e0 A0 k Γ Γ')
    (h : IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U v Γ' I ls (params.map (fun p => p.inst e0 k))
      (idxs.map (fun p => p.inst e0 k)) (e'.inst e0 k) isRec nfields curIdx s
      (projE.inst e0 k) (projTy.inst e0 k) := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs, motive.inst e0 k, minor.inst e0 k,
    vInstTelC e0 mDom k, mBody.inst e0 (k + mDom.length),
    vInstTelC e0 fTys k, vInstTelC e0 ihTys (k + fTys.length),
    hrc, hls, hlen, hwf, by rw [vInstTelC_len, List.length_map, hmd],
    by rw [hmeq, vExpr_inst_lamsC], hBs,
    by simpa [VExpr.inst, VExpr.inst_apps, List.map_append] using hmdef.subst hcl hcur hs,
    hlt, by rw [vInstTelC_len, hft], fun hnr => by simp [hih hnr, vInstTelC], ?_,
    by rw [heq, VExpr.inst_apps]; simp [VExpr.inst, List.map_append], hty.subst hcl hcur hs⟩
  rw [hmin, vExpr_inst_lamsC, vInstTelC_app]
  simp [VExpr.inst, List.length_append, vInstTelC_len,
    show ihTys.length + (nfields - 1 - curIdx) < k + (fTys.length + ihTys.length) by omega]

private theorem isRecProjAppCastB_instL {InBound bud env oc U U' v Γ us' I ls params idxs e'
    isRec nfields curIdx s projE projTy} (hwf : ∀ l ∈ us', l.WF U')
    (h : IsRecProjAppCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0)
      Γ I ls params idxs e' isRec nfields curIdx s projE projTy) :
    IsRecProjAppCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) I (ls.map (VLevel.inst us'))
      (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us')) (e'.instL us') isRec nfields
      curIdx (s.inst us') (projE.instL us') (projTy.instL us') := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, _, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  refine ⟨rci, recLs.map (VLevel.inst us'), motive.instL us', minor.instL us',
    mDom.map (VExpr.instL us'), mBody.instL us', fTys.map (VExpr.instL us'),
    ihTys.map (VExpr.instL us'), hrc, ?_, by simp [hlen],
    fun l hl => by obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf l0 hwf,
    by simp [hmd], by rw [hmeq, vExpr_instL_lamsC], by rwa [vLevel_eval_inst_ib],
    by simpa [VExpr.instL, VExpr.instL_apps, List.map_append] using isDefEqCastB_instL hwf hmdef,
    hlt, by simp [hft], fun hnr => by simp [hih hnr],
    by rw [hmin, vExpr_instL_lamsC, List.map_append]; simp [VExpr.instL],
    by rw [heq, VExpr.instL_apps]; simp [VExpr.instL, List.map_append], isDefEqCastB_instL hwf hty⟩
  rcases hls with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem isRecProjAppCastB_ctxConv {InBound bud env oc U v Γ1 Γ2 I ls params idxs e'
    isRec nfields curIdx s projE projTy}
    (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2)
    (h : IsRecProjAppCastB InBound bud env oc U v Γ1 I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U v Γ2 I ls params idxs e' isRec nfields curIdx s
      projE projTy := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  exact ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys, hrc, hls, hlen, hwf, hmd, hmeq, hBs,
    isDefEqCastB_ctxConv hcc hmdef, hlt, hft, hih, hmin, heq, isDefEqCastB_ctxConv hcc hty⟩

private theorem isRecProjAppCastB_append_tail {InBound bud env oc U v Γ Γtail I ls params idxs e'
    isRec nfields curIdx s projE projTy}
    (h : IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U v (Γ ++ Γtail) I ls params idxs e' isRec nfields curIdx
      s projE projTy := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heq, hty⟩
  exact ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys, hrc, hls, hlen, hwf, hmd, hmeq, hBs,
    isDefEqCastB_append_tail hmdef, hlt, hft, hih, hmin, heq, isDefEqCastB_append_tail hty⟩

private theorem trProjFieldsCastB_liftN {InBound bud env oc U n k v Γ Γ' I ls params idxs e'
    isRec nfields isProp r curIdx rem projE projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hl : CtxLift k n Γ Γ')
    (h : TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U v Γ' I ls (params.map (fun p => p.liftN n k))
      (idxs.map (fun p => p.liftN n k)) (e'.liftN n k) isRec nfields isProp
      (r.liftN n k) curIdx rem (projE.liftN n k) (projTy.liftN n k) := by
  induction h with
  | done hBu hdeq hBs hdom hguard hrec =>
    exact .done hBu (by simpa [VExpr.liftN] using hdeq.liftN hcl hcur hl) hBs
      (hdom.liftN hcl hcur hl) (fun hp => (hguard hp).liftN hcl hcur hl)
      (isRecProjAppCastB_liftN hcl hcur hl hrec)
  | @stepNonDep _ _ body _ _ _ _ _ hBu hdeq hnb _ ih =>
    have h1 := hdeq.liftN hcl hcur hl; simp only [VExpr.liftN] at h1
    have h2 : (body.inst (.sort .zero) 0).liftN n k =
        (body.liftN n (k + 1)).inst (.sort .zero) 0 := by
      simpa [VExpr.liftN, Nat.sub_zero] using
        VExpr.liftN_inst_le body (.sort .zero) n 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepNonDep hBu h1 (by rw [vExpr_hasBVar_liftN_gt_ib (Nat.zero_lt_succ k)]; exact hnb) ih
  | @stepDep _ _ body projCur _ _ _ _ _ _ hBu hdeq hb hBs hdom hguard hrec _ ih =>
    have h1 := hdeq.liftN hcl hcur hl; simp only [VExpr.liftN] at h1
    have h2 : (body.inst projCur 0).liftN n k =
        (body.liftN n (k + 1)).inst (projCur.liftN n k) 0 := by
      simpa [Nat.sub_zero] using VExpr.liftN_inst_le body projCur n 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepDep hBu h1 (by rw [vExpr_hasBVar_liftN_gt_ib (Nat.zero_lt_succ k)]; exact hb) hBs
      (hdom.liftN hcl hcur hl) (fun hp => (hguard hp).liftN hcl hcur hl)
      (isRecProjAppCastB_liftN hcl hcur hl hrec) ih

private theorem trProjFieldsCastB_inst {InBound bud env oc U k v e0 A0 Γ Γ' I ls params idxs e'
    isRec nfields isProp r curIdx rem projE projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oc U v e0 A0 k Γ Γ')
    (h : TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U v Γ' I ls (params.map (fun p => p.inst e0 k))
      (idxs.map (fun p => p.inst e0 k)) (e'.inst e0 k) isRec nfields isProp
      (r.inst e0 k) curIdx rem (projE.inst e0 k) (projTy.inst e0 k) := by
  induction h with
  | done hBu hdeq hBs hdom hguard hrec =>
    exact .done hBu (by simpa [VExpr.inst] using hdeq.subst hcl hcur hs) hBs
      (hdom.subst hcl hcur hs) (fun hp => (hguard hp).subst hcl hcur hs)
      (isRecProjAppCastB_inst hcl hcur hs hrec)
  | @stepNonDep _ _ body _ _ _ _ _ hBu hdeq hnb _ ih =>
    have h1 := hdeq.subst hcl hcur hs; simp only [VExpr.inst] at h1
    have h2 : (body.inst (.sort .zero) 0).inst e0 k =
        (body.inst e0 (k + 1)).inst (.sort .zero) 0 := by
      simpa [VExpr.inst, Nat.sub_zero] using
        VExpr.inst_inst body (.sort .zero) e0 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepNonDep hBu h1 (by rw [vExpr_hasBVar_inst_gt_ib (Nat.zero_lt_succ k)]; exact hnb) ih
  | @stepDep _ _ body projCur _ _ _ _ _ _ hBu hdeq hb hBs hdom hguard hrec _ ih =>
    have h1 := hdeq.subst hcl hcur hs; simp only [VExpr.inst] at h1
    have h2 : (body.inst projCur 0).inst e0 k =
        (body.inst e0 (k + 1)).inst (projCur.inst e0 k) 0 := by
      simpa [Nat.sub_zero] using VExpr.inst_inst body projCur e0 0 k (Nat.zero_le k)
    rw [h2] at ih
    exact .stepDep hBu h1 (by rw [vExpr_hasBVar_inst_gt_ib (Nat.zero_lt_succ k)]; exact hb) hBs
      (hdom.subst hcl hcur hs) (fun hp => (hguard hp).subst hcl hcur hs)
      (isRecProjAppCastB_inst hcl hcur hs hrec) ih

private theorem trProjFieldsCastB_ctxConv {InBound bud env oc U v Γ1 Γ2 I ls params idxs e'
    isRec nfields isProp r curIdx rem projE projTy}
    (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2)
    (h : TrProjFieldsCastB InBound bud env oc U v Γ1 I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U v Γ2 I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy := by
  induction h with
  | done hBu hdeq hBs hdom hguard hrec =>
    exact .done hBu (isDefEqCastB_ctxConv hcc hdeq) hBs (isDefEqCastB_ctxConv hcc hdom)
      (fun hp => isDefEqCastB_ctxConv hcc (hguard hp)) (isRecProjAppCastB_ctxConv hcc hrec)
  | stepNonDep hBu hdeq hnb _ ih => exact .stepNonDep hBu (isDefEqCastB_ctxConv hcc hdeq) hnb ih
  | stepDep hBu hdeq hb hBs hdom hguard hrec _ ih =>
    exact .stepDep hBu (isDefEqCastB_ctxConv hcc hdeq) hb hBs (isDefEqCastB_ctxConv hcc hdom)
      (fun hp => isDefEqCastB_ctxConv hcc (hguard hp)) (isRecProjAppCastB_ctxConv hcc hrec) ih

private theorem trProjFieldsCastB_append_tail {InBound bud env oc U v Γ Γtail I ls params idxs e'
    isRec nfields isProp r curIdx rem projE projTy}
    (h : TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U v (Γ ++ Γtail) I ls params idxs e' isRec nfields isProp
      r curIdx rem projE projTy := by
  induction h with
  | done hBu hdeq hBs hdom hguard hrec =>
    exact .done hBu (isDefEqCastB_append_tail hdeq) hBs (isDefEqCastB_append_tail hdom)
      (fun hp => isDefEqCastB_append_tail (hguard hp)) (isRecProjAppCastB_append_tail hrec)
  | stepNonDep hBu hdeq hnb _ ih => exact .stepNonDep hBu (isDefEqCastB_append_tail hdeq) hnb ih
  | stepDep hBu hdeq hb hBs hdom hguard hrec _ ih =>
    exact .stepDep hBu (isDefEqCastB_append_tail hdeq) hb hBs (isDefEqCastB_append_tail hdom)
      (fun hp => isDefEqCastB_append_tail (hguard hp)) (isRecProjAppCastB_append_tail hrec) ih

private theorem trProjCastB_liftN {InBound bud env oc lkenv U n k v Γ Γ' sn idx e' eTy projE
    projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hl : CtxLift k n Γ Γ')
    (h : TrProjCastB InBound bud env oc lkenv U v Γ sn idx e' eTy projE projTy) :
    TrProjCastB InBound bud env oc lkenv U v Γ' sn idx (e'.liftN n k) (eTy.liftN n k)
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hfields⟩
  have hclC : (cci.type.instL ls).ClosedN k :=
    VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 _ _ hcc).2)
  refine ⟨iv, cNm, cv, cci, ls, params.map (fun p => p.liftN n k),
    idxs.map (fun p => p.liftN n k), uTy, rF.liftN n k,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, by simp [hpl], by simp [hil], hBu,
    by simpa [VExpr.liftN, VExpr.liftN_apps, List.map_append] using hdeq.liftN hcl hcur hl,
    by
      have hp := trProjPeelParamsCastB_liftN hcl hcur hl hpeel
      rwa [VExpr.liftN_closed hclC] at hp,
    trProjFieldsCastB_liftN hcl hcur hl hfields⟩

private theorem trProjCastB_inst {InBound bud env oc lkenv U k v e0 A0 Γ Γ' sn idx e' eTy projE
    projTy}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oc U v e0 A0 k Γ Γ')
    (h : TrProjCastB InBound bud env oc lkenv U v Γ sn idx e' eTy projE projTy) :
    TrProjCastB InBound bud env oc lkenv U v Γ' sn idx (e'.inst e0 k) (eTy.inst e0 k)
      (projE.inst e0 k) (projTy.inst e0 k) := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hfields⟩
  have hclC : (cci.type.instL ls).ClosedN k :=
    VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 _ _ hcc).2)
  refine ⟨iv, cNm, cv, cci, ls, params.map (fun p => p.inst e0 k),
    idxs.map (fun p => p.inst e0 k), uTy, rF.inst e0 k,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, by simp [hpl], by simp [hil], hBu,
    by simpa [VExpr.inst, VExpr.inst_apps, List.map_append] using hdeq.subst hcl hcur hs,
    by have hp := trProjPeelParamsCastB_inst hcl hcur hs hpeel; rwa [VExpr.inst_closed hclC] at hp,
    trProjFieldsCastB_inst hcl hcur hs hfields⟩

public theorem trProjCastB_ctxConv {InBound bud env oc lkenv U v Γ1 Γ2 sn idx e' eTy projE projTy}
    (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2)
    (h : TrProjCastB InBound bud env oc lkenv U v Γ1 sn idx e' eTy projE projTy) :
    TrProjCastB InBound bud env oc lkenv U v Γ2 sn idx e' eTy projE projTy := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc', hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hfields⟩
  exact ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF, hfi, hct, hfc, hci, hnp, hidx, hcc', hlen,
    hwf, hpl, hil, hBu, isDefEqCastB_ctxConv hcc hdeq, trProjPeelParamsCastB_ctxConv hcc hpeel,
    trProjFieldsCastB_ctxConv hcc hfields⟩

private theorem trProjCastB_append_tail {InBound bud env oc lkenv U v Γ Γtail sn idx e' eTy projE
    projTy}
    (h : TrProjCastB InBound bud env oc lkenv U v Γ sn idx e' eTy projE projTy) :
    TrProjCastB InBound bud env oc lkenv U v (Γ ++ Γtail) sn idx e' eTy projE projTy := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc', hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hfields⟩
  exact ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF, hfi, hct, hfc, hci, hnp, hidx, hcc', hlen,
    hwf, hpl, hil, hBu, isDefEqCastB_append_tail hdeq, trProjPeelParamsCastB_append_tail hpeel,
    trProjFieldsCastB_append_tail hfields⟩

private def vLCtxLiftEntriesC (n : Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.liftN n (vlamCount rest))) :: vLCtxLiftEntriesC n rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.liftN n (vlamCount rest)) (val.liftN n (vlamCount rest))) ::
      vLCtxLiftEntriesC n rest

private theorem vLCtxLiftEntriesC_len (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxLiftEntriesC n es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxLiftEntriesC, ih]

private theorem vLCtxLiftEntriesC_vlam (n : Nat) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxLiftEntriesC n es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxLiftEntriesC, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem ctxLift_vLCtxLiftEntriesC (esPre esMid esTail : List (Option LkName × VLocalDecl)) :
    CtxLift (vlamCount esPre) (vlamCount esMid)
      (vLCtxToVCtx (esPre ++ esTail))
      (vLCtxToVCtx (vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxLiftEntriesC,
      vLCtxToVCtx_append]
    exact CtxLift.zero rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxLiftEntriesC]
      exact CtxLift.succ ih
    | vlet _ _ => simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxLiftEntriesC]; exact ih

private theorem vLCtxLookupBVar_lift_preC (n : Nat)
    (esPre es1 es2 : List (Option LkName × VLocalDecl))
    {i : Nat} (hlt : i < esPre.length) {e' : VExpr}
    (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntriesC n esPre ++ es2) i = some (e'.liftN n (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntriesC, vLCtxLookupBVar, VExpr.liftN, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxLiftEntriesC, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact (VExpr.liftN_liftN_comm r 1 n 0 (vlamCount rest) (Nat.zero_le _)).symm
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxLiftEntriesC, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxLiftEntriesC, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem vLCtxLookupBVar_lift_insertC
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar (esPre ++ esTail) i = some e') :
    vLCtxLookupBVar (vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid ++ esTail)
      (if esPre.length ≤ i then i + esMid.length else i) =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  by_cases hle : esPre.length ≤ i
  · rw [ite_eq_left hle]
    rw [show i = esPre.length + (i - esPre.length) by omega, vLCtxLookupBVar_skip_prefix esPre] at h
    cases hm : vLCtxLookupBVar esTail (i - esPre.length) with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have hidx : i + esMid.length =
          (vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid).length + (i - esPre.length) := by
        simp [vLCtxLiftEntriesC_len]; omega
      rw [hidx, vLCtxLookupBVar_skip_prefix, hm, Option.map_some, Option.some.injEq]
      have hvc : vlamCount (vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid) =
          vlamCount esPre + vlamCount esMid := by
        simp only [vlamCount, vLCtxToVCtx_append, List.length_append]
        have hv := vLCtxLiftEntriesC_vlam (vlamCount esMid) esPre
        simp only [vlamCount] at hv; rw [hv]
      rw [hvc, VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega)]
  · rw [ite_eq_right hle, List.append_assoc]
    exact vLCtxLookupBVar_lift_preC (vlamCount esMid) esPre esTail (esMid ++ esTail) (by omega) h

private theorem vLCtxLiftEntriesC_none (n : Nat) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxLiftEntriesC n es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem vLCtxLookupFVar_skip_disjC (esMid esTail : List (Option LkName × VLocalDecl))
    (id : LkName) (hfresh : ∀ entry ∈ esMid, entry.1 ≠ some id) :
    vLCtxLookupFVar (esMid ++ esTail) id =
      (vLCtxLookupFVar esTail id).map (fun e => e.liftN (vlamCount esMid) 0) := by
  induction esMid with
  | nil =>
    simp only [List.nil_append, vlamCount, vLCtxToVCtx]
    cases vLCtxLookupFVar esTail id <;> simp [VExpr.liftN_zero]
  | cons entry rest ih =>
    have hne := hfresh entry List.mem_cons_self
    have hr := ih fun x hx => hfresh x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; cases d with
    | vlam ty =>
      have hstep : vLCtxLookupFVar ((fv?, .vlam ty) :: (rest ++ esTail)) id =
          (vLCtxLookupFVar (rest ++ esTail) id).map (fun e => e.liftN 1 0) := by
        cases fv? with
        | none => rfl
        | some fv =>
          have hbf : (fv == id) = false := beq_eq_false_iff_ne.mpr (fun heq => hne (heq ▸ rfl))
          simp [vLCtxLookupFVar, hbf]
      rw [List.cons_append, hstep, hr, Option.map_map]
      simp only [vlamCount, vLCtxToVCtx, List.length_cons]
      cases vLCtxLookupFVar esTail id with
      | none => rfl
      | some r => simp [Function.comp_def, VExpr.liftN_liftN_same]
    | vlet _ _ =>
      cases fv? with
      | none => simpa [List.cons_append, vLCtxLookupFVar, vlamCount, vLCtxToVCtx] using hr
      | some fv =>
        have hbf : (fv == id) = false := beq_eq_false_iff_ne.mpr (fun heq => hne (heq ▸ rfl))
        simpa [List.cons_append, vLCtxLookupFVar, hbf, vlamCount, vLCtxToVCtx] using hr

private theorem vLCtxLookupFVar_lift_insertC
    (esPre esMid esTail : List (Option LkName × VLocalDecl)) (id : LkName) {e' : VExpr}
    (hnone : ∀ y ∈ esPre, y.1 = none) (hfresh : ∀ entry ∈ esMid, entry.1 ≠ some id)
    (h : vLCtxLookupFVar (esPre ++ esTail) id = some e') :
    vLCtxLookupFVar (vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid ++ esTail) id =
      some (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  rw [vLCtxLookupFVar_skip_none_prefix esPre esTail hnone] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [List.append_assoc, vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxLiftEntriesC_none _ hnone),
      vLCtxLookupFVar_skip_disjC esMid esTail id hfresh, hm, Option.map_some, Option.map_some,
      Option.some.injEq, vLCtxLiftEntriesC_vlam, VExpr.liftN_liftN_same,
      VExpr.liftN_liftN_add r (vlamCount esPre) (vlamCount esMid) 0 (vlamCount esPre)
        (Nat.zero_le _) (by omega), Nat.add_comm]

private theorem trExprCastB_liftLooseBVars_aux {InBound bud env oc lkenv lps v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {esMid : List (Option LkName × VLocalDecl)} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprCastB InBound bud env oc lkenv lps v Δ e e') :
    ∀ (esPre esTail : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ esTail⟩ → LkExprFVarsDisj esMid e →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxLiftEntriesC (vlamCount esMid) esPre ++ esMid ++ esTail⟩
        (e.liftLooseBVarsPure esPre.length esMid.length)
        (e'.liftN (vlamCount esMid) (vlamCount esPre)) := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro esPre esTail _ hΔ _; subst hΔ; unfold LkExpr.liftLooseBVarsPure
    by_cases h0 : esMid.length = 0
    · rw [ite_eq_left h0]; have hnil := List.eq_nil_of_length_eq_zero h0; subst hnil
      simpa using TrExprCastB.bvar (vLCtxLookupBVar_lift_insertC esPre [] esTail i _ hlu)
    · rw [ite_eq_right h0]; dsimp only
      have h1 := vLCtxLookupBVar_lift_insertC esPre esMid esTail i _ hlu
      by_cases hle : esPre.length ≤ i
      · rw [ite_eq_left hle] at h1 ⊢; exact .bvar h1
      · rw [ite_eq_right hle] at h1 ⊢; exact .bvar h1
  | fvar hlu =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ
    have hlf := vLCtxLookupFVar_lift_insertC esPre esMid esTail _ hnone hdisj hlu
    unfold LkExpr.liftLooseBVarsPure; split <;> exact .fvar hlf
  | sort hu => intro _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .sort hu
  | const hus => intro _ _ _ _ _; unfold LkExpr.liftLooseBVarsPure; split <;> exact .const hus
  | app _ _ ihf iha =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_app]
    exact .app (ihf esPre esTail hnone hΔ hdisj.1) (iha esPre esTail hnone hΔ hdisj.2)
  | lam _ _ iht ihb =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_lam]
    exact .lam (iht esPre esTail hnone hΔ hdisj.1)
      (ihb ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | forallE _ _ iht ihb =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_forallE]
    exact .forallE (iht esPre esTail hnone hΔ hdisj.1)
      (ihb ((none, .vlam _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
        (by rw [hΔ]; rfl) hdisj.2)
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ; rw [liftB_letE]
    have hl := ctxLift_vLCtxLiftEntriesC esPre esMid esTail
    exact .letE (iht esPre esTail hnone rfl hdisj.1) (ihv esPre esTail hnone rfl hdisj.2.1) hBu
      (htyT.liftN hcl hcur hl) (hvalT.liftN hcl hcur hl)
      (ihb ((none, .vlet _ _) :: esPre) esTail
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y)) rfl hdisj.2.2)
  | lit =>
    intro _ _ _ _ _; rw [vExpr_liftN_trLitC]; unfold LkExpr.liftLooseBVarsPure; split <;> exact .lit
  | mdata _ ih =>
    intro esPre esTail hnone hΔ hdisj; rw [liftB_mdata]
    exact .mdata (ih esPre esTail hnone hΔ hdisj)
  | proj _ heT htrP ih =>
    intro esPre esTail hnone hΔ hdisj; subst hΔ; rw [liftB_proj]
    have hl := ctxLift_vLCtxLiftEntriesC esPre esMid esTail
    exact .proj (ih esPre esTail hnone rfl hdisj) (heT.liftN hcl hcur hl)
      (trProjCastB_liftN hcl hcur hl htrP)

private def vLCtxInstEntriesC (a' : VExpr) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.inst a' (vlamCount rest))) :: vLCtxInstEntriesC a' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.inst a' (vlamCount rest)) (val.inst a' (vlamCount rest))) ::
      vLCtxInstEntriesC a' rest

private theorem vLCtxInstEntriesC_len (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    (vLCtxInstEntriesC a' es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxInstEntriesC, ih]

private theorem vLCtxInstEntriesC_vlam (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    vlamCount (vLCtxInstEntriesC a' es) = vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [vLCtxInstEntriesC, vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem ctxSubstCastB_vLCtxInstEntriesC {InBound bud env oc U v a' A'}
    (esPre esTail : List (Option LkName × VLocalDecl))
    (ha : HasTypeCastB InBound bud env oc U v (vLCtxToVCtx esTail) a' A') :
    CtxSubstCastB InBound bud env oc U v a' A' (vlamCount esPre)
      (vLCtxToVCtx (esPre ++ (none, .vlam A') :: esTail))
      (vLCtxToVCtx (vLCtxInstEntriesC a' esPre ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append, vLCtxInstEntriesC]
    exact CtxSubstCastB.zero ha
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append, vLCtxInstEntriesC]
      exact CtxSubstCastB.succ ih
    | vlet _ _ => simp only [vlamCount, vLCtxToVCtx, List.cons_append, vLCtxInstEntriesC]; exact ih

private theorem vLCtxInstEntriesC_none (a' : VExpr) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ vLCtxInstEntriesC a' es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem vLCtxLookupBVar_inst_preC (a' : VExpr)
    (esPre es1 es2 : List (Option LkName × VLocalDecl)) {i : Nat} (hlt : i < esPre.length)
    {e' : VExpr} (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (vLCtxInstEntriesC a' esPre ++ es2) i =
      some (e'.inst a' (vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntriesC, vLCtxLookupBVar, VExpr.inst, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [vLCtxInstEntriesC, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact VExpr.liftN_inst_ge r a' 1 0 (vlamCount rest) (Nat.zero_le _)
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [vLCtxInstEntriesC, vLCtxLookupBVar, vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [vLCtxInstEntriesC, List.cons_append, vLCtxLookupBVar, vlamCount, vLCtxToVCtx] using
          ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem lkExprFVarsDisj_nilC (e : LkExpr) : LkExprFVarsDisj [] e := by
  induction e with
  | fvar _ => intro _ hm; cases hm
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private theorem lkExprFVarsDisj_cons_noneC {d : VLocalDecl} {es : List (Option LkName × VLocalDecl)}
    {e : LkExpr} (h : LkExprFVarsDisj es e) : LkExprFVarsDisj ((none, d) :: es) e := by
  induction e with
  | fvar _ =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · intro hc; cases hc
    · exact h x hx'
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih h
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial

private theorem trExprCastB_inst1_lam_aux {InBound bud env oc lkenv lps v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {esTail : List (Option LkName × VLocalDecl)} {aE : LkExpr} {A' a' : VExpr}
    (htrA : TrExprCastB InBound bud env oc lkenv lps v ⟨esTail⟩ aE a')
    (haT : HasTypeCastB InBound bud env oc lps.length v (vLCtxToVCtx esTail) a' A')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprCastB InBound bud env oc lkenv lps v Δ e e') :
    ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
      Δ = ⟨esPre ++ (none, .vlam A') :: esTail⟩ →
      LkExprFVarsDisj (vLCtxInstEntriesC a' esPre) aE →
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxInstEntriesC a' esPre ++ esTail⟩
        (e.instantiatePure esPre.length [aE] false) (e'.inst a' (vlamCount esPre)) := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro esPre _ hΔ hd; subst hΔ
    by_cases hlt : i < esPre.length
    · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
      exact .bvar (vLCtxLookupBVar_inst_preC a' esPre ((none, .vlam A') :: esTail) esTail hlt hlu)
    · by_cases heq : i = esPre.length
      · subst heq
        have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlam A') :: esTail) 0
        simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some, VExpr.liftN, Nat.zero_le,
          ↓reduceIte] at h0
        rw [VLCtx.lookupBVar, h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
        have hlift := trExprCastB_liftLooseBVars_aux hcl hcur (esMid := vLCtxInstEntriesC a' esPre)
          htrA [] esTail (fun _ hm => nomatch hm) rfl hd
        simp only [vLCtxLiftEntriesC, List.nil_append, List.length_nil, vlamCount, vLCtxToVCtx,
          vLCtxInstEntriesC_len] at hlift
        have hvc := vLCtxInstEntriesC_vlam a' esPre; simp only [vlamCount] at hvc; rw [hvc] at hlift
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
          List.getD, List.getElem?_cons_zero, Option.getD_some, VExpr.inst]
        by_cases h0p : esPre.length = 0
        · rw [ite_eq_left h0p]; rw [h0p, liftB_zero] at hlift; exact hlift
        · rw [ite_eq_right h0p]; exact hlift
      · have hrel : ¬ (i - esPre.length < 1) := by omega
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
          List.length_singleton, hrel]
        have hi1 : i = esPre.length + ((i - 1 - esPre.length) + 1) := by omega
        have hi2 : i - 1 = (vLCtxInstEntriesC a' esPre).length + (i - 1 - esPre.length) := by
          rw [vLCtxInstEntriesC_len]; omega
        rw [VLCtx.lookupBVar, hi1, vLCtxLookupBVar_skip_prefix] at hlu
        simp only [vLCtxLookupBVar] at hlu
        cases hm : vLCtxLookupBVar esTail (i - 1 - esPre.length) with
        | none => rw [hm] at hlu; cases hlu
        | some r =>
          rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
          apply TrExprCastB.bvar
          rw [VLCtx.lookupBVar, hi2, vLCtxLookupBVar_skip_prefix, hm, Option.map_some,
            Option.some.injEq, vLCtxInstEntriesC_vlam, VExpr.liftN_liftN_same, Nat.add_comm 1,
            VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre)
              (Nat.zero_le _) (by omega)]
  | @fvar _ id _ hlu =>
    intro esPre hn hΔ _; subst hΔ
    rw [VLCtx.lookupFVar, vLCtxLookupFVar_skip_none_prefix esPre _ hn] at hlu
    simp only [vLCtxLookupFVar] at hlu
    cases hm : vLCtxLookupFVar esTail id with
    | none => rw [hm] at hlu; cases hlu
    | some r =>
      rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      apply TrExprCastB.fvar
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_skip_none_prefix _ _ (vLCtxInstEntriesC_none a' hn), hm,
        Option.map_some, Option.some.injEq, vLCtxInstEntriesC_vlam, VExpr.liftN_liftN_same,
        Nat.add_comm 1, VExpr.inst_liftN_ge r a' (vlamCount esPre) 0 (vlamCount esPre)
          (Nat.zero_le _) (by omega)]
  | sort hu => intro _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro esPre hn hΔ hd; rw [instP_app]; exact .app (ihf esPre hn hΔ hd) (iha esPre hn hΔ hd)
  | lam _ _ iht ihb =>
    intro esPre hn hΔ hd; rw [instP_lam]
    exact .lam (iht esPre hn hΔ hd)
      (ihb ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneC hd))
  | forallE _ _ iht ihb =>
    intro esPre hn hΔ hd; rw [instP_forallE]
    exact .forallE (iht esPre hn hΔ hd)
      (ihb ((none, .vlam _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneC hd))
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro esPre hn hΔ hd; subst hΔ; rw [instP_letE]
    have hs := ctxSubstCastB_vLCtxInstEntriesC esPre esTail haT
    exact .letE (iht esPre hn rfl hd) (ihv esPre hn rfl hd) hBu
      (htyT.subst hcl hcur hs) (hvalT.subst hcl hcur hs)
      (ihb ((none, .vlet _ _) :: esPre)
        (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
        rfl (lkExprFVarsDisj_cons_noneC hd))
  | lit => intro _ _ _ _; rw [vExpr_inst_trLitC]; exact .lit
  | mdata _ ih => intro esPre hn hΔ hd; rw [instP_mdata]; exact .mdata (ih esPre hn hΔ hd)
  | proj _ heT htrP ih =>
    intro esPre hn hΔ hd; subst hΔ; rw [instP_proj]
    have hs := ctxSubstCastB_vLCtxInstEntriesC esPre esTail haT
    exact .proj (ih esPre hn rfl hd) (heT.subst hcl hcur hs) (trProjCastB_inst hcl hcur hs htrP)

private theorem trExprCastB_inst1_let_aux {InBound bud env oc lkenv lps v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {esTail : List (Option LkName × VLocalDecl)} {valE : LkExpr} {ty' val' : VExpr}
    (htrV : TrExprCastB InBound bud env oc lkenv lps v ⟨esTail⟩ valE val')
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprCastB InBound bud env oc lkenv lps v Δ e e') :
    ∀ (esPre : List (Option LkName × VLocalDecl)),
      Δ = ⟨esPre ++ (none, .vlet ty' val') :: esTail⟩ → LkExprFVarsDisj esPre valE →
      TrExprCastB InBound bud env oc lkenv lps v ⟨esPre ++ esTail⟩
        (e.instantiatePure esPre.length [valE] false) e' := by
  induction htr with
  | @bvar _ i _ hlu =>
    intro esPre hΔ hd; subst hΔ
    by_cases hlt : i < esPre.length
    · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt esPre ((none, .vlet ty' val') :: esTail)
        esTail hlt] at hlu
      exact .bvar hlu
    · by_cases heq : i = esPre.length
      · subst heq
        have h0 := vLCtxLookupBVar_skip_prefix esPre ((none, .vlet ty' val') :: esTail) 0
        simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some] at h0
        rw [VLCtx.lookupBVar, h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
        have hlift := trExprCastB_liftLooseBVars_aux hcl hcur (esMid := esPre)
          htrV [] esTail (fun _ hm => nomatch hm) rfl hd
        simp only [vLCtxLiftEntriesC, List.nil_append, List.length_nil, vlamCount,
          vLCtxToVCtx] at hlift
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one, List.getD,
          List.getElem?_cons_zero, Option.getD_some]
        by_cases h0p : esPre.length = 0
        · rw [ite_eq_left h0p]; rw [h0p, liftB_zero] at hlift; exact hlift
        · rw [ite_eq_right h0p]; exact hlift
      · have hrel : ¬ (i - esPre.length < 1) := by omega
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
          List.length_singleton, hrel]
        rw [VLCtx.lookupBVar, show i = esPre.length + ((i - 1 - esPre.length) + 1) by omega,
          vLCtxLookupBVar_skip_prefix] at hlu
        simp only [vLCtxLookupBVar] at hlu
        exact .bvar (by
          rw [VLCtx.lookupBVar, show i - 1 = esPre.length + (i - 1 - esPre.length) by omega,
            vLCtxLookupBVar_skip_prefix]; exact hlu)
  | fvar hlu =>
    intro esPre hΔ _; subst hΔ
    rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
  | sort hu => intro _ _ _; exact .sort hu
  | const hus => intro _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro esPre hΔ hd; rw [instP_app]; exact .app (ihf esPre hΔ hd) (iha esPre hΔ hd)
  | lam _ _ iht ihb =>
    intro esPre hΔ hd; rw [instP_lam]
    exact .lam (iht esPre hΔ hd)
      (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneC hd))
  | forallE _ _ iht ihb =>
    intro esPre hΔ hd; rw [instP_forallE]
    exact .forallE (iht esPre hΔ hd)
      (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) (lkExprFVarsDisj_cons_noneC hd))
  | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
    intro esPre hΔ hd; subst hΔ; rw [instP_letE]
    simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
    exact .letE (iht esPre rfl hd) (ihv esPre rfl hd) hBu htyT hvalT
      (ihb ((none, .vlet _ _) :: esPre) rfl (lkExprFVarsDisj_cons_noneC hd))
  | lit => intro _ _ _; exact .lit
  | mdata _ ih => intro esPre hΔ hd; rw [instP_mdata]; exact .mdata (ih esPre hΔ hd)
  | proj _ heT htrP ih =>
    intro esPre hΔ hd; subst hΔ; rw [instP_proj]
    simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at heT htrP
    exact .proj (ih esPre rfl hd) heT htrP

private def vLCtxMapInstLC (us' : List VLevel) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest => (fv?, .vlam (ty.instL us')) :: vLCtxMapInstLC us' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.instL us') (val.instL us')) :: vLCtxMapInstLC us' rest

private theorem vLCtxToVCtx_mapInstLC (us' : List VLevel) (es : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (vLCtxMapInstLC us' es) = (vLCtxToVCtx es).map (VExpr.instL us') := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxMapInstLC, vLCtxToVCtx, ih]

private theorem vLCtxLookupBVar_mapInstLC_append (us' : List VLevel)
    (es0 esTail : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr)
    (h : vLCtxLookupBVar es0 i = some e') :
    vLCtxLookupBVar (vLCtxMapInstLC us' es0 ++ esTail) i = some (e'.instL us') := by
  induction es0 generalizing i e' with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstLC, vLCtxLookupBVar, VExpr.instL]
      | succ j =>
        simp only [vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar rest j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp [vLCtxMapInstLC, vLCtxLookupBVar, ih j r hm, VExpr.instL_liftN]
    | vlet _ _ =>
      cases i with
      | zero => simp [vLCtxLookupBVar] at h; subst h; simp [vLCtxMapInstLC, vLCtxLookupBVar]
      | succ j => simp only [vLCtxLookupBVar] at h; exact ih j e' h

public section

/-- 19-rule `instantiate1` commutation for `lam` / `forallE` binders (`ZERO` 13-rule `env.HasType`
needed — uses 19-rule `HasTypeCastB` across ALL 11 constructors including `.letE` and `.proj`!). -/
theorem trExprCastB_instantiate1_lam {InBound bud env oc lkenv lps v Δ}
    {bodyE aE : LkExpr} {A' B' a' : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hbody : TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') bodyE B')
    (htrA : TrExprCastB InBound bud env oc lkenv lps v Δ aE a')
    (haT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A') :
    TrExprCastB InBound bud env oc lkenv lps v Δ (bodyE.instantiatePure 0 [aE] false)
      (B'.inst a' 0) :=
  trExprCastB_inst1_lam_aux hcl hcur htrA haT hbody [] (fun _ h => nomatch h) (by cases Δ; rfl)
    (lkExprFVarsDisj_nilC aE)

/-- 19-rule `instantiate1` commutation for `letE` binders across ALL 11 constructors. -/
theorem trExprCastB_instantiate1_let {InBound bud env oc lkenv lps v Δ}
    {bodyE valE : LkExpr} {ty' val' e' : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hbody : TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLet none ty' val') bodyE e')
    (htrV : TrExprCastB InBound bud env oc lkenv lps v Δ valE val') :
    TrExprCastB InBound bud env oc lkenv lps v Δ (bodyE.instantiatePure 0 [valE] false) e' :=
  trExprCastB_inst1_let_aux hcl hcur htrV hbody [] (by cases Δ; rfl) (lkExprFVarsDisj_nilC valE)

/-- 19-rule projection non-collapsing safety under universe-level instantiation `us'`. -/
@[expose] def TrProjCastBInstLSafe (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (U U' : Nat) (v : Nat → Nat) (us' : List VLevel) : Prop :=
  ∀ {Γ sn idx e' eTy projE projTy},
    TrProjCastB InBound bud env oc lkenv U (fun i => (us'.map (VLevel.eval v)).getD i 0)
      Γ sn idx e' eTy projE projTy →
    TrProjCastB InBound bud env oc lkenv U' v (Γ.map (VExpr.instL us'))
      sn idx (e'.instL us') (eTy.instL us') (projE.instL us') (projTy.instL us')

/-- 19-rule `lkExprInstantiateLParamsRaw` + weakening from `(ps, .empty)` to `(lps, Δ)`. -/
theorem trExprCastB_instantiateLParamsRaw {InBound bud env oc lkenv ps lps v}
    {us : List LkLevel} {us' : List VLevel} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hproj : TrProjCastBInstLSafe InBound bud env oc lkenv ps.length lps.length v us')
    (htr : TrExprCastB InBound bud env oc lkenv ps (fun i => (us'.map (VLevel.eval v)).getD i 0)
      .empty e e') :
    TrExprCastB InBound bud env oc lkenv lps v Δ
      (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have hwf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env oc lkenv ps (fun i => (us'.map (VLevel.eval v)).getD i 0)
        Δ0 x x' → Δ0.NoFVars →
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxMapInstLC us' Δ0.entries ++ Δ.entries⟩
        (lkExprInstantiateLParamsRaw x ps us) (x'.instL us') := by
    intro Δ0 x x' hx; induction hx with
    | bvar hlu => intro _; exact .bvar (vLCtxLookupBVar_mapInstLC_append us' _ Δ.entries _ _ hlu)
    | @fvar _ id _ hlu =>
      intro hnf; rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
    | sort hu => intro _; exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
    | const hlv => intro _; exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
    | app _ _ ihf iha => intro hnf; exact .app (ihf hnf) (iha hnf)
    | lam _ _ iht ihb =>
      intro hnf
      exact .lam (iht hnf) (ihb fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | forallE _ _ iht ihb =>
      intro hnf
      exact .forallE (iht hnf)
        (ihb fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | @letE Δc _ _ _ _ _ ty' val' _ u' _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro hnf
      have hBu' : InBound ((u'.inst us').eval v) := by rwa [vLevel_eval_inst_ib]
      have ht1 : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxMapInstLC us' Δc.entries ++ Δ.entries))
          (ty'.instL us') (.sort (u'.inst us')) := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLC]
        exact isDefEqCastB_append_tail (isDefEqCastB_instL hwf htyT)
      have hv1 : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxMapInstLC us' Δc.entries ++ Δ.entries))
          (val'.instL us') (ty'.instL us') := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLC]
        exact isDefEqCastB_append_tail (isDefEqCastB_instL hwf hvalT)
      exact .letE (iht hnf) (ihv hnf) hBu' ht1 hv1
        (ihb fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | lit => intro _; rw [vExpr_instL_trLitC]; exact .lit
    | mdata _ ih => intro hnf; exact .mdata (ih hnf)
    | @proj Δc sn idx _ e0' eTy projE projTy _ heT htrP ih =>
      intro hnf
      have he1 : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxMapInstLC us' Δc.entries ++ Δ.entries))
          (e0'.instL us') (eTy.instL us') := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLC]
        exact isDefEqCastB_append_tail (isDefEqCastB_instL hwf heT)
      have hp1 : TrProjCastB InBound bud env oc lkenv lps.length v
          (vLCtxToVCtx (vLCtxMapInstLC us' Δc.entries ++ Δ.entries)) sn idx
          (e0'.instL us') (eTy.instL us') (projE.instL us') (projTy.instL us') := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_mapInstLC]
        exact trProjCastB_append_tail (hproj htrP)
      exact .proj (ih hnf) he1 hp1
  simpa [VLCtx.empty, vLCtxMapInstLC] using haux htr (fun _ hm => nomatch hm)

/-- 19-rule multi-binder `instantiate_rev` soundness for `infer_{lambda,pi,let}`. -/
theorem trExprCastB_instantiateRev_fvars {InBound bud env oc lkenv lps v} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 e)
    (hbvr : e.structLooseBVarRange ≤ bs.length)
    (htr : TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bs ++ Δ.entries⟩
      (e.instantiatePure 0 (bs.map (fun p => LkExpr.fvar p.1)) true) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hnodupRev : ∀ {α : Type} {xs : List α}, xs.Nodup → xs.reverse.Nodup := by
    intro α xs; induction xs with
    | nil => intro _; exact .nil
    | cons a rest ih =>
      intro h; simp only [List.nodup_cons] at h; rw [List.reverse_cons]
      exact List.nodup_append.mpr ⟨ih h.2, by simp, fun x hx y hy hxy => by
        have hya := List.mem_singleton.mp hy; subst hxy; subst hya
        exact h.1 (List.mem_reverse.mp hx)⟩
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact hnodupRev hnd
  have hfvEqBvar : ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ Δ.entries) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ Δ.entries) rel := by
    intro bsRev; induction bsRev with
    | nil => intro _ _ hrel; exact absurd hrel (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro hn rel hrel; rcases p with ⟨fid, d⟩; simp only [List.map_cons, List.nodup_cons] at hn
      cases rel with
      | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
      | succ j =>
        have hj := Nat.lt_of_succ_lt_succ hrel
        have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
          (fun heq => hn.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
        have hr := ih hn.2 j hj
        cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, hr]
  have hfvOther : ∀ (id : LkName), (∀ p ∈ bs, p.1 ≠ id) →
      vLCtxLookupFVar (vLCtxOfBinders bs ++ Δ.entries) id =
        vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ Δ.entries) id := fun id hnot => by
    unfold vLCtxOfBinders vLCtxAnonOfBinders
    have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
    generalize bs.reverse = bsR at hnotR ⊢
    induction bsR with
    | nil => rfl
    | cons p _ ih =>
      rcases p with ⟨fid, d⟩
      have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
      have hr := ih fun x hx => hnotR x (List.mem_cons_of_mem _ hx)
      cases d <;> simp [vLCtxLookupFVar, hne, hr]
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env oc lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ →
        (∀ p ∈ bs, lkExprNoFVar p.1 x) → x.structLooseBVarRange ≤ esPre.length + bs.length →
        TrExprCastB InBound bud env oc lkenv lps v ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩
          (x.instantiatePure esPre.length fvs true) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hnone hΔ _ hb; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.instantiatePure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprCastB.bvar hlu
      · unfold LkExpr.instantiatePure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hlt : i < esPre.length
        · rw [ite_eq_left hlt]; rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxAnonOfBinders bs ++ Δ.entries)
            (vLCtxOfBinders bs ++ Δ.entries) hlt] at hlu
          exact .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
        · rw [ite_eq_right hlt]
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hrel : i - esPre.length < fvs.length := by
            have : i + 1 ≤ esPre.length + bs.length := hb; omega
          rw [ite_eq_left hrel]; simp only [↓reduceIte]
          have hidxLt : bs.length - 1 - (i - esPre.length) < bs.length := by omega
          have hget : fvs.getD (fvs.length - 1 - (i - esPre.length)) (.bvar 0) =
              .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            simp only [fvs, hfl, List.getD, List.getElem?_map,
              List.getElem?_eq_getElem hidxLt, Option.map_some, Option.getD_some,
              List.getElem_reverse]
          rw [hget]
          have hlfv : (if esPre.length = 0 then
              LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1
            else (LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1).liftLooseBVarsPure
              0 esPre.length) = .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            split
            · rfl
            · unfold LkExpr.liftLooseBVarsPure; split <;> rfl
          rw [hlfv]; apply TrExprCastB.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            vLCtxOfBinders, hfvEqBvar bs.reverse hndR (i - esPre.length) (by simp; omega)]
          rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [← show esPre.length + (i - esPre.length) = i by omega,
            vLCtxLookupBVar_skip_prefix esPre] at hlu
          exact hlu
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ hfr _; subst hΔ
      have hsame : vLCtxLookupFVar (esPre ++ vLCtxOfBinders bs ++ Δ.entries) id =
          vLCtxLookupFVar (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) id := by
        rw [List.append_assoc, List.append_assoc,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          hfvOther id (fun p hp => Ne.symm (hfr p hp))]
      have hres : TrExprCastB InBound bud env oc lkenv lps v
          ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ (.fvar id) x' :=
        .fvar (by rw [VLCtx.lookupFVar, hsame]; exact hlu)
      unfold LkExpr.instantiatePure; split <;> exact hres
    | sort hu => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .sort hu
    | const hus => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_app]
      exact .app (ihf esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (iha esPre hnone hΔ (fun p hp => (hfr p hp).2) hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_lam]
      exact .lam (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_forallE]
      exact .forallE (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl (fun p hp => (hfr p hp).1) hb.1.1)
        (ihv esPre hnone rfl (fun p hp => (hfr p hp).2.1) hb.1.2) hBu htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (fun p hp => (hfr p hp).2.2) (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .lit
    | mdata _ ih =>
      intro esPre hnone hΔ hfr hb; rw [instP_mdata]; exact .mdata (ih esPre hnone hΔ hfr hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hfr hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl hfresh (by simpa using hbvr)

/-- 19-rule multi-binder `abstract` soundness (powering `lk_lctx_mk_pi` in `infer_{lambda,let}`). -/
theorem trExprCastB_abstract_fvars {InBound bud env oc lkenv lps v} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩
      (e.abstractPure 0 (bs.map (fun p => LkExpr.fvar p.1))) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hnodupRev : ∀ {α : Type} {xs : List α}, xs.Nodup → xs.reverse.Nodup := by
    intro α xs; induction xs with
    | nil => intro _; exact .nil
    | cons a rest ih =>
      intro h; simp only [List.nodup_cons] at h; rw [List.reverse_cons]
      exact List.nodup_append.mpr ⟨ih h.2, by simp, fun x hx y hy hxy => by
        have hya := List.mem_singleton.mp hy; subst hxy; subst hya
        exact h.1 (List.mem_reverse.mp hx)⟩
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact hnodupRev hnd
  have hfvEqBvar : ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ Δ.entries) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ Δ.entries) rel := by
    intro bsRev; induction bsRev with
    | nil => intro _ _ hrel; exact absurd hrel (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro hn rel hrel; rcases p with ⟨fid, d⟩; simp only [List.map_cons, List.nodup_cons] at hn
      cases rel with
      | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
      | succ j =>
        have hj := Nat.lt_of_succ_lt_succ hrel
        have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
          (fun heq => hn.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
        have hr := ih hn.2 j hj
        cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, hr]
  have hfvOther : ∀ (id : LkName), (∀ p ∈ bs, p.1 ≠ id) →
      vLCtxLookupFVar (vLCtxOfBinders bs ++ Δ.entries) id =
        vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ Δ.entries) id := fun id hnot => by
    unfold vLCtxOfBinders vLCtxAnonOfBinders
    have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
    generalize bs.reverse = bsR at hnotR ⊢
    induction bsR with
    | nil => rfl
    | cons p _ ih =>
      rcases p with ⟨fid, d⟩
      have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
      have hr := ih fun x hx => hnotR x (List.mem_cons_of_mem _ hx)
      cases d <;> simp [vLCtxLookupFVar, hne, hr]
  have hscanSome : ∀ (off n : Nat) (id : LkName) (xs : List (LkName × VLocalDecl)) (i : Nat),
      (xs.map Prod.fst).Nodup → i + xs.length = n →
      ∀ (j : Nat) (hj : j < xs.length), xs[j].1 = id →
        lkAbstractScan off n (.fvar id) (xs.map fun p => LkExpr.fvar p.1) i =
          some (off + n - (i + j) - 1) := by
    intro off n id xs; induction xs with
    | nil => intro _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons p rest ih =>
      intro i hn hlen j hj hEq; rcases p with ⟨fid, _⟩
      simp only [List.map_cons, List.nodup_cons] at hn
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hEq; subst hEq
        have hnone : lkAbstractScan off n (.fvar fid) (rest.map fun p => LkExpr.fvar p.1) (i + 1) =
            none := by
          have hnot := hn.1; clear ih hlen hj hn; generalize i + 1 = k
          induction rest generalizing k with
          | nil => rfl
          | cons q _ ihq =>
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
        simp [lkAbstractScan, hnone]
      | succ k =>
        simp only [List.getElem_cons_succ] at hEq
        have hrec := ih (i + 1) hn.2 (by simp at hlen; omega) k (Nat.lt_of_succ_lt_succ hj) hEq
        simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]
  have hscanNone : ∀ (off n : Nat) (id : LkName) (xs : List (LkName × VLocalDecl)) (i : Nat),
      (∀ p ∈ xs, p.1 ≠ id) →
      lkAbstractScan off n (.fvar id) (xs.map fun p => LkExpr.fvar p.1) i = none := by
    intro off n id xs; induction xs with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro i hnot; rcases p with ⟨fid, _⟩
      have hbf : (id == fid) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm (hnot (fid, _) List.mem_cons_self))
      simp [lkAbstractScan, ih (i + 1) (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env oc lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ → x.structLooseBVarRange ≤ esPre.length →
        TrExprCastB InBound bud env oc lkenv lps v ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (x.abstractPure esPre.length fvs) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre _ hΔ hb; subst hΔ
      rw [VLCtx.lookupBVar, List.append_assoc] at hlu
      rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxOfBinders bs ++ Δ.entries)
        (vLCtxAnonOfBinders bs ++ Δ.entries) hb] at hlu
      have hres : TrExprCastB InBound bud env oc lkenv lps v
          ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ (.bvar i) x' :=
        .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
      unfold LkExpr.abstractPure; split <;> exact hres
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ _; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.abstractPure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprCastB.fvar hlu
      · unfold LkExpr.abstractPure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hmem : id ∈ bs.map Prod.fst
        · obtain ⟨⟨p1, p2⟩, hp, hpid⟩ := List.mem_map.mp hmem
          dsimp only at hpid; subst hpid
          obtain ⟨j, hjB, hEq⟩ := List.mem_iff_getElem.mp hp
          have hEqB : bs[j].1 = p1 := by rw [hEq]
          rw [hscanSome esPre.length fvs.length p1 bs 0 hnd (by simp [fvs]) j hjB hEqB]; dsimp only
          apply TrExprCastB.bvar
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hidxEq : esPre.length + fvs.length - (0 + j) - 1 =
              esPre.length + (bs.length - 1 - j) := by rw [hfl]; omega
          rw [hidxEq, VLCtx.lookupBVar, List.append_assoc, vLCtxLookupBVar_skip_prefix esPre]
          have hrelLt : bs.length - 1 - j < bs.reverse.length := by simp; omega
          have hrevEq : (bs.reverse[bs.length - 1 - j]'hrelLt).1 = p1 := by
            simp only [List.getElem_reverse,
              show bs.length - 1 - (bs.length - 1 - j) = j by omega, hEqB]
          have hfv := hfvEqBvar bs.reverse hndR (bs.length - 1 - j) hrelLt
          rw [hrevEq] at hfv
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          rw [vLCtxAnonOfBinders, ← hfv]; exact hlu
        · have hnot : ∀ p ∈ bs, p.1 ≠ id := fun p hp heq =>
            hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
          rw [hscanNone esPre.length fvs.length id bs 0 hnot]; dsimp only
          apply TrExprCastB.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            ← hfvOther id hnot]
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          exact hlu
    | sort hu => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .sort hu
    | const hus => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_app]; exact .app (ihf esPre hnone hΔ hb.1) (iha esPre hnone hΔ hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_lam]
      exact .lam (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_forallE]
      exact .forallE (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl hb.1.1) (ihv esPre hnone rfl hb.1.2) hBu htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .lit
    | mdata _ ih => intro esPre hnone hΔ hb; rw [absP_mdata]; exact .mdata (ih esPre hnone hΔ hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl (by omega)

/-- 19-rule dead-let lowering (`lk_lctx_mk_pi(..., remDead = 1)`). -/
theorem trExprCastB_lowerLooseBVars_deadLet {InBound bud env oc lkenv lps v Δ}
    {ty' val' e' : VExpr} {e : LkExpr} (hnb : e.hasLooseBVar 0 = false)
    (htr : TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLet none ty' val') e e') :
    TrExprCastB InBound bud env oc lkenv lps v Δ (e.lowerLooseBVarsPure 1 1) e' := by
  have hc : ∀ n : Nat, ¬ ((1 : Nat) = 0 ∨ n + 1 < 1) := fun _ => by omega
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env oc lkenv lps v Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨esPre ++ (none, .vlet ty' val') :: Δ.entries⟩ →
        x.hasLooseBVar esPre.length = false →
        TrExprCastB InBound bud env oc lkenv lps v ⟨esPre ++ Δ.entries⟩
          (x.lowerLooseBVarsPure (esPre.length + 1) 1) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, beq_eq_false_iff_ne] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; dsimp only
      by_cases hle : esPre.length + 1 ≤ i
      · rw [ite_eq_left hle]; apply TrExprCastB.bvar
        rw [VLCtx.lookupBVar, show i - 1 = esPre.length + ((i - 1) - esPre.length) by omega,
          vLCtxLookupBVar_skip_prefix esPre]
        rw [VLCtx.lookupBVar, show i = esPre.length + ((i - 1) - esPre.length + 1) by omega,
          vLCtxLookupBVar_skip_prefix esPre] at hlu
        simpa [vLCtxLookupBVar] using hlu
      · rw [ite_eq_right hle]
        rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt esPre
          ((none, .vlet ty' val') :: Δ.entries) Δ.entries (by omega)] at hlu
        exact .bvar hlu
    | fvar hlu =>
      intro esPre hΔ _; subst hΔ; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
    | sort hu =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .sort hu
    | const hus =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .const hus
    | app _ _ ihf iha =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .app (ihf esPre hΔ hnb0.1) (iha esPre hΔ hnb0.2)
    | lam _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .lam (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | forallE _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .forallE (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | letE _ _ hBu htyT hvalT _ iht ihv ihb =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .letE (iht esPre rfl hnb0.1.1) (ihv esPre rfl hnb0.1.2) hBu htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre) rfl hnb0.2)
    | lit => intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .lit
    | mdata _ ih =>
      intro esPre hΔ hnb0; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .mdata (ih esPre hΔ hnb0)
    | proj _ heT htrP ih =>
      intro esPre hΔ hnb0; subst hΔ; simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at heT htrP
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .proj (ih esPre rfl hnb0) heT htrP
  exact haux htr [] (by cases Δ; rfl) hnb

/-- 19-rule non-dependent `infer_proj` step: if `bodyE.structLooseBVarRange = 0`, `bodyE`
translates in `Δ` directly to `B'.inst projCur 0`. -/
theorem trExprCastB_noLooseBVar0_inst_eq {InBound bud env oc lkenv lps v Δ}
    {A' B' projCur : VExpr} {bodyE projE : LkExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hb0 : bodyE.structLooseBVarRange = 0)
    (htr : TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') bodyE B')
    (htrP : TrExprCastB InBound bud env oc lkenv lps v Δ projE projCur)
    (hPT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx projCur A') :
    TrExprCastB InBound bud env oc lkenv lps v Δ bodyE (B'.inst projCur 0) := by
  have h1 := trExprCastB_instantiate1_lam hcl hcur htr htrP hPT
  rwa [lkExpr_instantiatePure_of_bvr_le (by omega)] at h1

/-- 19-rule forward field-prefix witness for `leanTcInferProjFieldsLoop`. -/
inductive TrProjFieldPrefixCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (I : VName) (ls : List VLevel) (params : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields : Nat) (isPropType : Prop) : VExpr → Nat → VExpr → Prop where
  | zero {r : VExpr} :
      TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType r 0 r
  | stepNonDep {r0 r dom body : VExpr} {k : Nat} {u : VLevel} :
      TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType
        r0 k r →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = false →
      TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType
        r0 (k + 1) (body.inst (.sort .zero) 0)
  | stepDep {r0 r dom body projCur : VExpr} {k : Nat} {u s : VLevel} :
      TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType
        r0 k r →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = true →
      InBound (s.eval v) →
      HasTypeCastB InBound bud env oc U v Γ dom (.sort s) →
      (isPropType → HasTypeCastB InBound bud env oc U v Γ dom (.sort .zero)) →
      IsRecProjAppCastB InBound bud env oc U v Γ I ls params [] e' isRec nfields k s projCur dom →
      TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType
        r0 (k + 1) (body.inst projCur 0)

theorem trProjFieldPrefixCastB_to_fields {InBound bud env oc U v Γ I ls params e' isRec nfields
    isPropType r0 r k projE projTy}
    (hp : TrProjFieldPrefixCastB InBound bud env oc U v Γ I ls params e' isRec nfields isPropType
      r0 k r) :
    ∀ {rem : Nat},
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params [] e' isRec nfields isPropType
        r k rem projE projTy →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params [] e' isRec nfields isPropType
        r0 0 (k + rem) projE projTy := by
  induction hp with
  | zero => intro _ hf; simpa using hf
  | stepNonDep _ hBu hdeq hnb ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFieldsCastB.stepNonDep hBu hdeq hnb hf)
  | stepDep _ hBu hdeq hb hBs hdom hguard hrec ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFieldsCastB.stepDep hBu hdeq hb hBs hdom hguard hrec hf)

/-- 19-rule forward parameter-peeling prefix for `leanTcInferProjParamsLoop`. -/
inductive TrProjPeelPrefixCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) : VExpr → List VExpr → VExpr → Prop where
  | nil {r : VExpr} : TrProjPeelPrefixCastB InBound bud env oc U v Γ r [] r
  | snoc {r0 r dom body p : VExpr} {ps : List VExpr} {u : VLevel} :
      TrProjPeelPrefixCastB InBound bud env oc U v Γ r0 ps r →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
      HasTypeCastB InBound bud env oc U v Γ p dom →
      TrProjPeelPrefixCastB InBound bud env oc U v Γ r0 (ps ++ [p]) (body.inst p 0)

theorem trProjPeelPrefixCastB_to_peelParams {InBound bud env oc U v Γ r0 r ps}
    (h : TrProjPeelPrefixCastB InBound bud env oc U v Γ r0 ps r) :
    TrProjPeelParamsCastB InBound bud env oc U v Γ r0 ps r := by
  have aux : ∀ {r1 ps1}, TrProjPeelPrefixCastB InBound bud env oc U v Γ r0 ps1 r1 →
      ∀ {ps2 rOut2}, TrProjPeelParamsCastB InBound bud env oc U v Γ r1 ps2 rOut2 →
        TrProjPeelParamsCastB InBound bud env oc U v Γ r0 (ps1 ++ ps2) rOut2 := by
    intro _ _ h1; induction h1 with
    | nil => intro _ _ h2; exact h2
    | snoc _ hBu hdeq hp ih =>
      intro _ _ h2; rw [List.append_assoc, List.singleton_append]; exact ih (.cons hBu hdeq hp h2)
  simpa using aux h .nil

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 inBound_max
#assert_std3 inBound_imax
#assert_std3 inBound_imax_succ
#assert_std3 isDefEqCastB_append_tail
#assert_std3 LkExprSortBound
#assert_std3 lkExprSortBound_top
#assert_std3 lkExprSortBound_of_levelsBound
#assert_std3 lkExprSortBound_stripMData
#assert_std3 lkExprLevelsBound_liftLooseBVars
#assert_std3 lkExprLevelsBound_instantiatePure
#assert_std3 lkExprLevelsBound_instFVars
#assert_std3 lkExprSortBound_liftLooseBVars
#assert_std3 lkExprSortBound_instantiatePure
#assert_std3 lkExprSortBound_instFVars
#assert_std3 lkExprSortBound_lkApps_iff
#assert_std3 TrProjPeelParamsCastB
#assert_std3 IsRecProjAppCastB
#assert_std3 TrProjFieldsCastB
#assert_std3 TrProjCastB
#assert_std3 TrExprCastB
#assert_std3 TrExprCastB.no_mvar
#assert_std3 trExprCastB_consistent_bounded
#assert_std3 lkExprNoLetProj
#assert_std3 lkExprNoLetProj_to_noProj
#assert_std3 trExprCastB_iff_trExprS_of_noLetProj
#assert_std3 trExprCastB_eq_of_noProj
#assert_std3 trExprCastB_levelsValid
#assert_std3 trExprCastB_bvr_le_entries
#assert_std3 trExprCastB_empty_bvr_zero
#assert_std3 trExprCastB_lkApps_iff
#assert_std3 isRecProjAppCastB_hasType
#assert_std3 trProjCastB_ctxConv
#assert_std3 trExprCastB_instantiate1_lam
#assert_std3 trExprCastB_instantiate1_let
#assert_std3 TrProjCastBInstLSafe
#assert_std3 trExprCastB_instantiateLParamsRaw
#assert_std3 trExprCastB_instantiateRev_fvars
#assert_std3 trExprCastB_abstract_fvars
#assert_std3 trExprCastB_lowerLooseBVars_deadLet
#assert_std3 trExprCastB_noLooseBVar0_inst_eq
#assert_std3 TrProjFieldPrefixCastB
#assert_std3 trProjFieldPrefixCastB_to_fields
#assert_std3 TrProjPeelPrefixCastB
#assert_std3 trProjPeelPrefixCastB_to_peelParams

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
