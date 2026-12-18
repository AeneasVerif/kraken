/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Inductive & InductiveNested CPS-Spec → Declarative-CIC Soundness Bridge
(`Env/InductiveCicBridge`)

Architecture-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports, `XPost := False`, `<= std3`,
`0` `sorry`) modular staging & semantic refinement layer connecting compiled `c0++1` inductive
declaration checking (`lk_ind_add_core` & `lk_env_add_inductive` inside `600`-fn
`lkAddDeclIndFullMod`) to declarative CIC (`Spec/Inductive`, `Spec/TrEnv`, `Spec/ModelEnv`,
`Spec/Consistency`):

1. **Unified `LkHeapDen`, `TcSoundOps` (unbounded), & `TcSoundOpsB InBound` (bounded)**:
   - Exact callback soundness contracts matching BOTH `LkAddDeclTcOps` (`56` B) AND `LkIndTcOps`
     (`56` B) (`check_fn → HasType`, `ensure_sort_fn → HasType (.sort u)`, `is_prop_fn → HasType
     (.sort .zero)`, `is_def_eq_fn → IsDefEq`, `whnf_fn → IsDefEq`, `ind_check_fn → HasType`),
     ready for direct instantiation by `Env/DeclCicBridge` and Wave 4f-A (`WT36`).
2. **Declarative Preservation Lemmas (`trEnv'_addInduct_pres`, `addInduct_wfStd3StdHooks`,
   `addInduct_wfStd3B8`, `nestedInductReduction_wfStd3StdHooks`,
   `nestedInductReduction_wfStd3B8`)**:
   - Proves `AddInduct` (with domain closure) preserves `TrEnv'` and `TrEnvStd3`,
   - Bridges Phase 1 (`VInductDecl.WF`) and Phase 2 (`NestedInductReduction`) directly to BOTH
     `WFStd3B (fun k => k ≤ 8)` (`0` extra hyps beyond `std3`!) and `WFStd3StdHooks` (parametric
     only in `OmegaInaccessible`).
3. **Compiled `Func.wpRoInd` → CIC Soundness Theorems (`lkAddDeclIndFullMod`)**:
   - `lk_ind_add_core_cic_sound_unbounded` & `lk_ind_add_core_cic_sound_bounded`,
   - `lk_env_add_inductive_cic_sound_unbounded` & `lk_env_add_inductive_cic_sound_bounded`,
   covering BOTH Phase 1 (`nnested = 0`) and Phase 2 (`nnested ≠ 0`) via explicit, candid modular
   staging contracts (`IndCoreSpecRefines[B]` / `IndNestedSpecRefines[B]`) that separate the
   compiled `Inductive`/`InductiveNested` CPS-spec refinement into `Spec.AddInduct` / `InductWFB` /
   `NestedInductReduction` from the proved declarative CIC `WFStd3StdHooks` / `WFStd3B (≤ 8)` /
   `TrEnvStd3` preservation theorems below.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveCicBridge leaked forbidden imports: {bad.toList}"

/-! ## 1. Pointer Denotation (`LkHeapDen`) & Unified TC Callback Contracts (`TcSoundOps[B]`) -/

public section

/-- Explicit heap-realization relation connecting 64-bit C0/`c0++1` heap pointers in `Mem 64`
to pure `Core`/`Env`/`Spec` ASTs and environments. -/
structure LkHeapDen where
  denName  : Mem 64 → BitVec 64 → LkName → Prop
  denLps   : Mem 64 → BitVec 64 → List LkName → Prop
  denExpr  : Mem 64 → BitVec 64 → LkExpr → Prop
  denVExpr : Mem 64 → BitVec 64 → VExpr → Prop
  denLctx  : Mem 64 → BitVec 64 → VLCtx → Prop
  denEnv   : Mem 64 → BitVec 64 → LkEnv → Prop
  denOwn   : Mem 64 → BitVec 64 → LkEnv → List (BitVec 64) → Prop := fun _ _ _ _ => True

/-- Concrete function-pointer table of `LkAddDeclTcOps` + `LkIndTcOps` callbacks. -/
structure LkTcCallbackAddrs where
  checkFn      : BitVec 64
  ensureSortFn : BitVec 64
  isPropFn     : BitVec 64
  isDefEqFn    : BitVec 64
  addIndFn     : BitVec 64
  tcCtx        : BitVec 64
  indWhnfFn    : BitVec 64
  indInferFn   : BitVec 64
  indCheckFn   : BitVec 64
  indEnsSortFn : BitVec 64
  indEnsTypeFn : BitVec 64
  indIsDefEqFn : BitVec 64
  indTcCtx     : BitVec 64
  deriving DecidableEq, Repr

/-- **Unbounded `TcSoundOps` Callback Soundness Contract (`LkAddDeclTcOps` + `LkIndTcOps`)**:
bridges indirect calls through `Ψ : CodeSpecEnv` to declarative CIC `Spec.VEnv.HasType` /
`Spec.VEnv.IsDefEq` (matching Wave 4f-A `WT36`'s `lkTcFull_*_sound` with zero `TcCicCalleeSound`
hypotheses). Every field uses CPS postcondition strengthening (contravariant in caller `Q`),
so no semantic conclusion is ever assumed in the caller's precondition. -/
structure TcSoundOps (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (Ψ : CodeSpecEnv)
    (env : Spec.VEnv) (lkenv : LkEnv) (envPtr : BitVec 64) : Prop where
  codeSpec_mono : CodeSpecMono Ψ
  check_sound :
    ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
        (fun (raw, ()) m1 =>
          Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ e' ty',
              TrExprS env lkenv lps .empty eE e' ∧
              den.denVExpr m1 raw ty' ∧
              env.HasType lps.length [] e' ty' ∧
              e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  ensure_sort_sound :
    ∀ {lps : List LkName} {eE : LkExpr} {e' sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      TrExprS env lkenv lps .empty eE e' → env.HasType lps.length [] e' sortE' →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
        (fun (raw, ()) m1 =>
          Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ u', u'.WF lps.length ∧ env.HasType lps.length [] e' (.sort u') ∧
              den.denVExpr m1 raw (.sort u') ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  is_prop_sound :
    ∀ {lps : List LkName} {tyE : LkExpr} {ty' : VExpr} {tyPtr errPtr : BitVec 64}
      {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      TrExprS env lkenv lps .empty tyE ty' →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
            env.HasType lps.length [] ty' (.sort .zero) ∧ den.denEnv m1 envPtr lkenv ∧
            (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
        (fun _ _ _ _ => False)
  is_def_eq_sound :
    ∀ {lps : List LkName} {val' t' s' : VExpr} {u : VLevel}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      env.HasType lps.length [] val' t' → env.HasType lps.length [] s' (.sort u) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
            env.IsDefEq lps.length [] t' s' (.sort u) ∧ den.denEnv m1 envPtr lkenv ∧
            den.denOwn m1 envPtr lkenv os ∧
            (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  whnf_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {t' A : VExpr} {lctxPtr tPtr : BitVec 64}
      {m : Mem 64} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ → den.denVExpr m tPtr t' →
      env.HasType lps.length Δ.toVCtx t' A →
      Ψ addrs.indWhnfFn [i64, i64, i64, i32, i64] [i64]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, tPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.indWhnfFn [i64, i64, i64, i32, i64] [i64]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, tPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → ∃ r', den.denVExpr m1 r r' ∧ env.IsDefEq lps.length Δ.toVCtx t' r' A))
        (fun _ _ _ _ => False)
  ind_check_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {tE : LkExpr} {lctxPtr tPtr lpsPtr : BitVec 64}
      {m : Mem 64} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ →
      den.denLps m lpsPtr lps → den.denExpr m tPtr tE →
      Ψ addrs.indCheckFn [i64, i64, i64, i32, i64, i64] [i64]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, tPtr, lpsPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.indCheckFn [i64, i64, i64, i32, i64, i64] [i64]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, tPtr, lpsPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          (r ≠ 0#64 → ∃ t' ty',
            TrExprS env lkenv lps Δ tE t' ∧ den.denVExpr m1 r ty' ∧
            env.HasType lps.length Δ.toVCtx t' ty' ∧ t'.WF lps.length Δ.entries.length))
        (fun _ _ _ _ => False)
  ind_is_def_eq_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {t1' t2' A : VExpr} {lctxPtr t1Ptr t2Ptr : BitVec 64}
      {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denLctx m lctxPtr Δ →
      den.denVExpr m t1Ptr t1' → den.denVExpr m t2Ptr t2' →
      env.HasType lps.length Δ.toVCtx t1' A →
      Ψ addrs.indIsDefEqFn [i64, i64, i64, i32, i64, i64] [i32]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, t1Ptr, t2Ptr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.indIsDefEqFn [i64, i64, i64, i32, i64, i64] [i32]
        (addrs.indTcCtx, envPtr, lctxPtr, 1#32, t1Ptr, t2Ptr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧ (r = 1#32 → env.IsDefEq lps.length Δ.toVCtx t1' t2' A))
        (fun _ _ _ _ => False)

/-- **Universe-Bounded `TcSoundOpsB InBound bud okVal` (`InBound := fun k => k ≤ 8`, `0` hyps beyond
`std3`!)**: bounded-universe counterpart of `TcSoundOps` deriving `HasTypeB` / `IsDefEqB` at
every universe valuation permitted by `okVal : List Nat → Prop` (used directly by `AddDeclB` and
`WFStd3B (fun k => k ≤ 8)`). -/
structure TcSoundOpsB (InBound : Nat → Prop) (bud : VBudget) (okVal : List Nat → Prop)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (Ψ : CodeSpecEnv) (env : Spec.VEnv)
    (lkenv : LkEnv) (envPtr : BitVec 64) : Prop extends
    TcSoundOps den addrs Ψ env lkenv envPtr where
  check_bounded :
    ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
        (fun (raw, ()) m1 =>
          Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ e' ty',
              TrExprS env lkenv lps .empty eE e' ∧
              den.denVExpr m1 raw ty' ∧
              env.HasType lps.length [] e' ty' ∧
              e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
              e'.hasConst (fun n => (env.constants n).isNone) = false ∧
              ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
              (∀ us, us.length = lps.length → okVal us →
                HasTypeB InBound bud env lps.length (fun i => us.getD i 0) [] e' ty') ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  is_def_eq_bounded :
    ∀ {lps : List LkName} {val' t' s' : VExpr} {u : VLevel}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      env.HasType lps.length [] val' t' → env.HasType lps.length [] s' (.sort u) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
            env.IsDefEq lps.length [] t' s' (.sort u) ∧
            (∀ us, us.length = lps.length → okVal us →
              ∃ u' : VLevel, InBound (u'.eval (fun i => us.getD i 0)) ∧
                IsDefEqB InBound bud env lps.length (fun i => us.getD i 0) [] t' s' (.sort u')) ∧
            den.denEnv m1 envPtr lkenv ∧
            den.denOwn m1 envPtr lkenv os ∧
            (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)

/-- Every unbounded `TcSoundOps` lifts unconditionally into
`TcSoundOpsB (fun _ => True) VBudget.top okVal` when `EnvUsesOnlyDeclared env` holds (as
established for every `WFStd3StdHooks` environment). -/
theorem TcSoundOps.toBoundedTop {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {env : Spec.VEnv} {lkenv : LkEnv} {envPtr : BitVec 64} (okVal : List Nat → Prop)
    (huses : EnvUsesOnlyDeclared env)
    (hops : TcSoundOps den addrs Ψ env lkenv envPtr) :
    TcSoundOpsB (fun _ => True) VBudget.top okVal den addrs Ψ env lkenv envPtr :=
  { toTcSoundOps := hops
  , check_bounded := fun hE hO hL hX hnd hmv hlb hCall =>
      hops.codeSpec_mono _ _ _ _ _ _ _ (hops.check_sound hE hO hL hX hnd hmv hlb hCall)
        fun _ _ ⟨hq, hs⟩ => ⟨hq, fun herr hraw =>
          let ⟨e', ty', htr, hd, hty, hewf, htwf, hE1, hO1, hEx1, hVx1⟩ := hs herr hraw
          let ⟨huE, _, huT⟩ := isDefEq_usesOnlyDeclared huses
            (fun _ hm => False.elim (List.not_mem_nil hm)) hty
          ⟨e', ty', htr, hd, hty, hewf, htwf, huE, huT,
            fun _ _ _ => isDefEq_to_isDefEqB_top hty, hE1, hO1, hEx1, hVx1⟩⟩
  , is_def_eq_bounded := fun hE hO hT hS hV hSU hCall =>
      hops.codeSpec_mono _ _ _ _ _ _ _ (hops.is_def_eq_sound hE hO hT hS hV hSU hCall)
        fun _ _ ⟨hq, hs⟩ => ⟨hq, fun herr hr =>
          let ⟨hdeq, hE1, hO1, hVx1⟩ := hs herr hr
          ⟨hdeq, fun _ _ _ => ⟨_, trivial, isDefEq_to_isDefEqB_top hdeq⟩, hE1, hO1, hVx1⟩⟩ }

/-! ## 2. Declarative `AddInduct` / `NestedInductReduction` Preservation Lemmas -/

/-- Exact domain-closure condition stating that `lkenv'` extends `lkenv` ONLY with the inductive
type formers, constructors, and recursors declared by `AddInduct` (matching
`declare_inductive_types`, `declare_constructors`, and `declare_recursors` in `Env/Inductive.lean`).
-/
@[expose] def AddInductDomainClosed (lkenv lkenv' : LkEnv) (types : List LkInductiveType) : Prop :=
  ∀ (nm : LkName) (ci : LkConstInfo),
    lkenv'.find? nm = some ci →
    lkenv.find? nm = some ci ∨
    (∃ (d : Nat) (lkIt : LkInductiveType),
      types[d]? = some lkIt ∧
      ((nm = lkIt.name ∧ ∃ iv, ci = .inductInfo iv) ∨
       (∃ (cidx : Nat) (lkC : LkConstructor),
         lkIt.ctors[cidx]? = some lkC ∧ nm = lkC.name ∧ ∃ cv, ci = .ctorInfo cv) ∨
       (nm = vNameToLkName (lkNameToVName lkIt.name).mkRec ∧ ∃ rv, ci = .recInfo rv)))

/-- Lookup-preservation helper: `TrEnv'` is preserved by any domain-closed safe `AddInduct` step! -/
theorem trEnv'_addInduct_pres {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (htr : TrEnv' lkenv env)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env')
    (hdom : AddInductDomainClosed lkenv lkenv' types) :
    TrEnv' lkenv' env' ∧ env'.WF ∧ env.LE env' := by
  obtain ⟨_, _, vd, huv, hnp, hlen, hdecl, hqi, _, hpres, htypes⟩ := hadd
  have hwf' : env'.WF := .decl htr.env_wf hdecl
  have hle : env.LE env' := hdecl.le
  cases hdecl with
  | induct hdwf =>
    refine ⟨⟨hwf', ?_, ?_, ?_⟩, hwf', hle⟩
    · intro nm ci hfind
      rcases hdom nm ci hfind with hold | ⟨d, lkIt, hlkIt, hnew⟩
      · obtain ⟨vc, hvc, hnd, huv', htrE, u, hu⟩ := htr.consts_tr nm ci hold
        exact ⟨vc, hle.1 _ _ hvc, hnd, huv', trExprS_mono_env hle hpres htrE, u, hu.mono_env hle⟩
      · have hdLt : d < vd.types.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hlkIt).1
        obtain ⟨vIt, hvIt⟩ : ∃ vIt, vd.types[d]? = some vIt :=
          ⟨vd.types[d], List.getElem?_eq_getElem hdLt⟩
        obtain ⟨hnmEq, hctLen, _, ⟨iv, hivFind, _, _, _, _, _, _, _, _, _, _, hivTr⟩,
          hctors, ⟨rv, hrvFind, _, _, _, _, _, _, _, _, _, hrvTr⟩⟩ := htypes d lkIt vIt hlkIt hvIt
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨cidx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · rw [hivFind] at hfind; injection hfind with heq; injection heq with heq'
          subst heq'
          have hInEnv : (vd.addInduct env).constants vIt.name =
              some ⟨vd.uvars, vd.indTypeExpr vIt⟩ := by
            have h0 := (addInduct_const_lookup hdwf).1 d hdLt
            have hvEq : vd.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt
              exact Option.some.inj hvIt
            simpa only [hvEq] using h0
          rw [← hnmEq] at hInEnv
          exact ⟨⟨vd.uvars, vd.indTypeExpr vIt⟩, hInEnv, hivTr⟩
        · have hcLt : cidx < vIt.ctors.length := by
            rw [← hctLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
          obtain ⟨vC, hvC⟩ : ∃ vC, vIt.ctors[cidx]? = some vC :=
            ⟨vIt.ctors[cidx], List.getElem?_eq_getElem hcLt⟩
          obtain ⟨hcNmEq, _, ⟨cv, hcvFind, _, _, _, _, _, _, _, hcvTr⟩⟩ :=
            hctors cidx lkC vC hlkC hvC
          rw [hcvFind] at hfind; injection hfind with heq; injection heq with heq'
          subst heq'
          have hInEnv : (vd.addInduct env).constants vC.name =
              some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
            have hvEq : vd.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt
              exact Option.some.inj hvIt
            have hcLt' : cidx < vd.types[d].ctors.length := by rw [hvEq]; exact hcLt
            have h0 := (addInduct_const_lookup hdwf).2.1 d hdLt cidx hcLt'
            have hcEq : vIt.ctors[cidx] = vC := by
              rw [List.getElem?_eq_getElem hcLt] at hvC
              exact Option.some.inj hvC
            simpa only [hvEq, hcEq] using h0
          rw [← hcNmEq] at hInEnv
          exact ⟨⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩, hInEnv, hcvTr⟩
        · rw [hnmEq] at hfind; rw [hrvFind] at hfind
          injection hfind with heq; injection heq with heq'
          subst heq'
          have hInEnv : (vd.addInduct env).constants vIt.name.mkRec =
              some ⟨vd.recUvars, vd.recTypeExpr d vIt⟩ := by
            have h0 := (addInduct_const_lookup hdwf).2.2 d hdLt
            have hvEq : vd.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt
              exact Option.some.inj hvIt
            simpa only [hvEq] using h0
          rw [lkNameToVName_vNameToLkName, hnmEq]
          exact ⟨⟨vd.recUvars, vd.recTypeExpr d vIt⟩, hInEnv, hrvTr⟩
    · intro hq'
      rw [hqi] at hq'
      have hq0 := htr.quot_tr hq'
      exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
        hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv hfd hs
      unfold LkEnv.findDefn? at hfd
      cases hf : lkenv'.find? nm with
      | none => simp [hf] at hfd
      | some ci =>
        rw [hf] at hfd
        cases ci with
        | defnInfo dv0 =>
          simp only [Option.some.injEq] at hfd; subst dv0
          rcases hdom nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
          · have hfd0 : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
            obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr.defns_tr nm dv hfd0 hs
            exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpres htrV, hdeq.mono_env hle⟩
          · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
        | _ => simp at hfd

/-- Every `WFStd3B` environment is closed (`env.Closed`). -/
theorem wfStd3B_closed {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hwfB : WFStd3B InBound bud env) : env.Closed := by
  induction hwfB with
  | empty => exact Spec.VEnv.closed_empty
  | decl _ hstep ih =>
    cases hstep with
    | axPropext _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih vPropextType_wf
    | axQuotSound _ _ _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih vQuotSoundType_wf
    | axClassicalChoice _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih vClassicalChoiceType_wf
    | defn _ _ htwf hvwf _ _ _ _ _ =>
      exact Spec.VEnv.closed_addDefEq (Spec.VEnv.closed_addConstRaw ih htwf)
        ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
    | thm _ _ htwf _ _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih htwf
    | quot _ _ _ _ _ => exact Spec.VEnv.closed_addQuot ih
    | induct hwfb _ => exact VInductDecl.closed_addInduct ih hwfb.wf

/-- Unbounded `WFStd3StdHooks` + `TrEnvStd3` preservation under safe Phase 1 `AddInduct`. -/
theorem addInduct_wfStd3StdHooks {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType} {vd : VInductDecl}
    (htr : TrEnvStd3 lkenv env) (hhooks0 : WFStd3StdHooks env)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env')
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hvd : Spec.VEnv.AddDecl env (.induct vd) env')
    (hStdHooks : RespectsStdHooks (.induct vd)) :
    WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧ env.LE env' := by
  obtain ⟨htr', _, hle⟩ := trEnv'_addInduct_pres htr.toTrEnv' hadd hdom
  have hsh : WFStd3StdHooks env' := .decl (d := .induct vd) hhooks0 trivial hStdHooks hvd
  exact ⟨hsh, hsh.toWFStd3, ⟨htr', hsh.toWFStd3⟩, hle⟩

/-- Bounded `WFStd3B (fun k => k ≤ 8)` preservation under safe Phase 1 `AddInduct`
(`0` extra hypotheses beyond `std3`!). -/
theorem addInduct_wfStd3B8 {bud : VBudget} {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env')
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hEqEnv : env' = vd.addInduct env)
    (hwfb : InductWFB (fun k => k ≤ 8) bud env vd okInd)
    (hStdHooks : RespectsStdHooks (.induct vd)) :
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
    AddDeclB (fun k => k ≤ 8) bud env (.induct vd) bud' env' ∧
    WFStd3B (fun k => k ≤ 8) bud' env' ∧
    TrEnv' lkenv' env' ∧ env.LE env' := by
  obtain ⟨htr', _, hle⟩ := trEnv'_addInduct_pres htr hadd hdom
  subst hEqEnv
  have hstep : AddDeclB (fun k => k ≤ 8) bud env (.induct vd)
      (addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd) (vd.addInduct env) :=
    .induct hwfb hStdHooks
  exact ⟨hstep, .decl hwfB hstep, htr', hle⟩

/-- Unbounded `WFStd3StdHooks` preservation under Phase 2 `NestedInductReduction`. -/
theorem nestedInductReduction_wfStd3StdHooks {env : Spec.VEnv}
    (hhooks0 : WFStd3StdHooks env) (red : NestedInductReduction env)
    (hStdHooks : RespectsStdHooks (.induct red.auxDecl)) :
    ∃ auxEnv : Spec.VEnv,
      Spec.VEnv.AddDecl env (.induct red.auxDecl) auxEnv ∧
      WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv := by
  have hAdd : Spec.VEnv.AddDecl env (.induct red.auxDecl) (red.auxDecl.addInduct env) :=
    .induct red.aux_wf
  have hsh : WFStd3StdHooks (red.auxDecl.addInduct env) :=
    .decl (d := .induct red.auxDecl) hhooks0 trivial hStdHooks hAdd
  exact ⟨red.auxDecl.addInduct env, hAdd, hsh, hsh.toWFStd3, hsh.closed, hAdd.le⟩

/-- Bounded `WFStd3B (fun k => k ≤ 8)` preservation under Phase 2 `NestedInductReduction`
(`0` extra hypotheses beyond `std3`!). -/
theorem nestedInductReduction_wfStd3B8 {bud : VBudget} {env : Spec.VEnv}
    {okInd : List Nat → Prop} (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (red : NestedInductReduction env)
    (hwfb : InductWFB (fun k => k ≤ 8) bud env red.auxDecl okInd)
    (hStdHooks : RespectsStdHooks (.induct red.auxDecl)) :
    ∃ (bud' : VBudget) (auxEnv : Spec.VEnv),
      AddDeclB (fun k => k ≤ 8) bud env (.induct red.auxDecl) bud' auxEnv ∧
      WFStd3B (fun k => k ≤ 8) bud' auxEnv ∧ auxEnv.Closed ∧ env.LE auxEnv := by
  let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud red.auxDecl okInd
  have hstep : AddDeclB (fun k => k ≤ 8) bud env (.induct red.auxDecl) bud'
      (red.auxDecl.addInduct env) := .induct hwfb hStdHooks
  have hwfB' : WFStd3B (fun k => k ≤ 8) bud' (red.auxDecl.addInduct env) := .decl hwfB hstep
  have hcl' : (red.auxDecl.addInduct env).Closed :=
    VInductDecl.closed_addInduct (wfStd3B_closed hwfB) red.aux_wf
  exact ⟨bud', red.auxDecl.addInduct env, hstep, hwfB', hcl', VInductDecl.le_addInduct red.aux_wf⟩

/-! ## 3. Compiled `Func.wpRoInd` Inductive Pipeline Refinement (`lkAddDeclIndFullMod`) -/

/-- Exact semantic outcome of a compiled `lk_env_add_inductive` call inside `lkAddDeclIndFullMod`
(unbounded `WFStd3StdHooks`):
- **Phase 1 (`nnested = 0`)**: safe non-nested mutual inductive yielding `AddInduct`, `TrEnvStd3`,
  and `WFStd3StdHooks env'`, OR
- **Phase 2 (`nnested ≠ 0`)**: nested inductive elimination yielding a `NestedInductReduction env`
  whose eliminated mutual non-nested auxiliary environment `auxEnv` satisfies `WFStd3StdHooks`
  (interpreting `I Ds ≅ _nested.I` per `Env/InductiveProofs.lean:1171-1197`). -/
@[expose] def IndAddOutcomeUnbounded (lkenv : LkEnv) (env : Spec.VEnv)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop :=
  (∃ (lkenv' : LkEnv) (env' : Spec.VEnv) (vd : VInductDecl),
    AddInduct lkenv env lps nparams types false lkenv' env' ∧
    AddInductDomainClosed lkenv lkenv' types ∧
    Spec.VEnv.AddDecl env (.induct vd) env' ∧
    WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧ env.LE env') ∨
  (∃ (red : NestedInductReduction env) (auxEnv : Spec.VEnv),
    Spec.VEnv.AddDecl env (.induct red.auxDecl) auxEnv ∧
    WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv)

/-- Bounded (`Sort 0 .. Sort 8`, `0` extra hyps beyond `std3`!) semantic outcome of compiled
`lk_env_add_inductive` inside `lkAddDeclIndFullMod`. -/
@[expose] def IndAddOutcomeBounded (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop :=
  (∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (vd : VInductDecl),
    AddInduct lkenv env lps nparams types false lkenv' env' ∧
    AddInductDomainClosed lkenv lkenv' types ∧
    AddDeclB (fun k => k ≤ 8) bud env (.induct vd) bud' env' ∧
    WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧ env.LE env') ∨
  (∃ (bud' : VBudget) (red : NestedInductReduction env) (auxEnv : Spec.VEnv),
    AddDeclB (fun k => k ≤ 8) bud env (.induct red.auxDecl) bud' auxEnv ∧
    WFStd3B (fun k => k ≤ 8) bud' auxEnv ∧ env.LE auxEnv)

/-- **Modular Staging Contract for Compiled `lk_ind_add_core` inside `lkAddDeclIndFullMod`**:
explicitly encapsulates the inductive CPS-spec → `Spec.AddInduct` refinement boundary (so future
12-pass `Inductive.lean` CPS-walking refinement plugs into `core_step` without changing any
downstream CIC proof): whenever `lkAddDeclIndFullEnv ... "lk_ind_add_core"` succeeds with
`rc = 0#32`, `core_step` supplies `AddInduct`, `AddInductDomainClosed`, `Spec.VEnv.AddDecl`, and
`RespectsStdHooks`, while `lk_ind_add_core_cic_sound_unbounded` proves `WFStd3StdHooks`,
`Spec.VEnv.WFStd3`, `TrEnvStd3`, and `env.LE env'`. -/
structure IndCoreSpecRefines (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr nnested opsPtr : BitVec 64)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop where
  core_step :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
        [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
        [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps nparams types false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' types ∧
              Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- Bounded (`Sort 0 .. Sort 8`) modular staging counterpart of `IndCoreSpecRefines`, bridging
compiled `lk_ind_add_core` inside `lkAddDeclIndFullMod` to `AddInduct` + `InductWFB (≤ 8)` so
`lk_ind_add_core_cic_sound_bounded` derives `AddDeclB` and `WFStd3B (fun k => k ≤ 8)` with `0`
extra hypotheses beyond `std3`. -/
structure IndCoreSpecRefinesB (bud : VBudget) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr nnested opsPtr : BitVec 64)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop where
  core_step_b :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
        [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
        [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps nparams types false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' types ∧
              InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- **Modular Staging Contract for Compiled `lk_env_add_inductive` inside `lkAddDeclIndFullMod`**:
bridges the compiled `InductiveNested` CPS spec (covering BOTH Phase 1 `nnested = 0` AND Phase 2
`nnested ≠ 0`) to `AddInduct` (Phase 1) or `NestedInductReduction` (Phase 2), without demanding
unsatisfiable `TrEnv'` on restored Phase 2 nested inductives. -/
structure IndNestedSpecRefines (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop where
  nested_step :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            (∃ (lkenv' : LkEnv) (vd : VInductDecl),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps nparams types false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' types ∧
              Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) ∧
              RespectsStdHooks (.induct vd)) ∨
            (∃ red : NestedInductReduction env,
              RespectsStdHooks (.induct red.auxDecl))))
        (fun _ _ _ _ => False)

/-- Bounded (`Sort 0 .. Sort 8`) modular staging counterpart of `IndNestedSpecRefines`. -/
structure IndNestedSpecRefinesB (bud : VBudget) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) : Prop where
  nested_step_b :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            (∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps nparams types false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' types ∧
              InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
              RespectsStdHooks (.induct vd)) ∨
            (∃ (red : NestedInductReduction env) (okInd : List Nat → Prop),
              InductWFB (fun k => k ≤ 8) bud env red.auxDecl okInd ∧
              RespectsStdHooks (.induct red.auxDecl))))
        (fun _ _ _ _ => False)

/-- **Compiled `lk_ind_add_core` → Declarative CIC Soundness (Unbounded `WFStd3StdHooks`)**:
executes compiled `lk_ind_add_core.body` inside the `600`-fn `lkAddDeclIndFullMod` under the
modular staging contract `IndCoreSpecRefines` and proves that whenever `rc = 0#32`, the resulting
environment preserves `WFStd3StdHooks`, `Spec.VEnv.WFStd3`, `TrEnvStd3`, and `env.LE env'`. -/
theorem lk_ind_add_core_cic_sound_unbounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr nnested opsPtr : BitVec 64}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env)
    (href : IndCoreSpecRefines Γext Ψ ro den env lkenv rt pool envPtr declPtr nnested opsPtr
      lps nparams types)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_ind_add_core.body
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv) (vd : VInductDecl),
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps nparams types false lkenv' env' ∧
            Spec.VEnv.AddDecl env (.induct vd) env' ∧
            WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧ env.LE env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_ind_add_core_full_wpRoInd Γext Ψ hΨm ro hcs (href.core_step hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨lkenv', vd, hDen', hadd, hdom, hvd, hsh⟩ := hres hrc
  obtain ⟨hsh', hwf3', htr', hle⟩ :=
    addInduct_wfStd3StdHooks htr hhooks hadd hdom hvd hsh
  exact ⟨lkenv', vd.addInduct env, vd, hDen', hadd, hvd, hsh', hwf3', htr', hle⟩

/-- **Compiled `lk_ind_add_core` → Declarative CIC Soundness (Bounded `WFStd3B (≤ 8)`, `0` extra
hyps beyond `std3`!)**, parametric in the modular staging contract `IndCoreSpecRefinesB`. -/
theorem lk_ind_add_core_cic_sound_bounded
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr nnested opsPtr : BitVec 64}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (href : IndCoreSpecRefinesB bud Γext Ψ ro den env lkenv rt pool envPtr declPtr nnested
      opsPtr lps nparams types)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_ind_add_core.body
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (vd : VInductDecl),
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps nparams types false lkenv' env' ∧
            AddDeclB (fun k => k ≤ 8) bud env (.induct vd) bud' env' ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧ env.LE env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_ind_add_core_full_wpRoInd Γext Ψ hΨm ro hcs (href.core_step_b hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨lkenv', vd, okInd, hDen', hadd, hdom, hwfb, hsh⟩ := hres hrc
  obtain ⟨hstep, hwfB', htr', hle⟩ := addInduct_wfStd3B8 htr hwfB hadd hdom rfl hwfb hsh
  exact ⟨addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd, lkenv', vd.addInduct env, vd,
    hDen', hadd, hstep, hwfB', htr', hle⟩

/-- **Compiled `lk_env_add_inductive` → Declarative CIC Soundness (Unbounded `WFStd3StdHooks`)**:
executes compiled `lk_env_add_inductive.body` inside `600`-fn `lkAddDeclIndFullMod` under the
modular staging contract `IndNestedSpecRefines` (covering BOTH Phase 1 `nnested = 0` AND Phase 2
`nnested ≠ 0`) and derives `IndAddOutcomeUnbounded` on `rc = 0#32`. -/
theorem lk_env_add_inductive_cic_sound_unbounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env)
    (href : IndNestedSpecRefines Γext Ψ ro den env lkenv rt pool envPtr declPtr opsPtr
      lps nparams types)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → IndAddOutcomeUnbounded lkenv env lps nparams types))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_inductive_full_wpRoInd Γext Ψ hΨm ro hcs (href.nested_step hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  rcases hres hrc with ⟨lkenv', vd, _, hadd, hdom, hvd, hsh⟩ | ⟨red, hsh⟩
  · left
    obtain ⟨hsh', hwf3', htr', hle⟩ :=
      addInduct_wfStd3StdHooks htr hhooks hadd hdom hvd hsh
    exact ⟨lkenv', vd.addInduct env, vd, hadd, hdom, hvd, hsh', hwf3', htr', hle⟩
  · right
    obtain ⟨auxEnv, hvd, hsh', hwf3', hcl', hle⟩ :=
      nestedInductReduction_wfStd3StdHooks hhooks red hsh
    exact ⟨red, auxEnv, hvd, hsh', hwf3', hcl', hle⟩

/-- **Compiled `lk_env_add_inductive` → Declarative CIC Soundness (Bounded `WFStd3B (≤ 8)`, `0`
extra hyps beyond `std3`!)**: executes compiled `lk_env_add_inductive.body` inside `600`-fn
`lkAddDeclIndFullMod` under the modular staging contract `IndNestedSpecRefinesB` (covering BOTH
Phase 1 AND Phase 2) and derives `IndAddOutcomeBounded` on `rc = 0#32`. -/
theorem lk_env_add_inductive_cic_sound_bounded
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (href : IndNestedSpecRefinesB bud Γext Ψ ro den env lkenv rt pool envPtr declPtr opsPtr
      lps nparams types)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → IndAddOutcomeBounded bud lkenv env lps nparams types))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_inductive_full_wpRoInd Γext Ψ hΨm ro hcs (href.nested_step_b hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  rcases hres hrc with ⟨lkenv', vd, okInd, _, hadd, hdom, hwfb, hsh⟩ | ⟨red, okInd, hwfb, hsh⟩
  · left
    obtain ⟨hstep, hwfB', htr', hle⟩ := addInduct_wfStd3B8 htr hwfB hadd hdom rfl hwfb hsh
    exact ⟨addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd, lkenv', vd.addInduct env, vd,
      hadd, hdom, hstep, hwfB', htr', hle⟩
  · right
    obtain ⟨bud', auxEnv, hstep, hwfB', _, hle⟩ :=
      nestedInductReduction_wfStd3B8 hwfB red hwfb hsh
    exact ⟨bud', red, auxEnv, hstep, hwfB', hle⟩

end

private theorem lkIndCicBridge_std3_bundle : True := by
  let _ := @TcSoundOps.toBoundedTop
  let _ := @wfStd3B_closed
  let _ := @trEnv'_addInduct_pres
  let _ := @addInduct_wfStd3StdHooks
  let _ := @addInduct_wfStd3B8
  let _ := @nestedInductReduction_wfStd3StdHooks
  let _ := @nestedInductReduction_wfStd3B8
  let _ := @lk_ind_add_core_cic_sound_unbounded
  let _ := @lk_ind_add_core_cic_sound_bounded
  let _ := @lk_env_add_inductive_cic_sound_unbounded
  let _ := @lk_env_add_inductive_cic_sound_bounded
  trivial

#assert_std3 lkIndCicBridge_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
