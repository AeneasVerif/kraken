/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB`-Guarded Wave-D WHNF Core & Pure-CIC ι-Core
(`SingleFile/UnivWaveDCtxWfWhnfBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) core definitions and
pure-CIC helpers upgrading Wave-D (`SF-D4b`) WHNF reduction rules from unguarded-`Γ`
`WhnfRecCicRulesCastB` / `BetaOneSoundCastB` to `CtxWfCastB`-guarded contracts:

1. **Runtime Local-Context → `CtxWfCastB` Bridges:**
   - `liveVLCtxChainWfCastB_to_ctxWfCastB`: every live `LiveVLCtxChainWfCastB` chain on the heap
     guarantees `CtxWfCastB InBound bud env oc lps.length v (vLCtxToVCtx es)`.
   - `sfUnifiedTcBodyAt_ctxWfCastB` & `sfAssemblyInvH_ctxWfCastB`: `SfAssemblyInvH` (the unified
     Wave-E compiled TypeChecker invariant) ALWAYS entails `CtxWfCastB ... Δ.toVCtx`.
2. **`CtxWfCastB`-Guarded WHNF Contracts:**
   - `NatOpsDefEqSoundCastBWf`, `WhnfRecCicRulesCastBWf`, `WhnfRecCicRulesCastBLinkedWf`:
     EVERY context-dependent reduction rule fires ONLY when `CtxWfCastB ... lps.length v Δ.toVCtx`
     holds!
   - `whnfRecCicRulesCastBWf_of_linkedWf`, `whnfRecCicRulesCastBWf_of_unwf`,
     `whnfRecCicRulesCastBWf_empty`.
3. **`CtxWfCastB`-Guarded Peeling, Multi-Step β, & Pure-CIC ι-Core:**
   - `isDefEqCastB_peel_foralls_of_piDomWf`, `isDefEqCastB_peel_foralls_lt_of_piDomWf`,
     `isDefEqCastB_beta_lams_of_lamInv_piDomWf`, `isDefEqCastB_beta_many_wf`,
     `isDefEqCastB_beta_many_extra_wf`, `betaSafeExpr_of_betaOneWf`,
     `betaOneSoundCastBWf_of_lamInv_piDomTransferWf`.
   - `induct_iota_core_wf`: pure-CIC ι-reduction core taking `WhnfRecSpineMetaCastBWf` +
     `CtxWfCastB ... Γ` (**ZERO** unguarded-`Γ` `PiDomTransferCastB`!).
-/

set_option autoImplicit false
set_option framecalc.check true

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (LiveVLCtxChainWfCastB SfUnifiedTcCfg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivWaveDCtxWfWhnfBase leaked arch imports: {arch.toList}"

private theorem vExpr_bvars_map_instL_w (us' : List VLevel) :
    ∀ (m off : Nat), (VExpr.bvars m off).map (·.instL us') = VExpr.bvars m off
  | 0, _ => rfl
  | m + 1, off => by simp [VExpr.bvars, VExpr.instL, vExpr_bvars_map_instL_w us' m off]

private theorem vIndexArgsWF_length_eq_w {env : Spec.VEnv} {U P F : Nat} {Γ : List VExpr} :
    ∀ {prev args Js : List VExpr}, VIndexArgsWF env U P F Γ prev args Js → args.length = Js.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hrest => congrArg Nat.succ (vIndexArgsWF_length_eq_w hrest)

public section

/-! ## 1. Runtime `LiveVLCtxChainWfCastB` → `CtxWfCastB` Context Bridges -/

/-- Every live 19-rule local-context chain `LiveVLCtxChainWfCastB` on the heap guarantees
`CtxWfCastB` on its projected de Bruijn context `vLCtxToVCtx es`! -/
theorem liveVLCtxChainWfCastB_to_ctxWfCastB {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {H : LkHeapMap} :
    ∀ {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      CtxWfCastB InBound bud env oc lps.length v (vLCtxToVCtx es)
  | _, [], _ => .nil
  | _, (_, .vlam _) :: _, ⟨_, np, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hBu, htyS, hrest⟩ =>
    .cons (liveVLCtxChainWfCastB_to_ctxWfCastB (lkenv := lkenv) (H := H) (p := np) hrest) hBu htyS
  | _, (_, .vlet _ _) :: rest, ⟨_, np, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest⟩ =>
    liveVLCtxChainWfCastB_to_ctxWfCastB (lkenv := lkenv) (H := H) (p := np) (es := rest) hrest

/-- `SfUnifiedTcBodyAt` always entails `CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx`. -/
theorem sfUnifiedTcBodyAt_ctxWfCastB {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hb : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hch, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

/-- `SfAssemblyInvH` (the unified Wave-E compiled TypeChecker invariant) ALWAYS guarantees
`CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx`! -/
theorem sfAssemblyInvH_ctxWfCastB {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hb, _, _⟩ := hm
  sfUnifiedTcBodyAt_ctxWfCastB hb

/-! ## 2. `CtxWfCastB`-Guarded Wave-D WHNF Rule Contracts -/

/-- `CtxWfCastB`-guarded `Nat.*` reduction soundness: every rule fires ONLY on well-formed
contexts `CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx`. -/
structure NatOpsDefEqSoundCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop where
  nat_succ : ∀ {lps : List LkName} {Δ : VLCtx} {n : Nat} {A : VExpr},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.const vNameNatSucc []) (trNatLit n)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.const vNameNatSucc []) (trNatLit n)) (trNatLit (n + 1)) A
  nat_binop : ∀ {lps : List LkName} {Δ : VLCtx} {op : BitVec 32} {fnm : LkName}
      {a b : Nat} {A : VExpr},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    (LkNatBinOpMatch op fnm ∨
      (op = 8#32 ∧ fnm = lkStrName2 "Nat" "pow") ∨
      (op = 14#32 ∧ fnm = lkStrName2 "Nat" "shiftLeft")) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (trNatLit (UnivTcWhnfDeepWpBase.lkNatBinOpEval op a b)) A
  nat_pred : ∀ {lps : List LkName} {Δ : VLCtx} {op : BitVec 32} {fnm : LkName}
      {a b : Nat} {A : VExpr},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    LkNatPredMatch op fnm →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b)) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (vBoolCtor (UnivTcWhnfDeepWpBase.lkNatPredEval op a b)) A

theorem natOpsDefEqSoundCastBWf_of_unwf {InBound bud env oc v}
    (h : NatOpsDefEqSoundCastB InBound bud env oc v) :
    NatOpsDefEqSoundCastBWf InBound bud env oc v where
  nat_succ := fun _ => h.nat_succ
  nat_binop := fun _ => h.nat_binop
  nat_pred := fun _ => h.nat_pred

theorem natOpsDefEqSoundCastBWf_of_envSound {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hNatOps : NatOpsEnvSoundCastB InBound bud env oc) :
    NatOpsDefEqSoundCastBWf InBound bud env oc v :=
  natOpsDefEqSoundCastBWf_of_unwf (natOpsDefEqSoundCastB_of_envSound hcl happ hConst hcur hNatOps)

/-- **`CtxWfCastB`-Guarded Wave-D 19-Rule WHNF Reduction Contract (`WhnfRecCicRulesCastBWf`):**
exact `CtxWfCastB`-guarded counterpart of `UnivTcWhnfCastBWpBase.WhnfRecCicRulesCastB` where EVERY
context-dependent rule fires ONLY when `CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx` holds
(**ZERO** unguarded-`Γ` `→ False` obstructions!). -/
structure WhnfRecCicRulesCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  natOps : NatOpsDefEqSoundCastBWf InBound bud env oc v
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_us_len_eq :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_lc :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLC rule.rhs
  rec_rule_rhs_noProj :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProj rule.rhs
  rec_major_sort_bound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj →
      TrExprS env lkenv lps Δ majE maj' →
      lkStripMData majE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  proj_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
      {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
      {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
      lkLevelsToVLevels lps mkUs = some mkUs' →
      cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs →
      lkenv.find? mkNm = some (.ctorInfo cv) →
      cv.induct = snN →
      (hidx : cv.numParams + idxN < argVs.length) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        proj' (argVs[cv.numParams + idxN]'hidx) A
  quot_lift_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β f h maj αM rM a Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A
  quot_ind_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β h maj αM rM a Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A
  rec_k_target :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rv.k = true →
      rv.numParams = iv.numParams ∧
      ∃ (decl : VInductDecl) (df : VDefEq),
        decl.numParams = iv.numParams ∧
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.kDefEq? = some df
  k_target_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {w : VLevel},
          CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
          lkLevelsToVLevels lps us = some us' →
          InBound (w.eval v) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
          ivVal.numParams ≤ argVs.length ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
          ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      ∃ (decl : VInductDecl) (df : VDefEq),
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.structEtaDefEq? = some df
  eta_struct_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.structEtaDefEq? = some df →
      ∃ (ctorNm : LkName) (cv : LkConstructorVal),
        ivVal.ctors = [ctorNm] ∧
        lkenv.find? ctorNm = some (.ctorInfo cv) ∧
        cv.induct = ivVal.toConstantVal.name ∧
        cv.numParams = ivVal.numParams ∧
        cv.numFields < 2 ^ 63 ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
          CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
          lkLevelsToVLevels lps us = some us' →
          TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
          cv.numParams ≤ argVs.length ∧
          ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
            (∀ (i : Nat) (hi : i < cv.numFields),
              TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
                (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
              ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
                TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
                TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                  ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
              (VExpr.apps (.const (lkNameToVName ctorNm) us')
                (argVs.take cv.numParams ++ fieldVs))
              (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs)
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A

/-- Linked `CtxWfCastB`-guarded variant matching `WhnfRecCicRulesCastBLinked` (links `decl` to
`ivVal.toConstantVal.name` in `k_target_rule` and `eta_struct_rule`, and carries the type sort
witness in `eta_struct_rule`). -/
structure WhnfRecCicRulesCastBLinkedWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  natOps : NatOpsDefEqSoundCastBWf InBound bud env oc v
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_us_len_eq :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_lc :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLC rule.rhs
  rec_rule_rhs_noProj :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProj rule.rhs
  rec_major_sort_bound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj →
      TrExprS env lkenv lps Δ majE maj' →
      lkStripMData majE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  proj_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
      {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
      {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
      lkLevelsToVLevels lps mkUs = some mkUs' →
      cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs →
      lkenv.find? mkNm = some (.ctorInfo cv) →
      cv.induct = snN →
      (hidx : cv.numParams + idxN < argVs.length) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        proj' (argVs[cv.numParams + idxN]'hidx) A
  quot_lift_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β f h maj αM rM a Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A
  quot_ind_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β h maj αM rM a Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A
  rec_k_target :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rv.k = true →
      rv.numParams = iv.numParams ∧
      ∃ (decl : VInductDecl) (df : VDefEq),
        decl.numParams = iv.numParams ∧
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.kDefEq? = some df
  k_target_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) →
      decl.numParams = ivVal.numParams →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {w : VLevel},
          CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
          lkLevelsToVLevels lps us = some us' →
          InBound (w.eval v) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
          ivVal.numParams ≤ argVs.length ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
          ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      ∃ (decl : VInductDecl) (df : VDefEq),
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.structEtaDefEq? = some df
  eta_struct_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.structEtaDefEq? = some df →
      ∃ (ctorNm : LkName) (cv : LkConstructorVal),
        ivVal.ctors = [ctorNm] ∧
        lkenv.find? ctorNm = some (.ctorInfo cv) ∧
        cv.induct = ivVal.toConstantVal.name ∧
        cv.numParams = ivVal.numParams ∧
        cv.numFields < 2 ^ 63 ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
          CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
          lkLevelsToVLevels lps us = some us' →
          TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
          cv.numParams ≤ argVs.length ∧
          ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
            (∀ (i : Nat) (hi : i < cv.numFields),
              TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
                (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
              ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
                TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
                TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                  ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
              (VExpr.apps (.const (lkNameToVName ctorNm) us')
                (argVs.take cv.numParams ++ fieldVs))
              (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs)
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A

theorem whnfRecCicRulesCastBWf_of_unwf {InBound bud env oc lkenv v}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v) :
    WhnfRecCicRulesCastBWf InBound bud env oc lkenv v where
  natOps := natOpsDefEqSoundCastBWf_of_unwf hr.natOps
  rec_idx_lt := hr.rec_idx_lt
  rec_lparams_len_lt := hr.rec_lparams_len_lt
  rec_us_len_eq := fun _ => hr.rec_us_len_eq
  rec_rule_rhs_reduced := hr.rec_rule_rhs_reduced
  rec_rule_rhs_lc := hr.rec_rule_rhs_lc
  rec_rule_rhs_noProj := hr.rec_rule_rhs_noProj
  rec_major_sort_bound := fun _ => hr.rec_major_sort_bound
  proj_red_sound := fun _ => hr.proj_red_sound
  quot_lift_red_sound := fun _ => hr.quot_lift_red_sound
  quot_ind_red_sound := fun _ => hr.quot_ind_red_sound
  rec_k_target := hr.rec_k_target
  k_target_rule := fun hf hnp hdefs hk =>
    let ⟨c, hct, hprop⟩ := hr.k_target_rule hf hnp hdefs hk
    ⟨c, hct, fun _ => hprop⟩
  ind_has_eta := hr.ind_has_eta
  eta_struct_rule := fun hf hdefs heta =>
    let ⟨c, cv, h1, h2, h3, h4, h5, hprop⟩ := hr.eta_struct_rule hf hdefs heta
    ⟨c, cv, h1, h2, h3, h4, h5, fun _ => hprop⟩
  induct_iota_sound := fun _ => hr.induct_iota_sound

theorem whnfRecCicRulesCastBWf_of_linkedWf {InBound bud env oc lkenv v}
    (hL : WhnfRecCicRulesCastBLinkedWf InBound bud env oc lkenv v)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEta : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False) :
    WhnfRecCicRulesCastBWf InBound bud env oc lkenv v where
  natOps := hL.natOps
  rec_idx_lt := hL.rec_idx_lt
  rec_lparams_len_lt := hL.rec_lparams_len_lt
  rec_us_len_eq := hL.rec_us_len_eq
  rec_rule_rhs_reduced := hL.rec_rule_rhs_reduced
  rec_rule_rhs_lc := hL.rec_rule_rhs_lc
  rec_rule_rhs_noProj := hL.rec_rule_rhs_noProj
  rec_major_sort_bound := hL.rec_major_sort_bound
  proj_red_sound := hL.proj_red_sound
  quot_lift_red_sound := hL.quot_lift_red_sound
  quot_ind_red_sound := hL.quot_ind_red_sound
  rec_k_target := hL.rec_k_target
  k_target_rule := fun hFind hNp hDefs hK =>
    hL.k_target_rule hFind (hKLink hFind hNp hDefs hK) hNp hDefs hK
  ind_has_eta := hL.ind_has_eta
  eta_struct_rule := fun _ hDefs hEta => False.elim (hNoEta hDefs hEta)
  induct_iota_sound := hL.induct_iota_sound

theorem whnfRecCicRulesCastBWf_empty {InBound : Nat → Prop} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud Spec.VEnv.empty oc {}) :
    WhnfRecCicRulesCastBWf InBound bud Spec.VEnv.empty oc {} v :=
  whnfRecCicRulesCastBWf_of_unwf (whnfRecCicRulesCastB_empty hmE)

/-! ## 3. `CtxWfCastB`-Guarded Peeling, Multi-Step β, & `BetaSafeExpr` -/

/-- Peel `VExpr.foralls tele ret` against `VExpr.apps f args` using ONLY `CtxWfCastB`-guarded
`PiDomTransferCastBWf` + `app_inv` (**ZERO** unguarded `PiDomTransferCastB`!). -/
theorem isDefEqCastB_peel_foralls_of_piDomWf {InBound bud env oc} {v : Nat → Nat}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v) {U : Nat} {Γ : List VExpr}
    (hWf : CtxWfCastB InBound bud env oc U v Γ) :
    ∀ {tele args : List VExpr} {f ret A : VExpr},
      args.length = tele.length →
      HasTypeCastB InBound bud env oc U v Γ f (VExpr.foralls tele ret) →
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) A →
      TeleTypedCastB InBound bud env oc U v Γ tele args ∧
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) (ret.instList args)
  | [], [], _, _, _, _, hf, _ => ⟨.nil, hf⟩
  | [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | D :: restT, a :: restA, f, ret, A, hlen, hf, happs => by
    have hlen' : restA.length = restT.length := Nat.succ.inj hlen
    obtain ⟨B, C, hfBC, haB⟩ :=
      isDefEqCastB_apps_prefix_inv hcl happ hcur (pre := []) (a := a) (rest := restA) happs
    have haD : HasTypeCastB InBound bud env oc U v Γ a D := hPiTr hWf hfBC hf haB
    have hfa : HasTypeCastB InBound bud env oc U v Γ (.app f a)
        ((VExpr.foralls restT ret).inst a 0) := .appDF hf haD
    rw [vExpr_foralls_inst a restT ret 0] at hfa
    simp only [Nat.zero_add] at hfa
    have hlenM : restA.length = (restT.mapIdx fun i d => d.inst a i).length := by simp [hlen']
    obtain ⟨hrest, hres⟩ :=
      isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur hPiTr hWf hlenM hfa happs
    exact ⟨.cons haD hrest, by simpa [VExpr.apps, VExpr.instList, hlen'] using hres⟩

/-- Prefix peeling of `VExpr.foralls tele ret` when `args.length < tele.length` under
`CtxWfCastB`-guarded `PiDomTransferCastBWf`. -/
theorem isDefEqCastB_peel_foralls_lt_of_piDomWf {InBound bud env oc} {v : Nat → Nat}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v) {U : Nat} {Γ : List VExpr}
    (hWf : CtxWfCastB InBound bud env oc U v Γ)
    {tele args : List VExpr} {f ret A : VExpr}
    (hlt : args.length < tele.length)
    (hf : HasTypeCastB InBound bud env oc U v Γ f (VExpr.foralls tele ret))
    (happs : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) A) :
    ∃ D' R', HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) (.forallE D' R') := by
  have hsp : tele = tele.take args.length ++ tele.drop args.length :=
    (List.take_append_drop _ _).symm
  rw [hsp, VExpr.foralls_append] at hf
  have hlen : args.length = (tele.take args.length).length := by simp [Nat.le_of_lt hlt]
  obtain ⟨_, hres⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur hPiTr hWf hlen hf happs
  cases hd : tele.drop args.length with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons d0 rest0 =>
    rw [hd] at hres
    obtain ⟨x', y', heq⟩ := vExpr_instList_forallE_exists args d0 (VExpr.foralls rest0 ret)
    exact ⟨x', y', heq ▸ hres⟩

/-- Multi-step β-reduction of `VExpr.apps (VExpr.lams ds body) args` using `lam_inv` +
`CtxWfCastB`-guarded `PiDomTransferCastBWf` (**ZERO** unguarded `PiDomTransferCastB`!). -/
theorem isDefEqCastB_beta_lams_of_lamInv_piDomWf {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hLamInv : ∀ {U Γ A b T},
      HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v)
    {U Γ} (hWf : CtxWfCastB InBound bud env oc U v Γ)
    {ds args : List VExpr} {body A : VExpr}
    (hlen : args.length = ds.length)
    (hT : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps (VExpr.lams ds body) args) A) :
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (VExpr.lams ds body) args) (body.instList args) A := by
  obtain ⟨Tf, hf0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  obtain ⟨hTele, B, hBody⟩ := vTelescopeCastB_of_lams_lamInv hLamInv ds hf0
  have hLamForalls := isDefEqCastB_lamDF_tele hTele hBody
  obtain ⟨hTT, _⟩ :=
    isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur hPiTr hWf hlen hLamForalls hT
  exact .defeq_cast (isDefEqCastB_beta_lams_tele hcl hcur hTele hBody hTT) hT

/-- Derive `BetaOneSoundCastBWf` from `lam_inv` + `PiDomTransferCastBWf`. -/
theorem betaOneSoundCastBWf_of_lamInv_piDomTransferWf {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hLamInv : ∀ {U Γ A b T},
      HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    (hPiTr : PiDomTransferCastBWf InBound bud env oc v) :
    BetaOneSoundCastBWf InBound bud env oc v := by
  intro lps Δ A b a T hWf hT
  have h1 := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hLamInv hPiTr hWf
    (ds := [A]) (args := [a]) (body := b) rfl hT
  simpa [VExpr.apps, VExpr.lams, VExpr.instList] using h1

private theorem vExpr_inst_lams_w (a : VExpr) :
    ∀ (ds : List VExpr) (body : VExpr) (k : Nat),
      (VExpr.lams ds body).inst a k =
      VExpr.lams (ds.mapIdx fun i di => di.inst a (k + i)) (body.inst a (k + ds.length))
  | [], body, k => by simp [VExpr.lams]
  | d :: ds, body, k => by
    have hcons : VExpr.lams (d :: ds) body = .lam d (VExpr.lams ds body) := rfl
    have hconsR : ∀ (xs : List VExpr) (x b : VExpr),
        VExpr.lams (x :: xs) b = .lam x (VExpr.lams xs b) := fun _ _ _ => rfl
    rw [hcons, VExpr.inst, vExpr_inst_lams_w a ds body (k + 1)]
    simp only [List.mapIdx_cons, Nat.add_zero, List.length_cons, hconsR]
    congr 1
    · congr 1
      · apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1]
      · rw [Nat.add_assoc, Nat.add_comm 1]

/-- Multi-step β-reduction from `CtxWfCastB`-guarded `BetaOneSoundCastBWf` at fixed well-formed
`Δ` (`CtxWfCastB ... Δ.toVCtx`). -/
theorem isDefEqCastB_beta_many_wf {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastBWf InBound bud env oc v) {lps : List LkName} {Δ : VLCtx}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx) :
    ∀ {doms : List VExpr} {body : VExpr} {args : List VExpr} {A : VExpr},
      doms.length = args.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) (body.instList args) A
  | [], _, [], _, _, hT => hT
  | [], _, _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, _, [], _, hlen, _ => by cases hlen
  | d :: ds, body, a :: rest, A, hlen, hT => by
    have hlen' : ds.length = rest.length := Nat.succ.inj hlen
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE
      (f := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT
    have hstep1 := hbeta hWf hT1
    have hhead := isDefEqCastB_apps_head hmE
      (f1 := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT hstep1
    rw [vExpr_inst_lams_w a ds body 0, Nat.zero_add, hlen'] at hhead
    have hlenMap : (ds.mapIdx fun i di => di.inst a (0 + i)).length = rest.length := by
      simp [hlen']
    have hrec := isDefEqCastB_beta_many_wf hmE hbeta hWf hlenMap (IsDefEqCastB.refl_r hhead)
    exact .trans hhead hrec

/-- Multi-step β-reduction with trailing arguments from `BetaOneSoundCastBWf` + `CtxWfCastB`. -/
theorem isDefEqCastB_beta_many_extra_wf {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastBWf InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    {doms : List VExpr} {body : VExpr} {args1 args2 : List VExpr} {A : VExpr}
    (hlen : doms.length = args1.length)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.lams doms body) (args1 ++ args2)) A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.lams doms body) (args1 ++ args2))
      (VExpr.apps (body.instList args1) args2) A := by
  rw [VExpr.apps_append] at hT ⊢
  obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE hT
  exact isDefEqCastB_apps_head hmE hT (isDefEqCastB_beta_many_wf hmE hbeta hWf hlen hT1)

/-- `BetaSafeExpr` at any well-formed context `Δ` directly from `BetaOneSoundCastBWf`! -/
theorem betaSafeExpr_of_betaOneWf {InBound bud env oc lkenv v}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastBWf InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {r' : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx) :
    BetaSafeExpr InBound bud env oc lps v Δ r' := by
  intro doms body argVs B hEq hle hTA
  have hsp := (List.take_append_drop doms.length argVs).symm
  have hlenT : doms.length = (argVs.take doms.length).length := by
    simp [List.length_take, hle]
  have hres := isDefEqCastB_beta_many_extra_wf hmE hbeta hWf hlenT (by rwa [← hEq, ← hsp])
  rwa [← hEq, ← hsp] at hres

/-! ## 4. `CtxWfCastB`-Guarded Pure-CIC ι-Reduction Core (`induct_iota_core_wf`) -/

private theorem induct_iota_peel_rec_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} (hWf : CtxWfCastB InBound bud env oc U v Γ)
    {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {recUs' : List VLevel} {ps ms mns idxs : List VExpr} {maj A : VExpr}
    (hRecConst : env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hRecT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      A) :
    let it := decl.types[d]'hd
    let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
    let recTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
      [VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (it.indices.length + decl.types.length + decl.allCtors.length) ++
         VExpr.bvars it.indices.length 0)]).map (·.instL recUs')
    recUs'.length = decl.recUvars ∧ (∀ l ∈ recUs', l.WF U) ∧
    bud.okConst it.name.mkRec (recUs'.map (VLevel.eval v)) ∧
    TeleTypedCastB InBound bud env oc U v Γ recTele (ps ++ ms ++ mns ++ idxs ++ [maj]) ∧
    HasTypeCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
  intro it indUs recTele
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  obtain ⟨_, hRecHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecT
  have hRecUsWf : ∀ l ∈ recUs', l.WF U := (isDefEqCastB_levelWF hRecHdT).1
  obtain ⟨rci, hrci, hRecUsLen, hOkRec⟩ := isDefEqCastB_const_inv hConst hRecHdT
  rw [hRecConst] at hrci; injection hrci with hrciEq; subst hrciEq
  have hRecConstT : HasTypeCastB InBound bud env oc U v Γ
      (.const it.name.mkRec recUs') ((decl.recTypeExpr d it).instL recUs') :=
    .constDF hRecConst hRecUsLen hRecUsLen hRecUsWf hRecUsWf (VLevel.listEquiv_refl _) hOkRec
  unfold VInductDecl.recTypeExpr at hRecConstT; rw [vExpr_foralls_instL] at hRecConstT
  let recCore := ps ++ ms ++ mns ++ idxs ++ [maj]
  have hLenRec : recCore.length = recTele.length := by
    simp only [recCore, recTele, List.length_append, List.length_map, List.length_mapIdx,
      List.length_cons, List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]
    omega
  obtain ⟨hTTRec, _⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur hSpine.pi_dom_transfer
    hWf hLenRec hRecConstT hRecT
  obtain ⟨_, hGetRec⟩ := teleTyped_iff_getElem.mp hTTRec
  let majPos := decl.numParams + decl.types.length + decl.allCtors.length + it.indices.length
  have hMajPosDef : majPos =
      decl.params.length + decl.types.length + decl.allCtors.length + it.indices.length := rfl
  have hMajPosLt : majPos < recTele.length := by
    simp only [recTele, List.length_map, List.length_append, List.length_mapIdx, List.length_cons,
      List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]; omega
  have hMajTy : HasTypeCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
    have h0 := hGetRec majPos hMajPosLt
    have hArg : recCore[majPos]'(by rw [hLenRec]; exact hMajPosLt) = maj := by
      simp only [recCore, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show majPos - ps.length - ms.length - mns.length - idxs.length = 0 by omega]
    have hTk : recCore.take majPos = ps ++ ms ++ mns ++ idxs := by
      simp only [recCore]
      rw [List.take_append_of_le_length (by simp only [List.length_append]; omega),
        List.take_of_length_le (by simp only [List.length_append]; omega)]
    have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
        majPos := by
      simp only [List.length_append, List.length_map, List.length_mapIdx, VInductDecl.motiveTele,
        VInductDecl.minorTele, hMajPosDef]
    have hEl : recTele[majPos]'hMajPosLt =
        (VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)).instL recUs' := by
      simp only [recTele, List.getElem_map]
      rw [List.getElem_append_right (by omega)]
      simp only [hPreLen, Nat.sub_self, List.getElem_cons_zero]
    rw [hArg, hTk, hEl, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at h0
    have hbP : ((VExpr.bvars decl.numParams
        (it.indices.length + decl.types.length + decl.allCtors.length)).map
        (·.instL recUs')).map (·.instList (ps ++ ms ++ mns ++ idxs)) = ps := by
      rw [vExpr_bvars_map_instL_w,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ ms ++ mns ++ idxs).length -
          (it.indices.length + decl.types.length + decl.allCtors.length) - decl.numParams = 0 by
        simp only [List.length_append]; omega, List.drop_zero, List.append_assoc,
        List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbI : ((VExpr.bvars it.indices.length 0).map (·.instL recUs')).map
        (·.instList (ps ++ ms ++ mns ++ idxs)) = idxs := by
      rw [vExpr_bvars_map_instL_w,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ ms ++ mns ++ idxs).length - 0 - it.indices.length =
          (ps ++ ms ++ mns).length by simp only [List.length_append]; omega,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_of_length_le (by omega)]
    rw [hbP, hbI] at h0; exact h0
  exact ⟨hRecUsLen, hRecUsWf, hOkRec, hTTRec, hMajTy⟩

private theorem induct_iota_build_tele_wf {InBound bud env oc U v Γ}
    {decl : VInductDecl} {d ci : Nat} {hd : d < decl.types.length}
    {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' : List VLevel} {ps ms mns idxs fsM : List VExpr} {maj : VExpr}
    (hRecUsLen : recUs'.length = decl.recUvars)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hFsM : fsM.length = ((decl.types[d]'hd).ctors[ci]'hci).fields.length)
    (hTTRec : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        (decl.types[d]'hd).indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const (decl.types[d]'hd).name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            ((decl.types[d]'hd).indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars (decl.types[d]'hd).indices.length 0)]).map (·.instL recUs'))
      (ps ++ ms ++ mns ++ idxs ++ [maj]))
    (hTTCtorInd : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params ++ ((decl.types[d]'hd).ctors[ci]'hci).fields).map
        (·.instL (decl.indLvlsInRec.map (VLevel.inst recUs'))))
      (ps ++ fsM)) :
    let vC := (decl.types[d]'hd).ctors[ci]'hci
    let iotaTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      vC.fields.mapIdx fun i fi =>
        (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map (·.instL recUs')
    TeleTypedCastB InBound bud env oc U v Γ iotaTele (ps ++ ms ++ mns ++ fsM) := by
  intro vC iotaTele
  let it := decl.types[d]'hd
  let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
  have hShiftRec := (indLvlsInRec_map_inst decl hRecUsLen).2.1
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  have hFs' : fsM.length = vC.fields.length := hFsM
  obtain ⟨hLenRec, hGetRec⟩ := teleTyped_iff_getElem.mp hTTRec
  obtain ⟨_, hGetCtor⟩ := teleTyped_iff_getElem.mp hTTCtorInd
  have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
      decl.numParams + decl.types.length + decl.allCtors.length := by
    simp only [List.length_append, List.length_map, VInductDecl.motiveTele, VInductDecl.minorTele,
      List.length_mapIdx, VInductDecl.numParams]
  have hMidLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
      decl.numParams + decl.types.length + decl.allCtors.length + it.indices.length := by
    simp only [List.length_append, List.length_mapIdx, hPreLen]
  refine teleTyped_iff_getElem.mpr ⟨by
    simp only [iotaTele, List.length_append, List.length_map, List.length_mapIdx, hPreLen]
    omega, fun i hi => ?_⟩
  by_cases hlt : i < decl.numParams + decl.types.length + decl.allCtors.length
  · have hiR : i < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, hMidLen]
      omega
    have h0 := hGetRec i hiR
    have hlt3 : i < (ps ++ ms ++ mns).length := by simp only [List.length_append]; omega
    have hlt4 : i < (ps ++ ms ++ mns ++ idxs).length := by simp only [List.length_append]; omega
    have hArgEq : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
        (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenRec]; exact hiR) := by
      have hL : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
          (ps ++ ms ++ mns)[i]'hlt3 := List.getElem_append_left hlt3
      have hR1 : (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenRec]; exact hiR) =
          (ps ++ ms ++ mns ++ idxs)[i]'hlt4 := List.getElem_append_left hlt4
      have hR2 : (ps ++ ms ++ mns ++ idxs)[i]'hlt4 =
          (ps ++ ms ++ mns)[i]'hlt3 := List.getElem_append_left hlt3
      exact hL.trans (hR2.symm.trans hR1.symm)
    have hTkEq : (ps ++ ms ++ mns ++ fsM).take i = (ps ++ ms ++ mns ++ idxs ++ [maj]).take i := by
      have hL := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns) (l₂ := fsM)
        (Nat.le_of_lt hlt3)
      have hR1 := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns ++ idxs) (l₂ := [maj])
        (Nat.le_of_lt hlt4)
      have hR2 := List.take_append_of_le_length (l₁ := ps ++ ms ++ mns) (l₂ := idxs)
        (Nat.le_of_lt hlt3)
      exact hL.trans (hR2.symm.trans hR1.symm)
    have hElEq : iotaTele[i]'hi =
        ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
          [VExpr.apps (.const it.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams
              (it.indices.length + decl.types.length + decl.allCtors.length) ++
             VExpr.bvars it.indices.length 0)]).map (·.instL recUs'))[i]'hiR := by
      simp only [iotaTele, List.getElem_map]
      have hltP : i < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length :=
        by omega
      have hltM : i < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length :=
        by omega
      have hL : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          vC.fields.mapIdx (fun i fi =>
            (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i))[i]'(by
            simp only [iotaTele, List.length_map] at hi; exact hi) =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)[i]'hltP :=
        List.getElem_append_left hltP
      have hR1 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
          [VExpr.apps (.const it.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams
              (it.indices.length + decl.types.length + decl.allCtors.length) ++
             VExpr.bvars it.indices.length 0)])[i]'(by
            simp only [List.length_map] at hiR; exact hiR) =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j))[i]'hltM :=
        List.getElem_append_left hltM
      have hR2 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          it.indices.mapIdx (fun j idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j))[i]'hltM =
          (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)[i]'hltP :=
        List.getElem_append_left hltP
      exact congrArg (VExpr.instL recUs') (hL.trans (hR2.symm.trans hR1.symm))
    rw [hArgEq, hTkEq, hElEq]; exact h0
  · let k := i - (decl.numParams + decl.types.length + decl.allCtors.length)
    have hk : k < vC.fields.length := by
      simp only [iotaTele, List.length_map, List.length_append, List.length_mapIdx, hPreLen] at hi
      omega
    have h0 := hGetCtor (decl.numParams + k) (by simp [VInductDecl.numParams]; omega)
    have hArgEq : (ps ++ ms ++ mns ++ fsM)[i]'(by simp only [List.length_append]; omega) =
        (ps ++ fsM)[decl.numParams + k]'(by simp only [List.length_append]; omega) := by
      rw [List.getElem_append_right (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1; simp only [List.length_append, k]; omega
    have hTkIota : (ps ++ ms ++ mns ++ fsM).take i = ps ++ (ms ++ mns) ++ fsM.take k := by
      rw [List.take_append, List.take_of_length_le (by simp only [List.length_append]; omega)]
      have hsub : i - (ps ++ ms ++ mns).length = k := by simp only [List.length_append, k]; omega
      rw [hsub]; simp only [List.append_assoc]
    have hTkCtor : (ps ++ fsM).take (decl.numParams + k) = ps ++ fsM.take k := by
      rw [List.take_append, List.take_of_length_le (by omega), hP, Nat.add_sub_cancel_left]
    have hElIota : iotaTele[i]'hi =
        (((vC.fields[k]'hk).instL indUs).liftN (ms ++ mns).length (fsM.take k).length) := by
      simp only [iotaTele, List.getElem_map]
      rw [List.getElem_append_right (by omega)]
      have hsub : i - (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
          k := by omega
      simp only [hsub, List.getElem_mapIdx]
      rw [VExpr.instL_liftN, hShiftRec]
      have h1 : decl.types.length + decl.allCtors.length = (ms ++ mns).length := by simp [hM, hN]
      have h2 : k = (fsM.take k).length := by simp [Nat.le_of_lt (by omega : k < fsM.length)]
      have hliftEq : ∀ a1 a2 e b1 b2, a1 = a2 → b1 = b2 →
          VExpr.liftN a1 e b1 = VExpr.liftN a2 e b2 := by
        intro a1 a2 e b1 b2 ha hb; subst ha; subst hb; rfl
      exact hliftEq _ _ _ _ _ h1 h2
    have hElCtor : ((decl.params ++ vC.fields).map (·.instL indUs))[decl.numParams + k]'(by
        simp [VInductDecl.numParams]; omega) = (vC.fields[k]'hk).instL indUs := by
      simp only [List.getElem_map]
      rw [List.getElem_append_right (by unfold VInductDecl.numParams; omega)]
      simp [VInductDecl.numParams]
    rw [hElCtor, hTkCtor] at h0
    rw [hArgEq, hElIota, hTkIota, vExpr_instList_liftN_skip]
    exact h0

private theorem induct_iota_beta_lhs_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} (hWf : CtxWfCastB InBound bud env oc U v Γ)
    {decl : VInductDecl} {d ci : Nat}
    {hd : d < decl.types.length} {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' : List VLevel} {ps ms mns fsM : List VExpr}
    (hAllDF : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hIndBud : IndBudSyncedFor InBound bud env decl)
    (hRecUsLen : recUs'.length = decl.recUvars)
    (hRecUsWf : ∀ l ∈ recUs', l.WF U)
    (hOkRec : bud.okConst (decl.types[d]'hd).name.mkRec (recUs'.map (VLevel.eval v)))
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length)
    (hFsM : fsM.length = ((decl.types[d]'hd).ctors[ci]'hci).fields.length)
    (hTTIota : TeleTypedCastB InBound bud env oc U v Γ
      ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        ((decl.types[d]'hd).ctors[ci]'hci).fields.mapIdx fun i fi =>
          (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
        (·.instL recUs'))
      (ps ++ ms ++ mns ++ fsM)) :
    let it := decl.types[d]'hd
    let vC := it.ctors[ci]'hci
    let mi := decl.minorIdxOf d ci
    let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
    let ctorIdxsV := (vC.indices.map (·.instL indUs)).map (·.instList (ps ++ fsM))
    ∃ T0, IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)]))
      (VExpr.apps ((decl.mkRecRule mi vC).rhs.instL recUs') (ps ++ ms ++ mns ++ fsM)) T0 := by
  intro it vC mi indUs ctorIdxsV
  have hShiftRec := (indLvlsInRec_map_inst decl hRecUsLen).2.1
  have hFs' : fsM.length = vC.fields.length := hFsM
  let iotaDf := decl.mkIotaDefEq d mi it vC
  have hIotaMem : iotaDf ∈ decl.iotaDefEqs := mkIotaDefEq_mem_iotaDefEqs decl hd hci
  have hIotaDF : env.defeqs iotaDf := hAllDF iotaDf (by simp [VInductDecl.allDefEqs, hIotaMem])
  have hOkIota : bud.okDefEq iotaDf (recUs'.map (VLevel.eval v)) :=
    hIndBud.2.2.1 it (List.getElem_mem hd) iotaDf (by simp [hIotaMem]) _ hOkRec
  have hExtra : IsDefEqCastB InBound bud env oc U v Γ
      (iotaDf.lhs.instL recUs') (iotaDf.rhs.instL recUs') (iotaDf.type.instL recUs') :=
    .extra hIotaDF hRecUsLen hRecUsWf hOkIota
  let iotaTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
    vC.fields.mapIdx fun i fi =>
      (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map (·.instL recUs')
  have hTTIota' : TeleTypedCastB InBound bud env oc U v Γ iotaTele (ps ++ ms ++ mns ++ fsM) :=
    hTTIota
  have hExtraF : IsDefEqCastB InBound bud env oc U v Γ
      (iotaDf.lhs.instL recUs') (iotaDf.rhs.instL recUs')
      (VExpr.foralls iotaTele
        ((VExpr.apps
          (.bvar (vC.fields.length + decl.allCtors.length + (decl.types.length - 1 - d)))
          ((vC.indices.map fun idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
              vC.fields.length) ++
           [VExpr.apps (.const vC.name decl.indLvlsInRec)
             (VExpr.bvars decl.numParams
               (vC.fields.length + decl.allCtors.length + decl.types.length) ++
              VExpr.bvars vC.fields.length 0)])).instL recUs')) := by
    have h1 := hExtra
    unfold iotaDf VInductDecl.mkIotaDefEq at h1; dsimp only at h1
    rw [vExpr_foralls_instL] at h1; exact h1
  have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTIota' hExtraF
  have hLhsT := IsDefEqCastB.trans hExtraApp (.symm hExtraApp)
  have hEqL : iotaDf.lhs.instL recUs' = VExpr.lams iotaTele
      ((VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
        (VExpr.bvars decl.numParams
          (vC.fields.length + decl.allCtors.length + decl.types.length) ++
         VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length) ++
         VExpr.bvars decl.allCtors.length vC.fields.length ++
         (vC.indices.map fun idx =>
           (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
             vC.fields.length) ++
         [VExpr.apps (.const vC.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams
             (vC.fields.length + decl.allCtors.length + decl.types.length) ++
            VExpr.bvars vC.fields.length 0)])).instL recUs') := by
    unfold iotaDf VInductDecl.mkIotaDefEq; exact vExpr_lams_instL recUs' _ _
  have hLenIota : (ps ++ ms ++ mns ++ fsM).length = iotaTele.length := by
    have hP' : ps.length = decl.params.length := hP
    simp only [iotaTele, List.length_map, List.length_append, List.length_mapIdx,
      VInductDecl.motiveTele, VInductDecl.minorTele]; omega
  have hBeta := isDefEqCastB_beta_lams_of_lamInv_piDomWf hcl happ hcur hSpine.lam_inv
    hSpine.pi_dom_transfer hWf hLenIota (hEqL ▸ hLhsT)
  have hSimpBody : ((VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
      (VExpr.bvars decl.numParams
        (vC.fields.length + decl.allCtors.length + decl.types.length) ++
       VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length) ++
       VExpr.bvars decl.allCtors.length vC.fields.length ++
       (vC.indices.map fun idx =>
         (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
           vC.fields.length) ++
       [VExpr.apps (.const vC.name decl.indLvlsInRec)
         (VExpr.bvars decl.numParams
           (vC.fields.length + decl.allCtors.length + decl.types.length) ++
          VExpr.bvars vC.fields.length 0)])).instL recUs').instList (ps ++ ms ++ mns ++ fsM) =
      VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)]) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const]
    have hLvR : (VLevel.params decl.recUvars).map (VLevel.inst recUs') = recUs' := by
      rw [← hRecUsLen]; exact params_map_inst_eq_self
    rw [hLvR]; congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, vExpr_bvars_map_instL_w]
    have hbP : (VExpr.bvars decl.numParams
        (vC.fields.length + decl.allCtors.length + decl.types.length)).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = ps := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length -
          (vC.fields.length + decl.allCtors.length + decl.types.length) - decl.numParams = 0 by
        simp [hP, hM, hN, hFs']; omega, List.drop_zero, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hbM : (VExpr.bvars decl.types.length (vC.fields.length + decl.allCtors.length)).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = ms := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length -
          (vC.fields.length + decl.allCtors.length) - decl.types.length = ps.length by
        simp [hP, hM, hN, hFs']; omega, List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbN : (VExpr.bvars decl.allCtors.length vC.fields.length).map
        (·.instList (ps ++ ms ++ mns ++ fsM)) = mns := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length - vC.fields.length - decl.allCtors.length =
          (ps ++ ms).length by simp [hP, hM, hN, hFs']; omega, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hbF : (VExpr.bvars vC.fields.length 0).map (·.instList (ps ++ ms ++ mns ++ fsM)) =
        fsM := by
      rw [vExpr_bvars_map_instList _ _ _ (by simp [hP, hM, hN, hFs']; omega)]
      rw [show (ps ++ ms ++ mns ++ fsM).length - 0 - vC.fields.length =
          (ps ++ ms ++ mns).length by simp [hP, hM, hN, hFs']; omega,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
        List.nil_append, List.take_of_length_le (by omega)]
    have hIdxsSimp : ((vC.indices.map fun idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
          vC.fields.length).map (·.instL recUs')).map (·.instList (ps ++ ms ++ mns ++ fsM)) =
        ctorIdxsV := by
      simp only [ctorIdxsV, List.map_map]
      apply List.map_congr_left; intro idx _
      dsimp only [Function.comp_apply]
      rw [VExpr.instL_liftN, hShiftRec,
        show decl.types.length + decl.allCtors.length = (ms ++ mns).length by simp [hM, hN],
        show vC.fields.length = fsM.length by omega,
        show ps ++ ms ++ mns ++ fsM = ps ++ (ms ++ mns) ++ fsM by simp [List.append_assoc],
        vExpr_instList_liftN_skip]
    have hCtorSimp : ((VExpr.apps (.const vC.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (vC.fields.length + decl.allCtors.length + decl.types.length) ++
         VExpr.bvars vC.fields.length 0)).instL recUs').instList (ps ++ ms ++ mns ++ fsM) =
        VExpr.apps (.const vC.name indUs) (ps ++ fsM) := by
      rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
        List.map_append, List.map_append, vExpr_bvars_map_instL_w, vExpr_bvars_map_instL_w,
        hbP, hbF]
    rw [hbP, hbM, hbN, hIdxsSimp, hCtorSimp]
  rw [hSimpBody, ← hEqL] at hBeta
  exact ⟨_, .trans (.symm hBeta) hExtraApp⟩

/-- **`CtxWfCastB`-Guarded Pure-CIC ι-Reduction Core (`induct_iota_core_wf`)**:
exact `CtxWfCastB`-guarded counterpart of `induct_iota_core`, consuming `WhnfRecSpineMetaCastBWf`
+ `CtxWfCastB ... Γ` (**ZERO** unguarded `PiDomTransferCastB` / `WhnfRecSpineMetaCastB`!). -/
theorem induct_iota_core_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v)
    {U : Nat} {Γ : List VExpr} (hWf : CtxWfCastB InBound bud env oc U v Γ)
    {decl : VInductDecl} {d ci : Nat}
    {hd : d < decl.types.length} {hci : ci < (decl.types[d]'hd).ctors.length}
    {recUs' majUs' : List VLevel} {ps ms mns idxs majArgVs : List VExpr} {maj Tmaj A : VExpr}
    (hDeclWf : ∃ env0, env0.LE env ∧ decl.WF env0)
    (hAllDF : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hIndConst : env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hRecConst : env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩)
    (hCtorConst : env.constants ((decl.types[d]'hd).ctors[ci]'hci).name =
      some ⟨decl.uvars, decl.ctorTypeExpr (decl.types[d]'hd) ((decl.types[d]'hd).ctors[ci]'hci)⟩)
    (hIndBud : IndBudSyncedFor InBound bud env decl)
    (hP : ps.length = decl.numParams) (hM : ms.length = decl.types.length)
    (hN : mns.length = decl.allCtors.length) (hI : idxs.length = (decl.types[d]'hd).indices.length)
    (hRecT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      A)
    (hMajEq : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const ((decl.types[d]'hd).ctors[ci]'hci).name majUs') majArgVs) Tmaj) :
    let it := decl.types[d]'hd
    let vC := it.ctors[ci]'hci
    let mi := decl.minorIdxOf d ci
    majArgVs.length = decl.numParams + vC.fields.length ∧
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps ((decl.mkRecRule mi vC).rhs.instL recUs')
        (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A := by
  intro it vC mi
  have hP' : ps.length = decl.params.length := hP
  have hI' : idxs.length = it.indices.length := hI
  obtain ⟨_, _, hdwf⟩ := hDeclWf
  have hCIdxLen : vC.indices.length = it.indices.length :=
    vIndexArgsWF_length_eq_w (hdwf.ctors_wf it (List.getElem_mem hd) vC (List.getElem_mem hci)).2.2
  obtain ⟨hRecUsLen, hRecUsWf, hOkRec, hTTRec, hMajTy⟩ :=
    induct_iota_peel_rec_wf hcl happ hConst hcur hSpine hWf hRecConst hP hM hN hI hRecT
  let indUs := decl.indLvlsInRec.map (VLevel.inst recUs')
  obtain ⟨hIndUsLen, _, hIndUsEval⟩ := indLvlsInRec_map_inst decl hRecUsLen
  have hIndUsWf : ∀ l ∈ indUs, l.WF U := fun l hl => by
    obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf l0 hRecUsWf
  have hOkInd : bud.okConst it.name (indUs.map (VLevel.eval v)) := by
    rw [hIndUsEval]; exact (hIndBud.2.2.2.1 it (List.getElem_mem hd) _ hOkRec).2
  have hOkCtorInd : bud.okConst vC.name (indUs.map (VLevel.eval v)) :=
    hIndBud.1 it (List.getElem_mem hd) vC (List.getElem_mem hci) _ hOkInd
  have hMajEqI : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .defeq_cast hMajEq hMajTy
  have hCtorT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .trans (.symm hMajEqI) hMajEqI
  obtain ⟨_, hCtorHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCtorT
  have hMajUsWf : ∀ l ∈ majUs', l.WF U := (isDefEqCastB_levelWF hCtorHdT).1
  obtain ⟨cci, hcci, hMajUsLen0, hOkCtorMaj⟩ := isDefEqCastB_const_inv hConst hCtorHdT
  rw [hCtorConst] at hcci; injection hcci with hcciEq; subst hcciEq
  have hMajUsLen : majUs'.length = decl.uvars := hMajUsLen0
  have hCtorConstMaj : HasTypeCastB InBound bud env oc U v Γ
      (.const vC.name majUs') ((decl.ctorTypeExpr it vC).instL majUs') :=
    .constDF hCtorConst hMajUsLen hMajUsLen hMajUsWf hMajUsWf (VLevel.listEquiv_refl _) hOkCtorMaj
  unfold VInductDecl.ctorTypeExpr at hCtorConstMaj; rw [vExpr_foralls_instL] at hCtorConstMaj
  have hMajLenEq : majArgVs.length = decl.numParams + vC.fields.length := by
    by_cases heq : majArgVs.length = decl.numParams + vC.fields.length
    · exact heq
    · exfalso
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hlt' :
            majArgVs.length < ((decl.params ++ vC.fields).map (·.instL majUs')).length := by
          simp only [List.length_map, List.length_append]
          unfold VInductDecl.numParams at hlt; omega
        obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDomWf hcl happ hcur
          hSpine.pi_dom_transfer hWf hlt' hCtorConstMaj hCtorT
        exact hSpine.pi_ind_disj hWf ⟨decl, d, hd, rfl, hIndConst⟩ hPiT hCtorT
      · have hspM : majArgVs = majArgVs.take (decl.numParams + vC.fields.length) ++
            majArgVs.drop (decl.numParams + vC.fields.length) := (List.take_append_drop _ _).symm
        cases hdrop : majArgVs.drop (decl.numParams + vC.fields.length) with
        | nil => have := congrArg List.length hdrop; simp at this; omega
        | cons a0 rest0 =>
          rw [hspM, hdrop, VExpr.apps_append] at hCtorT
          obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
            (f := .app (VExpr.apps (.const vC.name majUs')
              (majArgVs.take (decl.numParams + vC.fields.length))) a0) (args := rest0) hCtorT
          obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
          have hlenTake : (majArgVs.take (decl.numParams + vC.fields.length)).length =
              ((decl.params ++ vC.fields).map (·.instL majUs')).length := by
            simp only [List.length_take, List.length_map, List.length_append]
            unfold VInductDecl.numParams at hgt ⊢; omega
          obtain ⟨_, hIndRet⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
            hSpine.pi_dom_transfer hWf hlenTake hCtorConstMaj hPiT
          rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const] at hIndRet
          exact hSpine.pi_ind_disj hWf ⟨decl, d, hd, rfl, hIndConst⟩ hPiT hIndRet
  obtain ⟨_, hCtorRetMaj⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
    hSpine.pi_dom_transfer hWf (by simp [VInductDecl.numParams, hMajLenEq]) hCtorConstMaj hCtorT
  let psM := majArgVs.take decl.numParams
  let fsM := majArgVs.drop decl.numParams
  have hPsM : psM.length = decl.numParams := by simp [psM]; omega
  have hFsM : fsM.length = vC.fields.length := by simp [fsM]; omega
  have hMajSplit : majArgVs = psM ++ fsM := (List.take_append_drop _ _).symm
  have hCtorRetClean : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const it.name majUs')
        (psM ++ (vC.indices.map (·.instL majUs')).map (·.instList majArgVs))) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at hCtorRetMaj
    have hLv : decl.indLvls.map (VLevel.inst majUs') = majUs' := by
      unfold VInductDecl.indLvls; rw [← hMajUsLen]; exact params_map_inst_eq_self
    have hbP : ((VExpr.bvars decl.numParams vC.fields.length).map (·.instL majUs')).map
        (·.instList majArgVs) = psM := by
      rw [vExpr_bvars_map_instL_w, vExpr_bvars_map_instList _ _ _ (by omega)]
      simp [psM, show majArgVs.length - vC.fields.length - decl.numParams = 0 by omega]
    simpa [hLv, hbP] using hCtorRetMaj
  have hPsTyped : ∀ (i : Nat) (hi : i < ps.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (ps[i]'hi) T := by
    obtain ⟨hLenR, hGetR⟩ := teleTyped_iff_getElem.mp hTTRec
    intro i hi
    have hiR : i < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      rw [← hLenR]; simp only [List.length_append]; omega
    have h0 := hGetR i hiR
    have hEqA : (ps ++ ms ++ mns ++ idxs ++ [maj])[i]'(by rw [hLenR]; exact hiR) = ps[i]'hi := by
      simp only [List.append_assoc]; exact List.getElem_append_left hi
    exact ⟨_, hEqA ▸ h0⟩
  have hIdxsTyped : ∀ (j : Nat) (hj : j < idxs.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (idxs[j]'hj) T := by
    obtain ⟨hLenR, hGetR⟩ := teleTyped_iff_getElem.mp hTTRec
    intro j hj
    let off := ps.length + ms.length + mns.length
    have hiR : off + j < ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        it.indices.mapIdx (fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0)]).map (·.instL recUs')).length := by
      rw [← hLenR]; simp only [List.length_append, off]; omega
    have h0 := hGetR (off + j) hiR
    have hEqA : (ps ++ ms ++ mns ++ idxs ++ [maj])[off + j]'(by rw [hLenR]; exact hiR) =
        idxs[j]'hj := by
      have h1 : (ps ++ ms ++ mns ++ idxs ++ [maj])[off + j]'(by rw [hLenR]; exact hiR) =
          (ps ++ ms ++ mns ++ idxs)[off + j]'(by simp only [List.length_append, off]; omega) :=
        List.getElem_append_left (by simp only [List.length_append, off]; omega)
      rw [h1, List.getElem_append_right (by simp only [List.length_append, off]; omega)]
      congr 1; simp only [List.length_append, off]; omega
    exact ⟨_, hEqA ▸ h0⟩
  obtain ⟨hUsEq, hPsEq, _⟩ := hSpine.ind_inj hWf hAllDF hIndConst hP hI hPsM
    (by simp [hCIdxLen]; rfl) hPsTyped hIdxsTyped hCtorT hCtorRetClean
  have hCtorConstEq : IsDefEqCastB InBound bud env oc U v Γ
      (.const vC.name majUs') (.const vC.name indUs) ((decl.ctorTypeExpr it vC).instL majUs') :=
    .constDF hCtorConst hMajUsLen hIndUsLen hMajUsWf hIndUsWf
      (VLevel.listEquiv_symm hUsEq) hOkCtorMaj
  have hCtor1 : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name majUs') majArgVs)
      (VExpr.apps (.const vC.name indUs) majArgVs)
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    isDefEqCastB_apps_congr_fn hcl happ hcur hCtorConstEq hCtorT
  have hCtor1R : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (psM ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := by
    rw [← hMajSplit]; exact .trans (.symm hCtor1) hCtor1
  have hCtor2 : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (psM ++ fsM))
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    isDefEqCastB_apps_congr_args hcl happ hcur (by omega)
      (fun i hi => let ⟨Ta, h⟩ := hPsEq i (by omega); ⟨Ta, .symm h⟩) hCtor1R
  have hMajToCtor : IsDefEqCastB InBound bud env oc U v Γ maj
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) :=
    .trans hMajEqI (.trans hCtor1 (by simpa [hMajSplit] using hCtor2))
  have hCtorIndT : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ idxs)) := .trans (.symm hMajToCtor) hMajToCtor
  have hCtorConstInd : HasTypeCastB InBound bud env oc U v Γ
      (.const vC.name indUs) ((decl.ctorTypeExpr it vC).instL indUs) :=
    .constDF hCtorConst hIndUsLen hIndUsLen hIndUsWf hIndUsWf (VLevel.listEquiv_refl _) hOkCtorInd
  unfold VInductDecl.ctorTypeExpr at hCtorConstInd; rw [vExpr_foralls_instL] at hCtorConstInd
  obtain ⟨hTTCtorInd, hCtorRetInd⟩ := isDefEqCastB_peel_foralls_of_piDomWf hcl happ hcur
    hSpine.pi_dom_transfer hWf (by simp [VInductDecl.numParams, hP, hFsM]) hCtorConstInd hCtorIndT
  let ctorIdxsV := (vC.indices.map (·.instL indUs)).map (·.instList (ps ++ fsM))
  have hCtorRetIndClean : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const vC.name indUs) (ps ++ fsM))
      (VExpr.apps (.const it.name indUs) (ps ++ ctorIdxsV)) := by
    rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const,
      List.map_append, List.map_append] at hCtorRetInd
    have hLv : decl.indLvls.map (VLevel.inst indUs) = indUs := by
      unfold VInductDecl.indLvls; rw [← hIndUsLen]; exact params_map_inst_eq_self
    have hbP : ((VExpr.bvars decl.numParams vC.fields.length).map (·.instL indUs)).map
        (·.instList (ps ++ fsM)) = ps := by
      rw [vExpr_bvars_map_instL_w,
        vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append]; omega)]
      rw [show (ps ++ fsM).length - vC.fields.length - decl.numParams = 0 by
          simp only [List.length_append]; omega,
        List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simpa [ctorIdxsV, hLv, hbP] using hCtorRetInd
  obtain ⟨_, _, hIdxsEq⟩ := hSpine.ind_inj hWf hAllDF hIndConst hP hI hP
    (by simp [ctorIdxsV, hCIdxLen]; rfl) hPsTyped hIdxsTyped hCtorIndT hCtorRetIndClean
  have hStepIdxs : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj])) A := by
    have hLenIdxs : idxs.length = ctorIdxsV.length := by
      simp only [ctorIdxsV, List.length_map, hCIdxLen, hI']
    have h1 := isDefEqCastB_apps_congr_args hcl happ hcur
      (f := VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns)) (suf := [maj])
      hLenIdxs hIdxsEq (by simpa [VExpr.apps_append, List.append_assoc] using hRecT)
    simpa [VExpr.apps_append, List.append_assoc] using h1
  have hRecT2 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj])) A :=
    .trans (.symm hStepIdxs) hStepIdxs
  have hStepMaj : IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const it.name.mkRec recUs') (ps ++ ms ++ mns ++ ctorIdxsV ++ [maj]))
      (VExpr.apps (.const it.name.mkRec recUs')
        (ps ++ ms ++ mns ++ ctorIdxsV ++ [VExpr.apps (.const vC.name indUs) (ps ++ fsM)])) A :=
    isDefEqCastB_apps_congr_arg hcl happ hcur hMajToCtor (suf := []) hRecT2
  have hTTIota := induct_iota_build_tele_wf hRecUsLen hP hM hN hI hFsM hTTRec hTTCtorInd
  obtain ⟨_, hRed⟩ := induct_iota_beta_lhs_wf hcl happ hcur hSpine hWf hAllDF hIndBud hRecUsLen
    hRecUsWf hOkRec hP hM hN hFsM hTTIota
  exact ⟨hMajLenEq, .trans hStepIdxs (.trans hStepMaj
    (.defeq_cast hRed (.trans (.symm hStepMaj) hStepMaj)))⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 liveVLCtxChainWfCastB_to_ctxWfCastB
#assert_std3 sfUnifiedTcBodyAt_ctxWfCastB
#assert_std3 sfAssemblyInvH_ctxWfCastB
#assert_std3 NatOpsDefEqSoundCastBWf
#assert_std3 natOpsDefEqSoundCastBWf_of_unwf
#assert_std3 natOpsDefEqSoundCastBWf_of_envSound
#assert_std3 WhnfRecCicRulesCastBWf
#assert_std3 WhnfRecCicRulesCastBLinkedWf
#assert_std3 whnfRecCicRulesCastBWf_of_unwf
#assert_std3 whnfRecCicRulesCastBWf_of_linkedWf
#assert_std3 whnfRecCicRulesCastBWf_empty
#assert_std3 isDefEqCastB_peel_foralls_of_piDomWf
#assert_std3 isDefEqCastB_peel_foralls_lt_of_piDomWf
#assert_std3 isDefEqCastB_beta_lams_of_lamInv_piDomWf
#assert_std3 betaOneSoundCastBWf_of_lamInv_piDomTransferWf
#assert_std3 isDefEqCastB_beta_many_wf
#assert_std3 isDefEqCastB_beta_many_extra_wf
#assert_std3 betaSafeExpr_of_betaOneWf
#assert_std3 induct_iota_core_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
