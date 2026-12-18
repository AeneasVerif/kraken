/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Full Bundle, Boundary & `102`-Fn Non-Vacuity Witnesses
(`SingleFile/UnivTcFullAssemblyWpWitness2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) companion witness module to
`SingleFile/UnivTcFullAssemblyWpWitness`:

1. **`sfAsmWit_assembly_boundaries_inhabited`** (`0` hypotheses!):
   Directly on our real `5`-object `c0MultiHeapMod` memory `m0` (with live
   `lkNameGenMem (sfuWitSt + 24#64) pNm 0#64`!), concrete `(VBudget.top, oc := False, VEnv.empty,
   lkEnvEmpty)`, and zero-shadowing `sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv`, jointly
   inhabits:
   - `SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0`,
   - ALL `5/5` Wave-E algebraic extern boundaries (`SfAssemblyCicRcBoundary`,
     `SfAssemblyWhnfAlgExt`, `SfAssemblyInferAlgExt`, `SfAssemblyStructAlgExt` with ZERO
     `inv_lctx_ext_of_push`, AND `SfAssemblyDeltaAlgExt` over `sfAssemblyLevEqvSpec`!),
   - ALL `5` empty-env meta structures (`SfUnifiedCicMeta`, `WhnfRecCicRulesCastB`,
     `TcEnvProjCastBMeta`, `TcDefEqStructCastBMetaCore`, `TcDeltaCastMeta`),
   - ALL `7` compiled lower-layer assemblies (`TcLowerCicInvH`, `TcLowerDeepWhnfCastBPartH`,
     `TcLowerDeepInferCastBPartH`, `TcInferCastBLowerExt`, `TcDefEqStructCastBLowerH` with
     `inv_lctx_head_det`, `TcLiveDeltaExternsCastH`, `TcLowerDefEqDeltaPartCastH`)!
2. **`sfAsmWit_waveEBundle_inhabited`**:
   On the EXACT SAME concrete `5`-object `m0` + `VBudget.top` + `VEnv.empty` + `lkEnvEmpty` +
   `sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv`, given only the 4 pure-CC syntactic metatheory
   laws on `VEnv.empty` (`PiDomEqCastB`, `tr_ctxConv_head`, `strengthen_lc`, `pi_spine_bound` —
   ZERO C0/heap/memory/assembly hypotheses!), jointly inhabits FULL `SfAssemblyWaveEBundle`, ALL
   `15/15` verbatim `TcLowerDefEqInvH`, ALL `21/21` `TcLowerDeepInvH`, `TcLowerCicInvH`, `8/8`
   `TcLowerDeepInferCastB`, AND fires `sfUnified_lkTcFullWithLive_sound` on BOTH `pSort = Sort 0`
   and `pPropPi = Prop → Prop` on `m0`!
3. **`sfAsmWit_full102_sort0_propPi`** (`0` hypotheses!):
   Exercises the `102`-fn closed `Env.ofModuleRec lkTcFullRecMod` `lkTcFullH_check_sound` and
   `LkTcCallbackBridgeH` structural wiring on `m0` (`pSort` & `pPropPi`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer (lk_tc_check)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (lkSfEnvFindRtLocalSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
  (TcInferCastBLowerExt TcLowerDeepInferCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpWitness2 leaked arch imports: {arch.toList}"

/-! ## 1. Shared Empty-Env Meta Builders & `witTopAlgEnv` Boundary Helpers -/

private def witTopAlgEnv : Env := fun _ _ _ _ _ _ _ => True

private theorem wit_cCall_top_direct {Γc : Env} (hext : ExtSub witTopAlgEnv Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {k : Post bs} {m : Mem 64}
    (hEx : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs k m := by
  have hmem : Extern.mk nm as bs ∈ lkTcFullRecMod.externs := by
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hEx
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm', as', rs'⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  exact ⟨fun _ _ => False, hext ⟨nm, as, bs⟩ hmem xs m _ (fun _ _ _ _ => False) trivial,
    fun _ _ h => False.elim h⟩

private theorem wit_cCall_ext_direct {Ψ : CodeSpecEnv} {Γc : Env}
    (hext : ExtSub (sfAssemblyExtEnv Ψ witTopAlgEnv) Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {k : Post bs} {m : Mem 64}
    (hEx : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs k m := by
  have hmem : Extern.mk nm as bs ∈ lkTcFullRecMod.externs := by
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hEx
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm', as', rs'⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  exact ⟨fun _ _ => False,
    hext ⟨nm, as, bs⟩ hmem xs m _ (fun _ _ _ _ => False) (Or.inr trivial),
    fun _ _ h => False.elim h⟩

private theorem wit_trExprCastB_uniq_empty {InBound bud env oc lps v} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprCastB InBound bud env oc lkEnvEmpty lps v Δ e e1 →
      TrExprCastB InBound bud env oc lkEnvEmpty lps v Δ e e2 → e1 = e2 := by
  intro Δ e e1 e2 h1
  induction h1 generalizing e2 with
  | bvar hlu1 =>
    intro h2; cases h2 with | bvar hlu2 => rw [hlu1] at hlu2; exact Option.some.inj hlu2
  | fvar hlu1 =>
    intro h2; cases h2 with | fvar hlu2 => rw [hlu1] at hlu2; exact Option.some.inj hlu2
  | sort hu1 => intro h2; cases h2 with | sort hu2 => rw [hu1] at hu2; cases hu2; rfl
  | const hus1 => intro h2; cases h2 with | const hus2 => rw [hus1] at hus2; cases hus2; rfl
  | app _ _ ih1 ih2 => intro h2; cases h2 with | app h2f h2a => rw [ih1 h2f, ih2 h2a]
  | lam _ _ ih1 ih2 =>
    intro h2; cases h2 with | lam h2t h2b => have ht := ih1 h2t; subst ht; rw [ih2 h2b]
  | forallE _ _ ih1 ih2 =>
    intro h2; cases h2 with | forallE h2t h2b => have ht := ih1 h2t; subst ht; rw [ih2 h2b]
  | letE _ _ _ _ _ _ iht ihv ihb =>
    intro h2; cases h2 with | letE h2t h2v _ _ _ h2b =>
      have ht := iht h2t; have hv := ihv h2v; subst ht; subst hv; exact ihb h2b
  | lit => intro h2; cases h2; rfl
  | mdata _ ih => intro h2; cases h2 with | mdata h2' => exact ih h2'
  | proj _ _ hpr => obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := hpr; cases hf

private theorem wit_empty_deltaMeta_top (InBound : Nat → Prop) (hIB : InBoundWf InBound) :
    TcDeltaCastMeta InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty :=
  { castMeta := (sfAsmWit_empty_cicMeta_top InBound hIB).castMeta
    const_inv := fun _ _ h => False.elim h
    proj_congr := fun htrPT _ _ _ _ =>
      proj_congr_of_noStruct (fun _ _ _ hf => by simp [LkEnv.find?, lkEnvEmpty] at hf) htrPT }

private theorem wit_empty_projMeta_top (InBound : Nat → Prop) :
    TcEnvProjCastBMeta InBound VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty where
  consts_tr := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h
  const_proj_instL := fun _ _ => fun {_ _ _ _ _ _ _} htr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := htr; simp [LkEnv.find?, lkEnvEmpty] at hf
  hasProj_wf := fun h => by simp [LkEnv.find?, lkEnvEmpty] at h
  hasProj_param_wellTyped := fun h => by simp [LkEnv.find?, lkEnvEmpty] at h
  hasProj_field_rec := fun h => by simp [LkEnv.find?, lkEnvEmpty] at h

private theorem wit_assembly_boundaries_all {pLp : BitVec 64} :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
        (fun _ => True) :=
      { base :=
          { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
            envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
            rtNe := by decide, tc8Ne := by decide }
        R_env := rcUnit pLp
        envPNe := by decide }
    SfAssemblyCicRcBoundary cfg sfMissCodeSpecEnv witTopAlgEnv ∧
    SfAssemblyWhnfAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv ∧
    SfAssemblyInferAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv ∧
    SfAssemblyStructAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv ∧
    SfAssemblyDeltaAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv ∧
    TcLowerDeepInferCastBPartH SfAssemblyFrame (fun k => k ≤ 8) VBudget.top VEnv.empty oc
      lkEnvEmpty (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
      (SfAssemblyInvH cfg sfMissCodeSpecEnv)
      (sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  have hrc : SfAssemblyCicRcBoundary cfg sfMissCodeSpecEnv witTopAlgEnv :=
    ⟨by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial⟩
  have haW : SfAssemblyWhnfAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv :=
    ⟨by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial⟩
  have haI : SfAssemblyInferAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv :=
    ⟨by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial⟩
  have haS : SfAssemblyStructAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv :=
    ⟨by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial, by intros; exact Or.inr trivial,
     by intros; exact Or.inr trivial⟩
  have haD : SfAssemblyDeltaAlgExt cfg sfMissCodeSpecEnv witTopAlgEnv :=
    ⟨fun _ _ _ _ _ => Or.inr trivial, by intros; exact Or.inr trivial⟩
  have hst : ∀ {H Fr Δ lps k m}, SfAssemblyInvH cfg sfMissCodeSpecEnv H Fr Δ lps k m →
      (∃ R1, (cell64 sfuWitTc sfuWitSt ⋆ R1) m) ∧
      (∃ R2, (cell64 (sfuWitSt + 8#64) 0#64 ⋆ R2) m) :=
    fun ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩,
        _, _⟩ =>
      by unfold lkTypeCheckerMem at hmem; exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩⟩
  have hlctx : ∀ {H Fr Δ lps k m}, SfAssemblyInvH cfg sfMissCodeSpecEnv H Fr Δ lps k m →
      ∃ sh sn, (∃ R1, (cell64 sfuWitTc sfuWitSt ⋆ R1) m) ∧
        (∃ R2, (cell64 (sfuWitTc + 8#64) sh ⋆ R2) m) ∧
        (∃ R3, (cell64 (sfuWitTc + 16#64) sn ⋆ R3) m) :=
    fun ⟨_, _, ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩,
        _, _⟩ =>
      by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem
        have e16 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
        rw [e16] at hmem
        exact ⟨dyn.head, dyn.numIdx, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩⟩
  have hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame (fun k => k ≤ 8) VBudget.top
      VEnv.empty oc lkEnvEmpty (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
      (SfAssemblyInvH cfg sfMissCodeSpecEnv)
      (sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv) :=
    { infer_const_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1, 0#64, R2, h2, wit_cCall_ext_direct hext (by decide)⟩
      infer_lambda_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_ext_direct hext (by decide)⟩
      infer_pi_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_ext_direct hext (by decide)⟩
      infer_app_io_realizes := fun hext => by
        intros; simp only [leanTcInferAppSpec, Bool.true_eq_false, ↓reduceIte, collectAppArgsSpec]
        exact wit_cCall_ext_direct hext (by decide)
      infer_let_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_ext_direct hext (by decide)⟩
      infer_proj_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1, 0#64, R2, h2, wit_cCall_ext_direct hext (by decide)⟩
      inst1_app_sound := by intros; exact Or.inr trivial
      inst1_let_sound := by intros; exact Or.inr trivial }
  exact ⟨hrc, haW, haI, haS, haD, hInfPart⟩

public section

/-! ## 2. `0`-Hypothesis Full Wave-E Boundaries + Lower-Layer Assembly Witness -/

/-- **Genuine `0`-Hypothesis `SfAssemblyInvH` + ALL `5/5` Wave-E Boundaries & Lower Layers Witness
(`sfAsmWit_assembly_boundaries_inhabited`)**:
Directly on our REAL `5`-object `c0MultiHeapMod` memory `m0` (with live
`lkNameGenMem (sfuWitSt + 24#64) pNm 0#64`!), concrete `(VBudget.top, oc := False, VEnv.empty,
lkEnvEmpty)`, and zero-shadowing `sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv`, jointly
inhabits ALL `5/5` Wave-E algebraic extern boundaries (including `SfAssemblyStructAlgExt` with ZERO
`inv_lctx_ext_of_push` AND `SfAssemblyDeltaAlgExt` over `sfAssemblyLevEqvSpec`!) AND ALL `7`
compiled lower-layer assemblies (`TcLowerCicInvH`, `TcLowerDeepWhnfCastBPartH`,
`TcLowerDeepInferCastBPartH`, `TcInferCastBLowerExt`, `TcDefEqStructCastBLowerH`,
`TcLiveDeltaExternsCastH`, `TcLowerDefEqDeltaPartCastH`)! -/
theorem sfAsmWit_assembly_boundaries_inhabited :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pLp : BitVec 64) (H : LkHeapMap) (m0 : Mem 64) (Γalg : Env),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      SfAssemblyCicRcBoundary cfg sfMissCodeSpecEnv Γalg ∧
      SfAssemblyWhnfAlgExt cfg sfMissCodeSpecEnv Γalg ∧
      SfAssemblyInferAlgExt cfg sfMissCodeSpecEnv Γalg ∧
      SfAssemblyStructAlgExt cfg sfMissCodeSpecEnv Γalg ∧
      SfAssemblyDeltaAlgExt cfg sfMissCodeSpecEnv Γalg ∧
      TcLowerCicInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
        (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc (SfAssemblyInvH cfg sfMissCodeSpecEnv) 16
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDeepWhnfCastBPartH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv)
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDeepInferCastBPartH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv)
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      Nonempty (TcInferCastBLowerExt SfFrame4a (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        (fun _ => 0) sfuWitRt 0#64 sfuWitSt sfuWitTc (SfAssemblyInvH4a cfg sfMissCodeSpecEnv)
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg)) ∧
      TcDefEqStructCastBLowerH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        (fun _ => 0) sfuWitTc sfuWitRt sfuWitSt 0#64 sfuWitEnvP
        (SfAssemblyInvH cfg sfMissCodeSpecEnv) sfAssemblyFrameOps
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLiveDeltaExternsCastH SfAssemblyFrame sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv) (sfAssemblyLevEqvSpec Γalg)
        lkSfEnvFindRtLocalSpec (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDefEqDeltaPartCastH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt sfuWitTc (SfAssemblyInvH cfg sfMissCodeSpecEnv)
        (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) := by
  obtain ⟨_, pLp, _, _, H, m0, hMeta, _, _, _, _, _, _, _, hInvA, _, _, _, _, _, _⟩ :=
    sfAsmWit_nonempty_5obj_inv_top
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  obtain ⟨hrc, haW, haI, haS, haD, hInfPart⟩ := wit_assembly_boundaries_all (pLp := pLp)
  have hcic := sfAssembly_tcLowerCicInvH_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv hMeta hrc
  have hwhnf := sfAssembly_tcLowerDeepWhnfPart_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv
    hMeta.castMeta (whnfRecCicRulesCastB_empty hMeta.castMeta) hcic haW
  have hinf := sfAssembly_inferLowerExt_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv hcic haI
  have hdeqL := sfAssembly_defEqStructLowerH_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv hcic haS
  have hdelE := sfAssembly_liveDeltaExterns_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv haD
  have hdelP := sfAssembly_tcLowerDefEqDeltaPart_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv
    (wit_empty_deltaMeta_top (fun k => k ≤ 8) inBoundWf_le8) hcic haD
  exact ⟨VBudget.top, oc, pLp, H, m0, witTopAlgEnv, hInvA, hrc, haW, haI, haS, haD, hcic, hwhnf,
    hInfPart, ⟨hinf⟩, hdeqL, hdelE, hdelP⟩

/-! ## 3. Full `SfAssemblyWaveEBundle` + `15/15 TcLowerDefEqInvH` + `438+804`-Fn Capstone Witness -/

/-- **Full `SfAssemblyWaveEBundle` + `15/15 TcLowerDefEqInvH` + `sfUnified_lkTcFullWithLive_sound`
Non-Vacuity Witness on Concrete `m0` (`sfAsmWit_waveEBundle_inhabited`)**:
On our REAL `5`-object `c0MultiHeapMod` memory `m0` (live `lkNameGenMem`, `pSort = Sort 0`,
`pPropPi = Prop → Prop`), concrete `(VBudget.top, oc := False, VEnv.empty, lkEnvEmpty)`, and
zero-shadowing `sfAssemblyExtEnv sfMissCodeSpecEnv witTopAlgEnv`, given ONLY the 4 standard pure-CC
syntactic metatheory laws on `VEnv.empty` (`PiDomEqCastB`, `tr_ctxConv_head`, `strengthen_lc`,
`pi_spine_bound` — ZERO C0/heap/memory/assembly hypotheses!), jointly inhabits:
- **FULL `SfAssemblyWaveEBundle cfg sfMissCodeSpecEnv witTopAlgEnv`** (`14/14` fields!),
- **ALL `3` `SF-C2` lower contracts (`TcLowerCicInvH`, `21/21 TcLowerDeepInvH`, `15/15` verbatim
  `TcLowerDefEqInvH`) + `8/8` pure 19-rule `TcLowerDeepInferCastB`**,
- **AND fires `sfUnified_lkTcFullWithLive_sound` (`lk_tc_check.body` inside `sfAssemblyFullEnv`)
  on BOTH `pSort = Sort 0` AND `pPropPi = Prop → Prop` on `m0`!** -/
theorem sfAsmWit_waveEBundle_inhabited (ro : RoState)
    (hPiDom : ∀ v, PiDomEqCastB (fun k => k ≤ 8) VBudget.top VEnv.empty
      (fun _ _ _ _ _ _ => False) v)
    (hCtxConv : ∀ {lps : List LkName} {Δ : VLCtx} {fid A1 A2 u e e' T},
      u.eval (fun _ => 0) ≤ 8 →
      IsDefEqCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 0) Δ.toVCtx A1 A2 (.sort u) →
      TrExprS VEnv.empty lkEnvEmpty lps (Δ.pushLam (some fid) A1) e e' →
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 0) (A1 :: Δ.toVCtx) e' T →
      ∃ e2', TrExprS VEnv.empty lkEnvEmpty lps (Δ.pushLam (some fid) A2) e e2' ∧
        IsDefEqCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 0) (A2 :: Δ.toVCtx) e' e2' T)
    (hStr : ∀ {lps : List LkName} {Δ : VLCtx} {A e e' T},
      UnivTcFullCicBase.lkExprLC e →
      TrExprS VEnv.empty lkEnvEmpty lps (Δ.pushLam none A) e e' →
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 0) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS VEnv.empty lkEnvEmpty lps Δ e e0' ∧
        HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 0) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 0) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T)
    (hSpine : ∀ {U Γ T w}, w.eval (fun _ => 0) ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 0) Γ T (.sort w) →
      ∃ d : Nat, PiSpineBoundCastB (fun k => k ≤ 8) VBudget.top VEnv.empty
        (fun _ _ _ _ _ _ => False) U (fun _ => 0) d Γ T) :
    ∃ (pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (S : BitVec 64 → Prop) (m0 : Mem 64)
      (Γalg : Env),
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfAssemblyInvH cfg sfMissCodeSpecEnv H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0 ∧
      SfAssemblyWaveEBundle cfg sfMissCodeSpecEnv Γalg ∧
      TcLowerCicInvH SfAssemblyFrame (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv) 16 (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDeepInvH SfAssemblyFrame (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv) (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDefEqInvH SfAssemblyFrame (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH cfg sfMissCodeSpecEnv) (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      TcLowerDeepInferCastB SfFrame4a (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
        (SfAssemblyInvH4a cfg sfMissCodeSpecEnv) (sfAssemblyExtEnv sfMissCodeSpecEnv Γalg) ∧
      Func.wpRoInd ro (sfAssemblyFullEnv sfMissCodeSpecEnv Γalg) sfMissCodeSpecEnv
        lk_tc_check.body (sfuWitTc, pSort, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          SfAssemblyInvH cfg sfMissCodeSpecEnv H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
              H' .empty (.sort .zero) r))
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd ro (sfAssemblyFullEnv sfMissCodeSpecEnv Γalg) sfMissCodeSpecEnv
        lk_tc_check.body (sfuWitTc, pPropPi, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          SfAssemblyInvH cfg sfMissCodeSpecEnv H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
              H' .empty sfAsmPropPiExpr r))
        (fun _ _ _ _ => False) := by
  obtain ⟨_, pLp, pSort, pPropPi, H, m0, hMeta, _, _, hLiveSort, hLivePi, _, _, _, hInvA,
    _, _, _, _, _, _⟩ := sfAsmWit_nonempty_5obj_inv_top
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  obtain ⟨hrc, haW, haI, haS, haD, hInfPart⟩ := wit_assembly_boundaries_all (pLp := pLp)
  have hmCore : TcDefEqStructCastBMetaCore (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (fun _ => 0) :=
    nonvacuity_tcDefEqStructCastBMetaCore_empty (fun k => k ≤ 8) inBoundWf_le8 (fun _ => 0)
  have hmS : TcDefEqStructCastBMeta (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (fun _ => 0) :=
    { toTcDefEqStructCastBMetaCore := hmCore
      tr_ctxConv_head := hCtxConv
      strengthen_lc := hStr
      pi_spine_bound := hSpine }
  have hcic0 := sfAssembly_tcLowerCicInvH_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv hMeta hrc
  have hmI : TcInferCastBMeta (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (sfAssembly_inferLowerExt_of_compiled cfg sfMissCodeSpecEnv witTopAlgEnv hcic0 haI).domExpr :=
    { inBound_wf := inBoundWf_le8
      metaCast := hMeta.castMeta.metaCast
      curIdx_lt := fun h => False.elim h
      sort_inv := hMeta.castMeta.sort_inv
      const_inv := fun h => isDefEqCastB_const_inv (fun _ _ hc => False.elim hc) h
      tr_defeq_castB := fun h1 h2 hT => by cases wit_trExprCastB_uniq_empty h1 h2; exact hT
      lam_inv := fun {U v Γ A b T} h =>
        isDefEqCastB_lam_inv hMeta.castMeta.metaCast.closed (fun _ _ hc => False.elim hc)
          (fun hc => False.elim hc) h
      pi_dom_eq := fun {lps v Δ fE piE subst nm domE bodyE bi f A1 A2 B1 B2}
          _ _ _ _ _ _ hf1 hf2 => hPiDom v hf1 hf2 }
  have hB : SfAssemblyWaveEBundle cfg sfMissCodeSpecEnv witTopAlgEnv :=
    { hMeta := hMeta
      hr := whnfRecCicRulesCastB_empty hMeta.castMeta
      hbeta := betaOneSoundCastB_empty_of_piDom (hPiDom (fun _ => 0))
      hrc := hrc
      haW := haW
      haI := haI
      hmI := hmI
      heP := wit_empty_projMeta_top (fun k => k ≤ 8)
      hInfPart := hInfPart
      hmS := hmS
      hdm := wit_empty_deltaMeta_top (fun k => k ≤ 8) inBoundWf_le8
      haS := haS
      haD := haD
      hnoEta := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  obtain ⟨hcic, hdeep, hdefeq, h4a⟩ := hB.to_lower_triad
  let S : BitVec 64 → Prop := HeapReach H (fun p => p = pSort ∨ p = pPropPi)
  have hfp : LiveFootprint H S :=
    liveFootprint_reach (sfAssemblyInvH_to_noDangling hInvA) fun p hp =>
      hp.elim (· ▸ liveExprIn_liveObjAtH hLiveSort) (· ▸ liveExprIn_liveObjAtH hLivePi)
  have hSsort : S pSort := TwoZoneReach.root (Or.inl rfl)
  have hSpi : S pPropPi := TwoZoneReach.root (Or.inr rfl)
  have hLvlSort :
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.top VEnv.empty [] (fun _ => 0) (.sort .zero) :=
    fun u' hu => by cases hu; decide
  have hLvlPi :
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.top VEnv.empty [] (fun _ => 0) sfAsmPropPiExpr :=
    ⟨fun u' hu => by cases hu; decide, fun u' hu => by cases hu; decide⟩
  obtain ⟨_, _, _, hCheck, _, _⟩ := sfUnified_lkTcFullWithLive_sound (ro := ro) hB
  exact ⟨pLp, pSort, pPropPi, H, S, m0, witTopAlgEnv, hInvA, hB, hcic, hdeep, hdefeq, h4a,
    hCheck trivial hInvA hfp hSsort hLiveSort rfl rfl hLvlSort,
    hCheck trivial hInvA hfp hSpi hLivePi rfl rfl hLvlPi⟩

end

/-! ## 4. `102`-Fn Closed Structural-Wiring Non-Vacuity Witness (`0` Hyps!) -/

private def witCbAddrs : LkTcCallbackAddrs :=
  { checkFn := 0x91000#64, ensureSortFn := 0x92000#64, isPropFn := 0x93000#64
    isDefEqFn := 0x94000#64, addIndFn := 0x95000#64, tcCtx := 0x96000#64
    indWhnfFn := 0x97000#64, indInferFn := 0x98000#64, indCheckFn := 0x99000#64
    indEnsSortFn := 0x9A000#64, indEnsTypeFn := 0x9B000#64, indIsDefEqFn := 0x9C000#64
    indTcCtx := 0x9D000#64 }

private def witHeapDen (pSort pPropPi : BitVec 64) (m0 : Mem 64) :
    Env.InductiveCicBridge.LkHeapDen where
  denName := fun _ _ _ => False
  denLps := fun m p lps => m = m0 ∧ p = 1#64 ∧ lps = []
  denExpr := fun m p e => m = m0 ∧
    ((p = pSort ∧ e = .sort .zero) ∨ (p = pPropPi ∧ e = sfAsmPropPiExpr))
  denVExpr := fun m p v => m = m0 ∧
    ((p = pSort ∧ v = .sort .zero) ∨ (p = pPropPi ∧ v = .forallE (.sort .zero) (.sort .zero)))
  denLctx := fun m p Δ => m = m0 ∧ p = 1#64 ∧ Δ = .empty
  denEnv := fun m p le => m = m0 ∧ p = sfuWitEnvP ∧ le = lkEnvEmpty

private def witPsi (m0 : Mem 64) : CodeSpecEnv :=
  fun addr as rs _ m Q _ =>
    m = m0 ∧
    ((addr = witCbAddrs.checkFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i64] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i64], (h ▸ r0).1 = 0#64) ∧ Q r0 m0) ∨
     (addr = witCbAddrs.ensureSortFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i64] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i64], (h ▸ r0).1 = 0#64) ∧ Q r0 m0) ∨
     (addr = witCbAddrs.isPropFn ∧ as = [i64, i64, i32, i64, i64] ∧ rs = [i32] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i32], (h ▸ r0).1 = 0#32) ∧ Q r0 m0) ∨
     (addr = witCbAddrs.isDefEqFn ∧ as = [i64, i64, i32, i64, i64, i64] ∧ rs = [i32] ∧
        ∃ r0 : Tup Val rs, (∀ h : rs = [i32], (h ▸ r0).1 = 0#32) ∧ Q r0 m0))

private theorem witPsi_mono (m0 : Mem 64) : CodeSpecMono (witPsi m0) := by
  intro addr as rs xs m Q1 Q2 ⟨hm, h⟩ hQ
  refine ⟨hm, ?_⟩
  rcases h with ⟨h1, h2, h3, r0, hr0, hq⟩ | ⟨h1, h2, h3, r0, hr0, hq⟩ |
    ⟨h1, h2, h3, r0, hr0, hq⟩ | ⟨h1, h2, h3, r0, hr0, hq⟩
  · exact Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, r0, hr0, hQ _ _ hq⟩))

private def sfAsmWitInv {budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (H5 : LkHeapMap) (pLp : BitVec 64)
    (_v : Nat → Nat) (H : LkHeapMap) (Fr : SfAssemblyFrame) (_Δ : VLCtx) (_lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  H = H5 ∧
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches),
    dyn.head = 1#64 ∧ dyn.fl.toNat ≤ k ∧ LkLiveObjAtH H dyn.lpP ∧
    (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
     lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32
       dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
       sfuWitHooks 1024#64 ⋆
     cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
     cs.mem sfuWitSt ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
     lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
     SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ Fr.tcFr.mem) m

private theorem sfAsmWitInv_tcLowerCic {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {pLp : BitVec 64} {H5 : LkHeapMap}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (hwf5 : LkHeapWf H5) (hnd5 : LkHeapNoDanglingH H5) (htc5 : LkHeapTcWf 16 H5) :
    TcLowerCicInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v okV
      sfuWitRt 0#64 sfuWitSt sfuWitTc (sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v) 16
      witTopAlgEnv := by
  have hLpsLive : ∀ {H : LkHeapMap} {lp : BitVec 64} {lps : List LkName},
      LiveLpsIn H lp lps → LkLiveObjAtH H lp := by
    intro H lp lps hlp; cases lps with
    | nil =>
      dsimp only [LiveLpsIn, LkListRealizes] at hlp; subst hlp
      exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases hlp with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  refine
    { inv_mono := fun hle ⟨hEq, dyn, cs, hhd, hfl, hlp, hm⟩ =>
        ⟨hEq, dyn, cs, hhd, Nat.le_trans hfl hle, hlp, hm⟩
      inv_wf := fun ⟨hEq, _⟩ => hEq ▸ hwf5
      inv_noDangling := fun ⟨hEq, _⟩ => hEq ▸ hnd5
      inv_mdata_le := fun ⟨hEq, _⟩ he => (htc5.2.2 _ _ (hEq ▸ he)).1
      inv_ptrs := fun _ _ _ _ _ _ ⟨_, dyn, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
          ⟨sfuWitEnvP, _, by fperm hmem, by decide⟩⟩
      inv_err := fun _ _ _ _ _ _ ⟨_, dyn, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem lkKernelDiagMem at hmem; exact ⟨dyn.err, _, by fperm hmem⟩
      inv_hooks := fun _ _ _ _ _ _ ⟨_, dyn, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem; exact ⟨sfuWitHooks, _, by fperm hmem⟩
      inv_eager := fun _ _ _ _ _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        exact ⟨dyn.er, _, by fperm hmem, fun er' m' hm' =>
          ⟨hEq, { dyn with er := er' }, cs, hhd, hfl, hlp, by unfold lkTypeCheckerMem; fperm hm'⟩⟩
      inv_lparams := fun _ _ _ _ _ lp _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ hlpNew _ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.lpP, _, by fperm hmem, hlp,
          fun m1 hm1 => ⟨hEq, { dyn with lpP := lp }, cs, hhd, hfl, hLpsLive hlpNew,
            by unfold lkTypeCheckerMem; fperm hm1⟩,
          fun H' S' k' m2 _ _ _ ⟨hEq', dyn', cs', hhd', hfl', _, hm2⟩ => by
            unfold lkTypeCheckerMem at hm2
            exact ⟨dyn'.lpP, _, by fperm hm2, fun m3 hm3 =>
              ⟨hEq', { dyn' with lpP := dyn.lpP }, cs', hhd', hfl', hEq' ▸ hEq ▸ hlp,
                by unfold lkTypeCheckerMem; fperm hm3⟩⟩⟩
      inv_fuel := fun _ _ _ _ _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hnz m' hm' => ?_⟩
        have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq h0)
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, h1]; omega), h1]
        exact ⟨hEq, { dyn with fl := dyn.fl - 1#64 }, cs, hhd, by dsimp only; omega, hlp,
          by unfold lkTypeCheckerMem; fperm hm'⟩
      inv_rec := fun _ _ _ _ _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hnz m1 hm1 => ?_⟩
        have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hnz (BitVec.eq_of_toNat_eq h0)
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, h1]; omega), h1]
        exact ⟨hEq, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs, hhd,
          by dsimp only; omega, hlp, by unfold lkTypeCheckerMem; fperm hm1⟩
      inv_rec_exit := fun _ _ _ _ _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
          ⟨hEq, { dyn with recD := dyn.recD - 1#64 }, cs, hhd, hfl, hlp,
            by unfold lkTypeCheckerMem; fperm hm'⟩⟩
      inv_lctx_save := fun _ _ _ _ _ _ ⟨hEq, dyn, cs, hhd, hfl, hlp, hmem⟩ => by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem
        have e16 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
        rw [e16] at hmem
        refine ⟨dyn.head, dyn.numIdx, _, by fperm hmem, hhd ▸ Or.inr (Or.inl (by decide)),
          fun H' S' k' m' _ _ _ ⟨hEq', dyn', cs', hhd', hfl', hlp', hm'⟩ => by
            unfold lkTypeCheckerMem lkLocalCtxMem at hm'; rw [e16] at hm'
            exact ⟨dyn'.head, dyn'.numIdx, _, by fperm hm',
              by rw [hhd, hhd']; exact lkLctxScopeExtH_refl H' S' 1#64,
              fun m'' hm'' => ⟨hEq', { dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs',
                hhd, hfl', hlp', by unfold lkTypeCheckerMem lkLocalCtxMem; rw [e16]; fperm hm''⟩⟩,
          fun H' S' _ k' m' _ _ _ ⟨hEq', dyn', cs', hhd', hfl', hlp', hm'⟩ => by
            unfold lkTypeCheckerMem lkLocalCtxMem at hm'; rw [e16] at hm'
            exact ⟨dyn'.head, dyn'.numIdx, _, by fperm hm',
              fun m'' hm'' => ⟨hEq', { dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs',
                hhd, hfl', hlp', by unfold lkTypeCheckerMem lkLocalCtxMem; rw [e16]; fperm hm''⟩⟩⟩
      inc_ok := by intros; exact trivial
      dec_scalar_ok := by intros; exact trivial
      dec_drop_ok := by intros; exact trivial
      setErr_ok := by intros; exact trivial
      syncEnv_ok := by intros; exact trivial
      hasLooseBvars_ok := by intros; exact trivial
      hasFvar_ok := by intros; exact trivial
      mapInsert_ok := by intros; exact trivial
      psetInsert_ok := by intros; exact trivial
      isLetFvar_ok := by intros; exact trivial
      isEagerReduce_ok := by intros; exact trivial
      isQuotInit_ok := by intros; exact trivial
      toProjIdx_ok := by intros; exact trivial
      natSizeInBytes_ok := by intros; exact trivial
      checkNatSize_ok := by intros; exact trivial
      isStrOfList_ok := by intros; exact trivial
      getAppFn_ok := by intros; exact trivial
      tag_ok := by intros; exact trivial
      tag_lit_ok := by intros; exact trivial
      ctorGet_ok := by intros; exact trivial
      ctorGet_litNat_ok := by intros; exact trivial
      normZero_ok := by intros; exact trivial
      levelEquiv_ok := by intros; exact trivial
      checkLevel_ok := by intros; exact trivial
      levelMkSucc_ok := by intros; exact trivial
      exprMkSort_ok := by intros; exact trivial
      exprEqv_ok := by intros; exact trivial
      litEq_ok := by intros; exact trivial
      litType_ok := by intros; exact trivial
      lctxFindDeclFvar_ok := by intros; exact trivial
      lctxWhnfFvar_ok := by intros; exact trivial
      mapFind_whnf_sound := by intros; exact trivial
      mapFind_infer_sound := by intros; exact trivial
      mapFind_infer_sort_sound := by intros; exact trivial
      psetContains_defEq_sound := by intros; exact trivial
      unfoldDef_sound := by intros; exact trivial
      accel_sound := by intros; exact trivial
      isBoolTrue_sound := by intros; exact trivial
      isNatZero_sound := by intros; exact trivial
      isNatSucc_sound := by intros; exact trivial
      strLitToCtor_sound := by intros; exact trivial }

private theorem sfAsmWitInv_tcLowerDeep {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {pLp : BitVec 64} {H5 : LkHeapMap}
    {v : Nat → Nat} {okV : List LkName → Prop} :
    TcLowerDeepInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v okV
      sfuWitRt 0#64 sfuWitSt sfuWitTc (sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v)
      witTopAlgEnv := by
  have hst : ∀ {H Fr Δ lps k m}, sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v H Fr Δ lps k m →
      (∃ R1, (cell64 sfuWitTc sfuWitSt ⋆ R1) m) ∧
      (∃ R2, (cell64 (sfuWitSt + 8#64) 0#64 ⋆ R2) m) := fun ⟨_, _, _, _, _, _, hm⟩ => by
    unfold lkTypeCheckerMem at hm; exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩
  have hlctx : ∀ {H Fr Δ lps k m}, sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v H Fr Δ lps k m →
      ∃ sh sn, (∃ R1, (cell64 sfuWitTc sfuWitSt ⋆ R1) m) ∧
        (∃ R2, (cell64 (sfuWitTc + 8#64) sh ⋆ R2) m) ∧
        (∃ R3, (cell64 (sfuWitTc + 16#64) sn ⋆ R3) m) := fun ⟨_, dyn, _, _, _, _, hm⟩ => by
    unfold lkTypeCheckerMem lkLocalCtxMem at hm
    have e16 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
    rw [e16] at hm
    exact ⟨dyn.head, dyn.numIdx, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩
  refine
    { infer_const_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1, 0#64, R2, h2, wit_cCall_top_direct hext (by decide)⟩
      infer_lambda_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_top_direct hext (by decide)⟩
      infer_pi_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_top_direct hext (by decide)⟩
      infer_app_io_realizes := fun hext => by
        intros; simp only [leanTcInferAppSpec, Bool.true_eq_false, ↓reduceIte, collectAppArgsSpec]
        exact wit_cCall_top_direct hext (by decide)
      infer_let_realizes := fun hext => by
        intros; obtain ⟨sh, sn, ⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, R2, h2, sn, R3, h3, wit_cCall_top_direct hext (by decide)⟩
      infer_proj_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1, 0#64, R2, h2, wit_cCall_top_direct hext (by decide)⟩
      inst1_app_sound := by intros; exact trivial
      inst1_let_sound := by intros; exact trivial
      reduce_proj_core_realizes := fun hext => by
        intros; dsimp only [leanTcReduceProjCoreSpec]; exact wit_cCall_top_direct hext (by decide)
      reduce_bin_nat_op_realizes := fun hext => by
        intros; dsimp only [leanTcReduceBinNatOpSpec]; exact wit_cCall_top_direct hext (by decide)
      reduce_pow_realizes := fun hext => by
        intros; dsimp only [leanTcReducePowSpec]; exact wit_cCall_top_direct hext (by decide)
      reduce_shiftLeft_realizes := fun hext => by
        intros; dsimp only [leanTcReduceShiftLeftSpec]; exact wit_cCall_top_direct hext (by decide)
      reduce_bin_nat_pred_realizes := fun hext => by
        intros; dsimp only [leanTcReduceBinNatPredSpec]; exact wit_cCall_top_direct hext (by decide)
      reduce_nat_realizes := fun hext => by
        intros; dsimp only [leanTcReduceNatSpec]; exact wit_cCall_top_direct hext (by decide)
      whnf_core_app_realizes := fun hext => by
        intros; dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
        exact wit_cCall_top_direct hext (by decide)
      quot_rec_realizes := fun hext => by
        intros; dsimp only [leanTcQuotReduceRecSpec]; exact wit_cCall_top_direct hext (by decide)
      mk_nullary_cnstr_realizes := fun hext => by
        intros; dsimp only [leanTcMkNullaryCnstrSpec, collectAppArgsSpec]
        exact wit_cCall_top_direct hext (by decide)
      expand_eta_struct_realizes := fun hext => by
        intros; dsimp only [leanTcExpandEtaStructSpec, collectAppArgsSpec]
        exact wit_cCall_top_direct hext (by decide)
      to_cnstr_when_K_realizes := fun _ => by
        intro H _ _ _ _ _ iv np; intros
        have hK : IsKTargetInEnv VEnv.empty lkEnvEmpty H iv np := by assumption
        obtain ⟨ivVal, _, _, _, hf, _, _, _, _⟩ := hK
        simp [LkEnv.find?, lkEnvEmpty] at hf
      to_cnstr_when_structure_realizes := fun hext => by
        intros; dsimp only [leanTcToCnstrWhenStructureSpec]
        exact wit_cCall_top_direct hext (by decide)
      induct_rec_realizes := fun hext => by
        intros; dsimp only [leanTcInductiveReduceRecSpec]
        exact wit_cCall_top_direct hext (by decide) }

private theorem sfAsmWitInv_tcLowerDefEq {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {pLp : BitVec 64} {H5 : LkHeapMap}
    {v : Nat → Nat} {okV : List LkName → Prop} :
    TcLowerDefEqInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v okV
      sfuWitRt 0#64 sfuWitSt sfuWitTc (sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v)
      witTopAlgEnv := by
  have hst : ∀ {H Fr Δ lps k m}, sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v H Fr Δ lps k m →
      (∃ R1, (cell64 sfuWitTc sfuWitSt ⋆ R1) m) ∧
      (∃ R2, (cell64 (sfuWitSt + 8#64) 0#64 ⋆ R2) m) := fun ⟨_, _, _, _, _, _, hm⟩ => by
    unfold lkTypeCheckerMem at hm; exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩
  have hlctx : ∀ {H Fr Δ lps k m}, sfAsmWitInv (budC := budC) (oc := oc) H5 pLp v H Fr Δ lps k m →
      ∃ sh sn R1 R4, (cell64 sfuWitTc sfuWitSt ⋆ R1) m ∧
        (cell64 (sfuWitTc + 8#64) sh ⋆ cell64 (sfuWitTc + 16#64) sn ⋆ R4) m :=
    fun ⟨_, dyn, _, _, _, _, hm⟩ => by
      unfold lkTypeCheckerMem lkLocalCtxMem at hm
      have e16 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
      rw [e16] at hm; exact ⟨dyn.head, dyn.numIdx, _, _, by fperm hm, by fperm hm⟩
  refine
    { getAppNumArgs_sort_ok := by intros; exact trivial
      is_unit_like_loop_realizes := fun hext => by
        intros
        exact ⟨1, by dsimp only [leanTcUnitPiLoop]; exact wit_cCall_top_direct hext (by decide)⟩
      is_unit_like_sort_loop_realizes := fun hext => by
        intros
        exact ⟨1, by dsimp only [leanTcUnitPiLoop]; exact wit_cCall_top_direct hext (by decide)⟩
      is_def_eq_binding_realizes := fun hext => by
        intros; obtain ⟨sh, sn, R1, R4, h1, h4⟩ := hlctx (by assumption)
        exact ⟨sfuWitSt, R1, h1, sh, sn, R4, h4, wit_cCall_top_direct hext (by decide)⟩
      is_def_eq_app_realizes := fun hext => by
        intros; dsimp only [leanTcIsDefEqAppSpec]; exact wit_cCall_top_direct hext (by decide)
      is_def_eq_args_realizes := fun hext => by
        intros
        exact ⟨1, by dsimp only [leanTcDefEqArgsLoop]; exact wit_cCall_top_direct hext (by decide)⟩
      eta_expand_iota_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, _⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1,
          by dsimp only [collectAppArgsSpec]; exact wit_cCall_top_direct hext (by decide)⟩
      eta_expand_iota_sort_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, _⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1,
          by dsimp only [collectAppArgsSpec]; exact wit_cCall_top_direct hext (by decide)⟩
      try_eta_exp_realizes := fun hext => by
        intros; dsimp only [leanTcTryEtaExpansionCoreSpec]
        exact wit_cCall_top_direct hext (by decide)
      try_eta_struct_realizes := fun hext => by
        intros; dsimp only [leanTcTryEtaStructCoreSpec]; exact wit_cCall_top_direct hext (by decide)
      lazy_delta_step_realizes := fun hext => by
        intros; obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hst (by assumption)
        exact ⟨sfuWitSt, R1, h1, 0#64, R2, h2, wit_cCall_top_direct hext (by decide)⟩
      lazy_delta_proj_realizes := fun hext => by
        intros; dsimp only [leanTcLazyDeltaProjReductionSpec]
        exact wit_cCall_top_direct hext (by decide)
      const_after_delta_ok := fun hext => by intros; exact wit_cCall_top_direct hext (by decide)
      fvar_after_delta_ok := fun hext => by intros; exact wit_cCall_top_direct hext (by decide)
      proj_match_after_delta_ok := fun hext => by
        intros; exact wit_cCall_top_direct hext (by decide) }

public section

/-- **Zero-Hypothesis `102`-Fn Closed Structural-Wiring Non-Vacuity Witness**
(`sfAsmWit_full102_sort0_propPi`):
Explicitly exercises the `102`-fn closed `Env.ofModuleRec lkTcFullRecMod` `lkTcFullH_check_sound`
and `LkTcCallbackBridgeH` structural wiring on the concrete `5`-object `c0MultiHeapMod` memory `m0`
(`pSort = Sort 0`, `pPropPi = Prop → Prop`) using abstract `witTopAlgEnv`, `witPsi`, and
`sfAsmWitInv`! -/
theorem sfAsmWit_full102_sort0_propPi (ro : RoState) :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort pPropPi : BitVec 64) (H : LkHeapMap) (S : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : (Nat → Nat) → LkHeapMap → SfAssemblyFrame → VLCtx → List LkName → Nat →
        Mem 64 → Prop)
      (Γext : Env) (Ψ : CodeSpecEnv) (den : Env.InductiveCicBridge.LkHeapDen)
      (addrs : LkTcCallbackAddrs),
      let okVal : List Nat → Prop := fun us => ∀ u ∈ us, u ≤ 6
      let okV : (Nat → Nat) → List LkName → Prop :=
        fun v lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0
      (∀ v, invH v H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m0) ∧
      LiveFootprint H S ∧ S pSort ∧ S pPropPi ∧
      LiveExprIn H pSort (.sort .zero) ∧ LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      (∃ Q, Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, sfuWitEnvP, 1#32, pPropPi, 1#64, 0x7000#64, ()) m0 Q
        (fun _ _ _ _ => False)) ∧
      TcCastMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty ∧
      (∀ v, TcLowerCicInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) 16 Γext) ∧
      (∀ v, TcLowerDeepInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) Γext) ∧
      (∀ v, TcLowerDefEqInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
        v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) Γext) ∧
      LkTcCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc okVal ro Ψ Γext
        den addrs lkEnvEmpty sfuWitEnvP sfuWitTc invH ∧
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (sfuWitTc, pSort, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH (fun _ => 0) H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
              H' .empty (.sort .zero) r))
        (fun _ _ _ _ => False) ∧
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (sfuWitTc, pPropPi, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH (fun _ => 0) H' ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100 m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
              H' .empty sfAsmPropPiExpr r))
        (fun _ _ _ _ => False) := by
  obtain ⟨budC, oc, pNm, pLp, pSort, pPropPi, H, m0, hMeta, _, _, hLiveSort, hLivePi,
    _, _, hInvU, _, _, _, _, _, _, _⟩ := sfAsmWit_nonempty_5obj_inv
  rcases hInvU with ⟨_, dyn, cs, _, _, hwfH, hndH, htcH, _, _, _, _, _, _, hfl, _, _, hch, hlp, _,
    hmem⟩
  have hhd : dyn.head = 1#64 := hch
  have hlpLive : LkLiveObjAtH H dyn.lpP := by
    dsimp only [LiveLpsIn, LkListRealizes] at hlp; rw [hlp]; exact Or.inr (Or.inl (by decide))
  let invH := sfAsmWitInv (budC := budC) (oc := oc) H pLp
  have hInv0 : ∀ v lps, invH v H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty lps 100 m0 :=
    fun _ _ => ⟨rfl, dyn, cs, hhd, hfl, hlpLive, hmem⟩
  let S : BitVec 64 → Prop := HeapReach H (fun p => p = pSort ∨ p = pPropPi)
  have hfp : LiveFootprint H S := liveFootprint_reach hndH fun p hp =>
    hp.elim (· ▸ liveExprIn_liveObjAtH hLiveSort) (· ▸ liveExprIn_liveObjAtH hLivePi)
  have hSsort : S pSort := TwoZoneReach.root (Or.inl rfl)
  have hSpi : S pPropPi := TwoZoneReach.root (Or.inr rfl)
  let okVal : List Nat → Prop := fun us => ∀ u ∈ us, u ≤ 6
  let okV : (Nat → Nat) → List LkName → Prop :=
    fun v lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0
  have hcic : ∀ v, TcLowerCicInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
      v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) 16 witTopAlgEnv := fun _ =>
    sfAsmWitInv_tcLowerCic hwfH hndH htcH
  have hdeep : ∀ v, TcLowerDeepInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
      v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) witTopAlgEnv := fun _ =>
    sfAsmWitInv_tcLowerDeep
  have hdefeq : ∀ v, TcLowerDefEqInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty
      v (okV v) sfuWitRt 0#64 sfuWitSt sfuWitTc (invH v) witTopAlgEnv := fun _ =>
    sfAsmWitInv_tcLowerDefEq
  have hCohSort : ∀ lps v, TrExprCohSub (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty lps v .empty
      (.sort .zero) := fun _ _ => ⟨fun _ _ h1 h2 => by cases h1; cases h2; exact .sort, trivial⟩
  have hCohPi : ∀ lps v, TrExprCohSub (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty lps v .empty
      sfAsmPropPiExpr := fun lps v =>
    (trExprCastBS_noLetProj_equiv (InBound := fun k => k ≤ 8) (bud := budC) (env := VEnv.empty)
      (oc := oc) (lkenv := lkEnvEmpty) (lps := lps) (v := v) (Δ := .empty)
      (eE := sfAsmPropPiExpr) (e' := .forallE (.sort .zero) (.sort .zero))
      (by simp [sfAsmPropPiExpr, lkExprNoLetProj])).2
  have hbr : LkTcCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc okVal ro
      (witPsi m0) witTopAlgEnv (witHeapDen pSort pPropPi m0) witCbAddrs lkEnvEmpty sfuWitEnvP
      sfuWitTc invH := by
    refine
      { codeSpec_mono := witPsi_mono m0
        uses_declared := ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        okVal_nonempty := fun lps =>
          ⟨List.replicate lps.length 0, List.length_replicate, fun u hu => by
            rw [(List.mem_replicate.mp hu).2]; omega⟩
        invH_expr_det := fun ⟨h1, _⟩ ⟨h2, _⟩ hd1 hd2 => by
          subst h1; subst h2; exact liveExprIn_func hwfH hd1 hd2
        check_cb := fun hEnv _ hLps hExpr hPsi => ?_
        ensureSort_cb := fun hEnv _ hSort hTy hPsi => ?_
        isProp_cb := fun hEnv hTy hPsi => ?_
        isDefEq_cb := fun hEnv _ hT hS hPsi => ?_ }
    · obtain ⟨rfl, rfl, rfl⟩ := hLps; obtain ⟨_, hEx⟩ := hExpr
      rcases hEx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, fun _ _ _ => hInv0 _ [], hfp, hSsort,
          hLiveSort, rfl, fun _ _ _ => hCohSort [] _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
        · have hz : r0 = 0#64 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, fun _ _ _ => hInv0 _ [], hfp, hSpi,
          hLivePi, rfl, fun _ _ _ => hCohPi [] _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
        · have hz : r0 = 0#64 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
    · obtain ⟨rfl, hExS⟩ := hSort; obtain ⟨_, hExT⟩ := hTy
      have hSty : S _ := hExT.elim (fun h => h.1 ▸ hSsort) (fun h => h.1 ▸ hSpi)
      rcases hExS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, .sort .zero, fun _ _ _ => hInv0 _ _, hfp,
          hSsort, Or.inr hSty, hLiveSort, rfl, .sort rfl, fun _ _ _ => hCohSort _ _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#64 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩)⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, sfAsmPropPiExpr, fun _ _ _ => hInv0 _ _,
          hfp, hSpi, Or.inr hSty, hLivePi, rfl, .forallE (.sort rfl) (.sort rfl),
          fun _ _ _ => hCohPi _ _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#64 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inl ⟨h1, h2, h3, (0#64, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩)⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
    · obtain ⟨rfl, hEx⟩ := hTy
      rcases hEx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, fun _ _ _ => hInv0 _ _, hfp, hSsort,
          hLiveSort, fun _ _ _ => hCohSort _ _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
        · simp [witCbAddrs] at hc
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, fun _ _ _ => hInv0 _ _, hfp, hSpi,
          hLivePi, fun _ _ _ => hCohPi _ _, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩ | ⟨hc, _⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
        · simp [witCbAddrs] at hc
    · obtain ⟨rfl, hEx1⟩ := hT; obtain ⟨_, hEx2⟩ := hS
      rcases hEx1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hEx2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, .sort .zero, .sort .zero,
          fun _ _ _ => hInv0 _ _, hfp, hSsort, hSsort, hLiveSort, hLiveSort, rfl, rfl, .sort rfl,
          .sort rfl, fun _ _ _ => ⟨hCohSort _ _, hCohSort _ _⟩, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, .sort .zero, sfAsmPropPiExpr,
          fun _ _ _ => hInv0 _ _, hfp, hSsort, hSpi, hLiveSort, hLivePi, rfl, rfl, .sort rfl,
          .forallE (.sort rfl) (.sort rfl), fun _ _ _ => ⟨hCohSort _ _, hCohPi _ _⟩, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, sfAsmPropPiExpr, .sort .zero,
          fun _ _ _ => hInv0 _ _, hfp, hSpi, hSsort, hLivePi, hLiveSort, rfl, rfl,
          .forallE (.sort rfl) (.sort rfl), .sort rfl, fun _ _ _ => ⟨hCohPi _ _, hCohSort _ _⟩,
          fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
      · refine ⟨H, S, ⟨⟨AllocMap.empty, emp⟩, none⟩, 100, sfAsmPropPiExpr, sfAsmPropPiExpr,
          fun _ _ _ => hInv0 _ _, hfp, hSpi, hSpi, hLivePi, hLivePi, rfl, rfl,
          .forallE (.sort rfl) (.sort rfl), .forallE (.sort rfl) (.sort rfl),
          fun _ _ _ => ⟨hCohPi _ _, hCohPi _ _⟩, fun _ _ => ?_⟩
        rcases hPsi with ⟨_, ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨h1, h2, h3, ⟨r0, ⟨⟩⟩, hr0, hq⟩⟩
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · simp [witCbAddrs] at hc
        · have hz : r0 = 0#32 := hr0 rfl; subst hz
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (0#32, ()), fun _ => rfl, hq,
            fun _ h => (h rfl).elim⟩))⟩
  have hLvlSort :
      LkExprLevelsBound (fun k => k ≤ 8) budC VEnv.empty [] (fun _ => 0) (.sort .zero) :=
    fun u' hu => by cases hu; decide
  have hLvlPi :
      LkExprLevelsBound (fun k => k ≤ 8) budC VEnv.empty [] (fun _ => 0) sfAsmPropPiExpr :=
    ⟨fun u' hu => by cases hu; decide, fun u' hu => by cases hu; decide⟩
  have hok0 : okV (fun _ => 0) [] :=
    ⟨[], rfl, (fun _ h => by cases h), funext fun i => by cases i <;> rfl⟩
  exact ⟨budC, oc, pSort, pPropPi, H, S, m0, invH, witTopAlgEnv, witPsi m0,
    witHeapDen pSort pPropPi m0, witCbAddrs, fun v => hInv0 v [], hfp, hSsort, hSpi, hLiveSort,
    hLivePi,
    ⟨fun _ _ => True, rfl, Or.inl ⟨rfl, rfl, rfl, (0#64, ()), fun _ => rfl, trivial⟩⟩,
    hMeta.castMeta, hcic, hdeep, hdefeq, hbr,
    lkTcFullH_check_sound hMeta.castMeta (hcic (fun _ => 0)) (hdeep (fun _ => 0))
      (hdefeq (fun _ => 0)) hok0 (hInv0 (fun _ => 0) []) hfp hSsort hLiveSort rfl rfl
      hLvlSort,
    lkTcFullH_check_sound hMeta.castMeta (hcic (fun _ => 0)) (hdeep (fun _ => 0))
      (hdefeq (fun _ => 0)) hok0 (hInv0 (fun _ => 0) []) hfp hSpi hLivePi rfl rfl
      hLvlPi⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAsmWit_assembly_boundaries_inhabited
#assert_std3 sfAsmWit_waveEBundle_inhabited
#assert_std3 sfAsmWit_full102_sort0_propPi

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
