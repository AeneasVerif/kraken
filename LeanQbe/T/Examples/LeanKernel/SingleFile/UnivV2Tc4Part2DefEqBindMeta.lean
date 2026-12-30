/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqMeta
import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19e: Pure Binding-Telescope Combinators for
`is_def_eq_binding`
(`SingleFile/UnivV2Tc4Part2DefEqBindMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Single-step binding combinators (reused by `lean__tc_is_def_eq_binding` for both `.lam` and
`.forallE`, covering both fresh-fvar and `lkDontCareExpr` / locally-closed binder steps):
- `v2Bind_instPure_of_bvr_le`, `v2Bind_instPure_snoc`, `v2Bind_instRev_lam`,
  `v2Bind_instRev_forallE`, `v2Bind_eqv_instPure`
- `v2SemDefEqRel_lam_step_lc`, `v2SemDefEqRel_forallE_step_lc`
- `v2SemDefEqRel_lam_step_fvar`, `v2SemDefEqRel_forallE_step_fvar`
- `v2DefEqPre_bind_dom`, `v2DefEqPre_bind_body_lc`, `v2DefEqPre_bind_body_fvar`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBindMeta

open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta (v2_noFVar_of_not_hasFVar)
open UnivV2Tc4Part2DefEqMeta

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqBindMeta leaked arch imports: {arch.toList}"

private theorem bm_trExprS_pushLam_none_lc {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} (hcl : env.Closed) {Δ : VLCtx} {d' : VExpr} {e : LkExpr} {e' : VExpr}
    (hlc : lkExprLC e) (htr : TrExprS env lkenv lps Δ e e') :
    TrExprS env lkenv lps (Δ.pushLam none d') e (e'.liftN 1 0) :=
  UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc hcl hlc (fun _ h => by cases h) htr

private theorem bm_inst1_rev_eq (a : LkExpr) :
    ∀ (e : LkExpr) (off : Nat), e.instantiatePure off [a] true =
      e.instantiatePure off [a] false := by
  intro e; induction e with
  | bvar i =>
    intro off
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton]
    split
    · rfl
    · split
      · have hi : i = off := by omega
        subst hi; simp [Nat.sub_self]
      · rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro off; simp [LkExpr.instantiatePure]
  | app _ _ ih1 ih2 => intro off; simp only [LkExpr.instantiatePure, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, ih1, ih2]
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    intro off; simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off; simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off; simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      ih]

private theorem bm_trExprS_inst1_fvar {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fid : LkName} {D : VExpr} {e : LkExpr} {e' : VExpr}
    (hFr : vLCtxFreshFVar Δ fid)
    (hbvr : e.structLooseBVarRange ≤ 1)
    (htr : TrExprS env lkenv lps (Δ.pushLam none D) e e') :
    TrExprS env lkenv lps (Δ.pushLam (some fid) D) (e.instantiatePure 0 [.fvar fid] false) e' := by
  rw [← bm_inst1_rev_eq]
  have h1 := UnivTcInferCoreWpBase2.trExprS_instantiateRev_fvars (bs := [(fid, .vlam D)])
    (by simp) (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact v2_noFVar_of_not_hasFVar fun hf => by
        have hlu := v2TrExprS_hasFVar_lookup_any htr fid hf
        simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
        cases h0 : vLCtxLookupFVar Δ.entries fid with
        | none => rw [h0] at hlu; exact hlu rfl
        | some _ =>
          obtain ⟨d, hd⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
          exact hFr (some fid, d) hd rfl)
    (by simp; exact hbvr) (by simpa [UnivTcInferCoreWpBase2.vLCtxAnonOfBinders,
      VLCtx.pushLam] using htr)
  simpa [UnivTcInferCoreWpBase2.vLCtxOfBinders, VLCtx.pushLam] using h1

private theorem bm_trCastB_inst1_fvar {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    {Δ : VLCtx} {fid : LkName} {D : VExpr} {e : LkExpr} {e' : VExpr}
    (hFr : vLCtxFreshFVar Δ fid)
    (hbvr : e.structLooseBVarRange ≤ 1)
    (htr : TrExprS env lkenv lps (Δ.pushLam none D) e e')
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam none D) e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam (some fid) D) (e.instantiatePure 0 [.fvar fid] false) e' := by
  rw [← bm_inst1_rev_eq]
  have h1 := UnivTcInferCastBWpBase.trExprCastB_instantiateRev_fvars (bs := [(fid, .vlam D)])
    (by simp) (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact v2_noFVar_of_not_hasFVar fun hf => by
        have hlu := v2TrExprS_hasFVar_lookup_any htr fid hf
        simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
        cases h0 : vLCtxLookupFVar Δ.entries fid with
        | none => rw [h0] at hlu; exact hlu rfl
        | some _ =>
          obtain ⟨d, hd⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
          exact hFr (some fid, d) hd rfl)
    (by simp; exact hbvr) (by simpa [UnivTcInferCoreWpBase2.vLCtxAnonOfBinders,
      VLCtx.pushLam] using hcb)
  simpa [UnivTcInferCoreWpBase2.vLCtxOfBinders, VLCtx.pushLam] using h1

public section

/-! ## 1. Pure `instantiatePure` & `.eqv` Algebra -/

theorem v2Bind_instPure_of_bvr_le {subst : List LkExpr} {rev : Bool} :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off →
      e.instantiatePure off subst rev = e := by
  intro e; induction e with
  | bvar i =>
    intro off hb; simp only [LkExpr.structLooseBVarRange] at hb
    unfold LkExpr.instantiatePure
    split
    · rfl
    · simp only [show i < off by omega, ↓reduceIte]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off _; unfold LkExpr.instantiatePure; split <;> rfl
  | app f a ihf iha =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [ihf hb.1, iha hb.2]
  | lam n d b bi ihd ihb =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [ihd hb.1, ihb (by omega)]
  | forallE n d b bi ihd ihb =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [ihd hb.1, ihb (by omega)]
  | letE n t v b nd iht ihv ihb =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [iht hb.1.1, ihv hb.1.2, ihb (by omega)]
  | mdata md c ih =>
    intro off hb; unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [ih hb]
  | proj n i c ih =>
    intro off hb; unfold LkExpr.instantiatePure; split
    · rfl
    · dsimp only; rw [ih hb]

theorem v2Bind_instRev_lam (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.lam nm d b bi).instantiatePure 0 subst true =
      .lam nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

theorem v2Bind_instRev_forallE (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.forallE nm d b bi).instantiatePure 0 subst true =
      .forallE nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

theorem v2Bind_instPure_snoc {subst : List LkExpr} {a : LkExpr}
    (hLcS : ∀ s ∈ subst, lkExprLC s) (hLcA : lkExprLC a) :
    ∀ {e : LkExpr} {off : Nat},
      (e.instantiatePure (off + 1) subst true).instantiatePure off [a] false =
      e.instantiatePure off (subst ++ [a]) true := by
  have hNeSA : (subst ++ [a]).isEmpty = false := by cases subst <;> rfl
  have hNilInst : ∀ (x : LkExpr) (k : Nat), x.instantiatePure k [] true = x := by
    intro x k; unfold LkExpr.instantiatePure; rfl
  intro e; induction e with
  | bvar i =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      by_cases hlt : i < off
      · simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, show i < off + 1 by omega, hlt]
      · by_cases heq : i = off
        · subst heq
          have hlt1 : i < i + 1 := Nat.lt_add_one i
          have hltL : i - i < (subst ++ [a]).length := by simp
          simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, hlt1, Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
            List.length_append, Nat.add_sub_cancel, Nat.sub_zero]
          have hget : (subst ++ [a]).getD subst.length (.bvar 0) = a := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]
            rfl
          have hget0 : [a].getD 0 (.bvar 0) = a := rfl
          rw [hget, hget0]
          have hliftA : a.liftLooseBVarsPure 0 i = a :=
            UnivTcInferCoreWpBase2.lkExpr_liftLooseBVarsPure_of_bvr_le (by simpa [lkExprLC] using
              hLcA)
          split <;> simp [hliftA]
        · by_cases hin : i - (off + 1) < subst.length
          · have hnl1 : ¬ (i < off + 1) := by omega
            have hin2 : i - off < (subst ++ [a]).length := by simp; omega
            simp only [LkExpr.instantiatePure, hSNe, hNeSA,
              ↓reduceIte, hlt, hnl1, hin, hin2]
            have hidx : subst.length - 1 - (i - (off + 1)) < subst.length := by omega
            have hidxEq : (subst ++ [a]).length - 1 - (i - off) = subst.length - 1 - (i - (off +
              1)) := by
              simp; omega
            have hg1 : subst.getD (subst.length - 1 - (i - (off + 1))) (.bvar 0) =
                subst[subst.length - 1 - (i - (off + 1))]'hidx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
            have hg2 : (subst ++ [a]).getD ((subst ++ [a]).length - 1 - (i - off)) (.bvar 0) =
                subst[subst.length - 1 - (i - (off + 1))]'hidx := by
              rw [hidxEq, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
                List.getElem?_eq_getElem hidx]; rfl
            rw [hg1, hg2]
            have hlcI := hLcS _ (List.getElem_mem hidx)
            have hlift : ∀ n0, (subst[subst.length - 1 - (i - (off +
              1))]'hidx).liftLooseBVarsPure 0 n0 =
                subst[subst.length - 1 - (i - (off + 1))]'hidx := fun n0 =>
              UnivTcInferCoreWpBase2.lkExpr_liftLooseBVarsPure_of_bvr_le (by simpa [lkExprLC] using
                hlcI)
            have hNoInst : (subst[subst.length - 1 - (i - (off +
              1))]'hidx).instantiatePure off [a] false =
                subst[subst.length - 1 - (i - (off + 1))]'hidx :=
              v2Bind_instPure_of_bvr_le (by simp [lkExprLC] at hlcI; omega)
            have hneOff1 : ¬ (off + 1 = 0) := Nat.succ_ne_zero off
            simp only [hneOff1, ↓reduceIte, hlift]
            by_cases h0 : off = 0
            · subst h0; simp [hNoInst]
            · simp [h0, hNoInst]
          · have hnl1 : ¬ (i < off + 1) := by omega
            have hSLen : 1 ≤ subst.length := by cases subst; exact absurd rfl hS0; simp
            have hLenSA : (subst ++ [a]).length = subst.length + 1 := by simp
            have hout2' : ¬ (i - off < subst.length + 1) := by omega
            have hnlS : ¬ (i - subst.length < off) := by omega
            have hout1 : ¬ (i - subst.length - off < 1) := by omega
            simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, hlt, hnl1, hin, hnlS, hout1, List.length_singleton, hLenSA, hout2']
            exact congrArg LkExpr.bvar (by omega)
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp [LkExpr.instantiatePure, hSNe, hNeSA]
  | app f g ihf ihg =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [ihf (off := off), ihg (off := off)]
  | lam n d b bi ihd ihb =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [ihd (off := off), ihb (off := off + 1)]
  | forallE n d b bi ihd ihb =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [ihd (off := off), ihb (off := off + 1)]
  | letE n t v b nd iht ihv ihb =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [iht (off := off), ihv (off := off), ihb (off := off + 1)]
  | mdata md c ih =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih (off := off)]
  | proj n i c ih =>
    intro off
    by_cases hS0 : subst = []
    · subst hS0; rw [hNilInst, List.nil_append, bm_inst1_rev_eq]
    · have hSNe : subst.isEmpty = false := by cases subst <;> simp_all
      simp only [LkExpr.instantiatePure, hSNe, hNeSA, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih (off := off)]

theorem v2Bind_eqv_instPure {subst : List LkExpr} {rev : Bool} :
    ∀ {e1 e2 : LkExpr} {off : Nat},
      lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
      (e1.instantiatePure off subst rev).eqv (e2.instantiatePure off subst rev) = true := by
  intro e1; induction e1 with
  | bvar i =>
    intro e2 off _ _ he; cases e2 with
    | bvar j =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 off _ _ he; cases e2 with
    | fvar _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 off _ _ he; cases e2 with
    | mvar _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 off _ _ he; cases e2 with
    | sort _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 off _ _ he; cases e2 with
    | const _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨rfl, rfl⟩; exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 off _ _ he; cases e2 with
    | lit _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app _ _ ihf iha =>
    intro e2 off h1 h2 he; cases e2 with
    | app _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      cases subst with
      | nil => simp [LkExpr.instantiatePure, LkExpr.eqv, LkExpr.eqWith, he.1, he.2]
      | cons _ _ =>
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true]
        exact ⟨ihf h1.1 h2.1 he.1, iha h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ _ _ _ ihd ihb =>
    intro e2 off h1 h2 he; cases e2 with
    | lam _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      cases subst with
      | nil => simp [LkExpr.instantiatePure, LkExpr.eqv, LkExpr.eqWith, he.1, he.2]
      | cons _ _ =>
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
        exact ⟨ihd h1.1 h2.1 he.1, ihb h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ _ _ _ ihd ihb =>
    intro e2 off h1 h2 he; cases e2 with
    | forallE _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      cases subst with
      | nil => simp [LkExpr.instantiatePure, LkExpr.eqv, LkExpr.eqWith, he.1, he.2]
      | cons _ _ =>
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
        exact ⟨ihd h1.1 h2.1 he.1, ihb h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ _ _ _ _ iht ihv ihb =>
    intro e2 off h1 h2 he; cases e2 with
    | letE _ _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at he
      cases subst with
      | nil =>
        simp only [LkExpr.instantiatePure, List.isEmpty_nil, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true]
        exact ⟨⟨⟨he.1.1.1, he.1.1.2⟩, he.1.2⟩, he.2⟩
      | cons _ _ =>
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true]
        exact ⟨⟨⟨he.1.1.1, iht h1.1.1 h2.1.1 he.1.1.2⟩, ihv h1.1.2 h2.1.2 he.1.2⟩,
          ihb h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ => intro _ _ h1 _ _; simp [lkExprNoMData] at h1
  | proj _ _ _ ih =>
    intro e2 off h1 h2 he; cases e2 with
    | proj _ _ _ =>
      simp only [lkExprNoMData] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨⟨rfl, rfl⟩, hc⟩
      cases subst with
      | nil => simp [LkExpr.instantiatePure, LkExpr.eqv, LkExpr.eqWith, hc]
      | cons _ _ =>
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          LkExpr.eqv, LkExpr.eqWith, beq_self_eq_true, Bool.true_and]
        exact ih h1 h2 hc
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

/-! ## 2. Single-Step `v2SemDefEqRel` Binder Combinators (`lc` & `fvar`) -/

private def bmLiftEntries1 : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, .vlam d) :: tl =>
    (o, .vlam (d.liftN 1 (UnivTcInferCoreWpBase.vlamCount tl))) :: bmLiftEntries1 tl
  | (o, .vlet ty val) :: tl =>
    (o, .vlet (ty.liftN 1 (UnivTcInferCoreWpBase.vlamCount tl))
      (val.liftN 1 (UnivTcInferCoreWpBase.vlamCount tl))) :: bmLiftEntries1 tl

private theorem bmLiftEntries1_none {es : List (Option LkName × VLocalDecl)}
    (h : ∀ p ∈ es, p.1 = none) : ∀ p ∈ bmLiftEntries1 es, p.1 = none := by
  induction es with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨o, d⟩
    have ho : o = none := h (o, d) List.mem_cons_self
    subst ho; intro p hp
    have htl : ∀ q ∈ tl, q.1 = none := fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases d with
    | vlam _ =>
      simp only [bmLiftEntries1, List.mem_cons] at hp
      exact hp.elim (fun h => h ▸ rfl) (ih htl p)
    | vlet _ _ =>
      simp only [bmLiftEntries1, List.mem_cons] at hp
      exact hp.elim (fun h => h ▸ rfl) (ih htl p)

private theorem bmLiftEntries1_vlam (es : List (Option LkName × VLocalDecl)) :
    UnivTcInferCoreWpBase.vlamCount (bmLiftEntries1 es) = UnivTcInferCoreWpBase.vlamCount es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩; cases d <;>
      simp [bmLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] at ih ⊢ <;> omega

private theorem bmCtxLift_pushLam_none (d' : VExpr) (es0 esMid : List (Option LkName × VLocalDecl))
  :
    CtxLift (UnivTcInferCoreWpBase.vlamCount esMid) 1
      (vLCtxToVCtx (esMid ++ es0))
      (vLCtxToVCtx (bmLiftEntries1 esMid ++ (none, .vlam d') :: es0)) := by
  induction esMid with
  | nil =>
    simp only [bmLiftEntries1, List.nil_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx,
      List.length_nil]
    exact CtxLift.zero (Δ := [d']) rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [bmLiftEntries1, List.cons_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx,
        List.length_cons]
      exact CtxLift.succ ih
    | vlet _ _ =>
      simp only [bmLiftEntries1, List.cons_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
      exact ih

private theorem bm_trCastB_pushLam_none_of_lc {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {Δ : VLCtx} {d' : VExpr} {e : LkExpr} {e' : VExpr} (hlc : lkExprLC e)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam none d') e (e'.liftN 1 0) := by
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none) → x.structLooseBVarRange ≤ esMid.length →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esMid ++ Δ.entries⟩ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨bmLiftEntries1 esMid ++ (none, .vlam d') :: Δ.entries⟩ x
        (x'.liftN 1 (UnivTcInferCoreWpBase.vlamCount esMid)) := by
    intro esMid x x' hMid hBvr hcb0
    generalize hΔeq : (⟨esMid ++ Δ.entries⟩ : VLCtx) = Δ0 at hcb0
    induction hcb0 generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ Δ.entries) j = some r →
          vLCtxLookupBVar (bmLiftEntries1 xs ++ (none, .vlam d') :: Δ.entries) j =
            some (r.liftN 1 (UnivTcInferCoreWpBase.vlamCount xs)) := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
              simp [bmLiftEntries1, vLCtxLookupBVar, VExpr.liftN,
                UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              cases h0 : vLCtxLookupBVar (tl ++ Δ.entries) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                have hrec := ih j' r0 (by simp at hj; omega) h0
                simp only [bmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                  UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons] at hrec ⊢
                rw [hrec, Option.map_some, Option.some.injEq]
                exact (VExpr.liftN_liftN_comm r0 1 1 0 (vLCtxToVCtx tl).length (Nat.zero_le _)).symm
          | vlet _ _ =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
              simp [bmLiftEntries1, vLCtxLookupBVar, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              simpa [bmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
                ih j' r (by simp at hj; omega) h
      exact .bvar (go esMid i _ (by omega) hlu)
    | @fvar _ id _ hlu =>
      subst hΔeq
      rw [VLCtx.lookupFVar,
        UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid] at hlu
      cases h0 : vLCtxLookupFVar Δ.entries id with
      | none => rw [h0] at hlu; cases hlu
      | some r0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        apply TrExprCastB.fvar
        rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix _ _
          (bmLiftEntries1_none hMid)]
        simp only [vLCtxLookupFVar, h0, Option.map_some, Option.some.injEq, bmLiftEntries1_vlam]
        rw [VExpr.liftN_liftN_same,
          VExpr.liftN_liftN_add r0 _ 1 0 (UnivTcInferCoreWpBase.vlamCount esMid)
            (Nat.zero_le _) (Nat.le_add_left _ _), Nat.add_comm]
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .app (ihf hMid hBvr.1 hΔeq) (iha hMid hBvr.2 hΔeq)
    | lam _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .lam (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .forallE (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | letE _ _ hu hty hval _ iht ihv ihb =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      have hl := bmCtxLift_pushLam_none d' Δ.entries esMid
      exact .letE (iht hMid hBvr.1.1 rfl) (ihv hMid hBvr.1.2 rfl) hu
        (hty.liftN hcl (fun h => False.elim h) hl)
        (hval.liftN hcl (fun h => False.elim h) hl)
        (ihb (esMid := (none, .vlet _ _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) rfl)
    | @lit _ l =>
      have hClLit : (Spec.trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact (Spec.trNatLit_wf 0 0 n).2
        | strVal bs => exact (Spec.trStrLit_wf 0 0 bs).2
      rw [VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hClLit)]; exact .lit
    | mdata _ ih => exact .mdata (ih hMid hBvr hΔeq)
    | proj _ _ hPr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)
  simpa [VLCtx.pushLam, bmLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
    hAux (esMid := []) (fun _ h => nomatch h) (by simpa [lkExprLC] using hlc)
      (by cases Δ; exact hcb)

private theorem bm_ctxCompat_pushLam_none {bud env lkenv lps v fvSt Δ D'}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ) :
    v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLam none D') := by
  have hcoh := UnivV2Tc4Part2Lctx2.v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps :=
    lps) (v := v) hLkNi
  have hL := CtxLift.zero (Δ := [D']) (Γ := Δ.toVCtx) rfl
  refine ⟨fun id d e0 hd hlu => ?_, fun id d e0 hd hlu => ?_⟩
  · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    cases h0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [h0] at hlu; cases hlu
    | some ep =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have hc := hcp.1 id d ep hd (by simp [VLCtx.lookupFVar, h0])
      cases d with
      | cdecl _ =>
        obtain ⟨hlc0, _, ty', u0, htr0, he0, hu0Le, hS0⟩ := hc
        exact ⟨hlc0, hcoh _ _, ty'.liftN 1 0, u0,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc hcl hlc0 (fun _ h => by cases h) htr0,
          he0.liftN hcl (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
            hS0.liftN hcl (fun h => h.elim) hL⟩
      | ldecl _ _ =>
        obtain ⟨h1, h2, _, _, ty', val', u0, htrT, htrV, he0, hu0Le, hS0, hEq0⟩ := hc
        exact ⟨h1, h2, hcoh _ _, hcoh _ _, ty'.liftN 1 0, val'.liftN 1 0, u0,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc hcl h1 (fun _ h => by cases h) htrT,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc hcl h2 (fun _ h => by cases h) htrV,
          he0.liftN hcl (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
            hS0.liftN hcl (fun h => h.elim) hL,
          hEq0.liftN hcl (fun h => h.elim) hL⟩
  · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    cases h0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [h0] at hlu; cases hlu
    | some ep =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have hc1 := hcp.1 id d ep hd (by simp [VLCtx.lookupFVar, h0])
      have hc2 := hcp.2 id d ep hd (by simp [VLCtx.lookupFVar, h0])
      cases d with
      | cdecl tyE =>
        obtain ⟨hlc0, _, ty0', _, htr0, _, _, _⟩ := hc1
        intro ty' htr'
        have hEq1 : ty' = ty0'.liftN 1 0 :=
          v2TrExprS_det_of_nonInd hLkNi htr' (bm_trExprS_pushLam_none_lc hcl hlc0 htr0)
        subst hEq1
        exact bm_trCastB_pushLam_none_of_lc hcl hLkNi hlc0 (hc2 ty0' htr0)
      | ldecl tyE valE =>
        obtain ⟨h1, h2, _, _, ty0', val0', _, htr1, htr2, _, _, _, _⟩ := hc1
        refine ⟨fun ty' htr' => ?_, fun val' htr' => ?_⟩
        · have hEq1 : ty' = ty0'.liftN 1 0 :=
            v2TrExprS_det_of_nonInd hLkNi htr' (bm_trExprS_pushLam_none_lc hcl h1 htr1)
          subst hEq1; exact bm_trCastB_pushLam_none_of_lc hcl hLkNi h1 (hc2.1 ty0' htr1)
        · have hEq2 : val' = val0'.liftN 1 0 :=
            v2TrExprS_det_of_nonInd hLkNi htr' (bm_trExprS_pushLam_none_lc hcl h2 htr2)
          subst hEq2; exact bm_trCastB_pushLam_none_of_lc hcl hLkNi h2 (hc2.2 val0' htr2)

/-- Context-conversion on `TrExprCastB` for any `tcNoLitProjMData`-clean expression when replacing
the top `.vlam` domain `D2` by a def-eq `D1` (`D1 ≡ D2 : Sort u`). -/
theorem v2TrCastB_ctx_conv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {o : Option LkName}
    {D1 D2 : VExpr} {u : VLevel}
    (hu : u.eval v ≤ 8)
    (hD : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx D1 D2 (.sort u))
    {e : LkExpr} {e' : VExpr} (hNo : tcNoLitProjMData e = true)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v (Δ.pushLam o D2) e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v (Δ.pushLam o D1) e e' := by
  have hAux : ∀ {esPre : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      tcNoLitProjMData x = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esPre ++ (o, .vlam D2) :: Δ.entries⟩ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esPre ++ (o, .vlam D1) :: Δ.entries⟩ x x' := by
    intro esPre x x' hNoX hcb0
    generalize hΔ : (⟨esPre ++ (o, .vlam D2) :: Δ.entries⟩ : VLCtx) = Δ0 at hcb0
    induction hcb0 generalizing esPre with
    | @bvar _ i _ hlu =>
      subst hΔ
      have goB : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat),
          vLCtxLookupBVar (xs ++ (o, .vlam D2) :: Δ.entries) j =
          vLCtxLookupBVar (xs ++ (o, .vlam D1) :: Δ.entries) j := by
        intro xs; induction xs with
        | nil => intro j; cases j <;> rfl
        | cons hd tl ih =>
          intro j; rcases hd with ⟨_, d⟩; cases d <;> cases j <;>
            simp [List.cons_append, vLCtxLookupBVar, ih]
      exact .bvar (by simpa [VLCtx.lookupBVar, goB esPre i] using hlu)
    | @fvar _ id _ hlu =>
      subst hΔ
      have goF : ∀ (xs : List (Option LkName × VLocalDecl)),
          vLCtxLookupFVar (xs ++ (o, .vlam D2) :: Δ.entries) id =
          vLCtxLookupFVar (xs ++ (o, .vlam D1) :: Δ.entries) id := by
        intro xs; induction xs with
        | nil => cases o <;> simp [vLCtxLookupFVar]
        | cons hd tl ih =>
          rcases hd with ⟨o', d⟩; cases o' <;> cases d <;>
            simp [List.cons_append, vLCtxLookupFVar, ih]
      exact .fvar (by simpa [VLCtx.lookupFVar, goF esPre] using hlu)
    | sort hu0 => exact .sort hu0
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      exact .app (ihf hNoX.1 hΔ) (iha hNoX.2 hΔ)
    | lam _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      exact .lam (ihd hNoX.1 hΔ) (ihb (esPre := (none, .vlam _) :: esPre) hNoX.2
        (by rw [← hΔ]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      exact .forallE (ihd hNoX.1 hΔ) (ihb (esPre := (none, .vlam _) :: esPre) hNoX.2
        (by rw [← hΔ]; rfl))
    | letE _ _ hu0 hty hval _ iht ihv ihb =>
      subst hΔ; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      have hvc2 : (⟨esPre ++ (o, .vlam D2) :: Δ.entries⟩ : VLCtx).toVCtx =
          vLCtxToVCtx esPre ++ D2 :: Δ.toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      have hvc1 : (⟨esPre ++ (o, .vlam D1) :: Δ.entries⟩ : VLCtx).toVCtx =
          vLCtxToVCtx esPre ++ D1 :: Δ.toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .letE (iht hNoX.1.1 rfl) (ihv hNoX.1.2 rfl) hu0
        (hvc1 ▸ IsDefEqCastB.ctx_conv (pre := vLCtxToVCtx esPre) hu (.symm hD) (hvc2 ▸ hty))
        (hvc1 ▸ IsDefEqCastB.ctx_conv (pre := vLCtxToVCtx esPre) hu (.symm hD) (hvc2 ▸ hval))
        (ihb (esPre := (none, .vlet _ _) :: esPre) hNoX.2 rfl)
    | lit | mdata _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNoX
  exact hAux (esPre := []) hNo hcb

theorem v2SemDefEqRel_lam_step_lc {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {tn sn : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hNoSB : tcNoLitProjMData sb = true)
    (hDom : v2SemDefEqRel bud env lkenv lps v fvSt td sd)
    (hBody : v2SemDefEqRel bud env lkenv lps v fvSt tb sb) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.lam tn td tb tbi) (.lam sn sd sb sbi) := by
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  cases ht with | @lam _ _ _ _ _ D1 b1 htrD1 htrB1 =>
  cases hs with | @lam _ _ _ _ _ D2 b2 htrD2 htrB2 =>
  cases hcbT with | lam hcbD1 hcbB1 =>
  cases hcbS with | lam hcbD2 hcbB2 =>
  have hcpD : (lkExprNoFVar td = false ∨ lkExprNoFVar sd = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcp (by
    rcases h with h1 | h2
    · exact Or.inl (by simp [lkExprNoFVar, h1])
    · exact Or.inr (by simp [lkExprNoFVar, h2]))
  have hcpB : (lkExprNoFVar tb = false ∨ lkExprNoFVar sb = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLam none D1) := fun h =>
    bm_ctxCompat_pushLam_none hcl hLkNi (hcp (by
      rcases h with h1 | h2
      · exact Or.inl (by simp [lkExprNoFVar, h1])
      · exact Or.inr (by simp [lkExprNoFVar, h2])))
  obtain ⟨u1, B1, _, hu1Le, hD1S, hb1B1, _⟩ := v2Tc4_lam_inv G hvPos hwf hT
  obtain ⟨u2, B2, _, hu2Le, hD2S, hb2B2, _⟩ := v2Tc4_lam_inv G hvPos hwf hS
  have hD12 := (hDom.2 Δ D1 D2 hwf hcpD htrD1 htrD2 hcbD1 hcbD2 (.sort u1) (.sort u2) hD1S hD2S).1
  have hwf1 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v (Δ.pushLam none D1).toVCtx :=
    .cons hwf hu1Le hD1S
  have hb2In1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v (D1 :: Δ.toVCtx) b2 B2 :=
    IsDefEqCastB.ctx_conv (pre := []) hu1Le (.symm hD12) hb2B2
  have hcbB2In1 := v2TrCastB_ctx_conv hu1Le hD12 hNoSB hcbB2
  have htrB2In1 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf1 hcbB2In1 hb2In1
  have hb12 := (hBody.2 (Δ.pushLam none D1) b1 b2 hwf1 hcpB htrB1 htrB2In1 hcbB1 hcbB2In1
    B1 B2 hb1B1 hb2In1).1
  exact v2SemDefEqRel_of_anyType (.lamDF hu1Le hD12 hb12) hT hS

theorem v2SemDefEqRel_forallE_step_lc {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {tn sn : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hNoSB : tcNoLitProjMData sb = true)
    (hDom : v2SemDefEqRel bud env lkenv lps v fvSt td sd)
    (hBody : v2SemDefEqRel bud env lkenv lps v fvSt tb sb) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.forallE tn td tb tbi) (.forallE sn sd sb sbi) := by
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  cases ht with | @forallE _ _ _ _ _ D1 B1 htrD1 htrB1 =>
  cases hs with | @forallE _ _ _ _ _ D2 B2 htrD2 htrB2 =>
  cases hcbT with | forallE hcbD1 hcbB1 =>
  cases hcbS with | forallE hcbD2 hcbB2 =>
  have hcpD : (lkExprNoFVar td = false ∨ lkExprNoFVar sd = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcp (by
    rcases h with h1 | h2
    · exact Or.inl (by simp [lkExprNoFVar, h1])
    · exact Or.inr (by simp [lkExprNoFVar, h2]))
  have hcpB : (lkExprNoFVar tb = false ∨ lkExprNoFVar sb = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLam none D1) := fun h =>
    bm_ctxCompat_pushLam_none hcl hLkNi (hcp (by
      rcases h with h1 | h2
      · exact Or.inl (by simp [lkExprNoFVar, h1])
      · exact Or.inr (by simp [lkExprNoFVar, h2])))
  obtain ⟨uD1, huD1, hD1S⟩ := hmE.metaCast.pi_inv hT
  obtain ⟨uB1, huB1, hB1S⟩ := hmE.metaCast.pi_inv_cod hT
  obtain ⟨uD2, huD2, hD2S⟩ := hmE.metaCast.pi_inv hS
  obtain ⟨uB2, huB2, hB2S⟩ := hmE.metaCast.pi_inv_cod hS
  have hD12 := (hDom.2 Δ D1 D2 hwf hcpD htrD1 htrD2 hcbD1 hcbD2 (.sort uD1) (.sort uD2) hD1S hD2S).1
  have hwf1 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v (Δ.pushLam none D1).toVCtx :=
    .cons hwf huD1 hD1S
  have hB2In1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v (D1 :: Δ.toVCtx) B2 (.sort uB2) :=
    IsDefEqCastB.ctx_conv (pre := []) huD1 (.symm hD12) hB2S
  have hcbB2In1 := v2TrCastB_ctx_conv huD1 hD12 hNoSB hcbB2
  have htrB2In1 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf1 hcbB2In1 hB2In1
  have hB12 := (hBody.2 (Δ.pushLam none D1) B1 B2 hwf1 hcpB htrB1 htrB2In1 hcbB1 hcbB2In1
    (.sort uB1) (.sort uB2) hB1S hB2In1).1
  exact v2SemDefEqRel_of_anyType (.forallEDF huD1 huB1 hD12 hB12) hT hS

private theorem bm_ctxCompat_pushLam_some_eq {bud env lkenv lps v fvSt Δ fid sd D2 u2}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hFvFid : fvSt fid = some (.cdecl sd)) (hFr : vLCtxFreshFVar Δ fid)
    (hlcSD : lkExprLC sd) (_hNoSD : tcNoLitProjMData sd = true)
    (htrD2 : TrExprS env lkenv lps Δ sd D2)
    (hcbD2 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sd D2)
    (hu2 : u2.eval v ≤ 8)
    (hD2S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx D2 (.sort u2)) :
    v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLam (some fid) D2) :=
  v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hcp hFvFid hlcSD hFr htrD2 hcbD2 hu2 hD2S

theorem v2SemDefEqRel_lam_step_fvar {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {tn sn fid : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hNoT : tcNoLitProjMData (.lam tn td tb tbi) = true)
    (hNoS : tcNoLitProjMData (.lam sn sd sb sbi) = true)
    (hBvrTB : tb.structLooseBVarRange ≤ 1) (hBvrSB : sb.structLooseBVarRange ≤ 1)
    (hlcSD : lkExprLC sd)
    (hFvFid : fvSt fid = some (.cdecl sd))
    (hSupp : (lkExprNoFVar (.lam tn td tb tbi) = false ∨ lkExprNoFVar (.lam sn sd sb sbi) = false) →
      ∃ S : LkName → Prop, v2FVarSuppClosed fvSt S ∧
        (∀ id, (v2LkExprHasFVar id (.lam tn td tb tbi) ∨ v2LkExprHasFVar id (.lam sn sd sb sbi)) →
          S id) ∧
        ¬ S fid)
    (hDom : v2SemDefEqRel bud env lkenv lps v fvSt td sd)
    (hBody : v2SemDefEqRel bud env lkenv lps v fvSt
      (tb.instantiatePure 0 [.fvar fid] false) (sb.instantiatePure 0 [.fvar fid] false)) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.lam tn td tb tbi) (.lam sn sd sb sbi) := by
  have hNoTP := hNoT; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoTP
  have hNoSP := hNoS; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoSP
  have hBase : ∀ (Δ : VLCtx) (t' s' At As : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
      vLCtxFreshFVar Δ fid →
      TrExprS env lkenv lps Δ (.lam tn td tb tbi) t' →
      TrExprS env lkenv lps Δ (.lam sn sd sb sbi) s' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.lam tn td tb tbi) t' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.lam sn sd sb sbi) s' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' At →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx s' As →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx t' s' At ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx t' s' As := by
    intro Δ t' s' At As hwf hcp hFr ht hs hcbT hcbS hT hS
    cases ht with | @lam _ _ _ _ _ D1 b1 htrD1 htrB1 =>
    cases hs with | @lam _ _ _ _ _ D2 b2 htrD2 htrB2 =>
    cases hcbT with | lam hcbD1 hcbB1 =>
    cases hcbS with | lam hcbD2 hcbB2 =>
    obtain ⟨u1, B1, _, hu1Le, hD1S, hb1B1, _⟩ := v2Tc4_lam_inv G hvPos hwf hT
    obtain ⟨u2, B2, _, hu2Le, hD2S, hb2B2, _⟩ := v2Tc4_lam_inv G hvPos hwf hS
    have hD12 := (hDom.2 Δ D1 D2 hwf (fun _ => hcp) htrD1 htrD2 hcbD1 hcbD2 (.sort u1) (.sort u2)
      hD1S hD2S).2
    have hwf2 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (Δ.pushLam (some fid) D2).toVCtx :=
      .cons hwf hu2Le hD2S
    have hwf2N : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (Δ.pushLam none D2).toVCtx :=
      .cons hwf hu2Le hD2S
    have hb1In2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (D2 :: Δ.toVCtx) b1 B1 :=
      IsDefEqCastB.ctx_conv (pre := []) hu2Le hD12 hb1B1
    have hcbB1In2 := v2TrCastB_ctx_conv hu2Le (.symm hD12) hNoTP.2 hcbB1
    have htrB1In2 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf2N hcbB1In2 hb1In2
    have htrTB := bm_trExprS_inst1_fvar hFr hBvrTB htrB1In2
    have htrSB := bm_trExprS_inst1_fvar hFr hBvrSB htrB2
    have hcbTB := bm_trCastB_inst1_fvar hFr hBvrTB htrB1In2 hcbB1In2
    have hcbSB := bm_trCastB_inst1_fvar hFr hBvrSB htrB2 hcbB2
    have hcp2 := bm_ctxCompat_pushLam_some_eq hcl hLkNi hcp hFvFid hFr hlcSD hNoSP.1
      htrD2 hcbD2 hu2Le hD2S
    have hb12In2 := (hBody.2 (Δ.pushLam (some fid) D2) b1 b2 hwf2 (fun _ => hcp2)
      htrTB htrSB hcbTB hcbSB B1 B2 hb1In2 hb2B2).1
    have hD12_1 := (hDom.2 Δ D1 D2 hwf (fun _ => hcp) htrD1 htrD2 hcbD1 hcbD2 (.sort u1) (.sort u2)
      hD1S hD2S).1
    have hb12In1 : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (D1 :: Δ.toVCtx) b1 b2 B1 :=
      IsDefEqCastB.ctx_conv (pre := []) hu1Le (.symm hD12_1) hb12In2
    exact v2SemDefEqRel_of_anyType (.lamDF hu1Le hD12_1 hb12In1) hT hS
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  by_cases hnf : lkExprNoFVar (.lam tn td tb tbi) = false ∨ lkExprNoFVar (.lam sn sd sb sbi) = false
  · obtain ⟨S, hclS, hInS, hNotFid⟩ := hSupp hnf
    let Δk := v2VLCtxKeepSupp S Δ
    have hvc : Δk.toVCtx = Δ.toVCtx := v2VLCtxKeepSupp_toVCtx S Δ
    have hFrK : vLCtxFreshFVar Δk fid := v2VLCtxKeepSupp_fresh S Δ hNotFid
    have hcpK := v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp hnf)
    have htrTK := (v2VLCtxKeepSupp_trExprS_iff (fun id hid => hInS id (Or.inl hid))).mpr ht
    have htrSK := (v2VLCtxKeepSupp_trExprS_iff (fun id hid => hInS id (Or.inr hid))).mpr hs
    have hcbTK := (v2VLCtxKeepSupp_trCastB_iff (fun id hid => hInS id (Or.inl hid))).mpr hcbT
    have hcbSK := (v2VLCtxKeepSupp_trCastB_iff (fun id hid => hInS id (Or.inr hid))).mpr hcbS
    simpa [hvc] using hBase Δk t' s' At As (hvc ▸ hwf) hcpK hFrK
      htrTK htrSK hcbTK hcbSK (hvc ▸ hT) (hvc ▸ hS)
  · have hnfT : lkExprNoFVar (.lam tn td tb tbi) = true := by
      cases h : lkExprNoFVar (.lam tn td tb tbi) <;> simp_all
    have hnfS : lkExprNoFVar (.lam sn sd sb sbi) = true := by
      cases h : lkExprNoFVar (.lam sn sd sb sbi) <;> simp_all
    let Δa := v2VLCtxAnon Δ
    have hvc : Δa.toVCtx = Δ.toVCtx := v2VLCtxAnon_toVCtx Δ
    have hFrA : vLCtxFreshFVar Δa fid := fun entry hm => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp
    have htrTA := (v2TrExprS_noFVar_anon_iff hNoT hnfT).mpr ht
    have htrSA := (v2TrExprS_noFVar_anon_iff hNoS hnfS).mpr hs
    have hcbTA := (v2TrCastB_noFVar_anon_iff hNoT hnfT).mpr hcbT
    have hcbSA := (v2TrCastB_noFVar_anon_iff hNoS hnfS).mpr hcbS
    simpa [hvc] using hBase Δa t' s' At As (hvc ▸ hwf) (v2CtxCompatCastB_anon Δ) hFrA
      htrTA htrSA hcbTA hcbSA (hvc ▸ hT) (hvc ▸ hS)

theorem v2SemDefEqRel_forallE_step_fvar {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {tn sn fid : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hNoT : tcNoLitProjMData (.forallE tn td tb tbi) = true)
    (hNoS : tcNoLitProjMData (.forallE sn sd sb sbi) = true)
    (hBvrTB : tb.structLooseBVarRange ≤ 1) (hBvrSB : sb.structLooseBVarRange ≤ 1)
    (hlcSD : lkExprLC sd)
    (hFvFid : fvSt fid = some (.cdecl sd))
    (hSupp : (lkExprNoFVar (.forallE tn td tb tbi) = false ∨
      lkExprNoFVar (.forallE sn sd sb sbi) = false) →
      ∃ S : LkName → Prop, v2FVarSuppClosed fvSt S ∧
        (∀ id, (v2LkExprHasFVar id (.forallE tn td tb tbi) ∨
          v2LkExprHasFVar id (.forallE sn sd sb sbi)) → S id) ∧
        ¬ S fid)
    (hDom : v2SemDefEqRel bud env lkenv lps v fvSt td sd)
    (hBody : v2SemDefEqRel bud env lkenv lps v fvSt
      (tb.instantiatePure 0 [.fvar fid] false) (sb.instantiatePure 0 [.fvar fid] false)) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.forallE tn td tb tbi) (.forallE sn sd sb sbi) := by
  have hNoTP := hNoT; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoTP
  have hNoSP := hNoS; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoSP
  have hBase : ∀ (Δ : VLCtx) (t' s' At As : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
      vLCtxFreshFVar Δ fid →
      TrExprS env lkenv lps Δ (.forallE tn td tb tbi) t' →
      TrExprS env lkenv lps Δ (.forallE sn sd sb sbi) s' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.forallE tn td tb tbi) t' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.forallE sn sd sb sbi) s' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' At →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx s' As →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx t' s' At ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx t' s' As := by
    intro Δ t' s' At As hwf hcp hFr ht hs hcbT hcbS hT hS
    cases ht with | @forallE _ _ _ _ _ D1 B1 htrD1 htrB1 =>
    cases hs with | @forallE _ _ _ _ _ D2 B2 htrD2 htrB2 =>
    cases hcbT with | forallE hcbD1 hcbB1 =>
    cases hcbS with | forallE hcbD2 hcbB2 =>
    obtain ⟨uD1, huD1, hD1S⟩ := hmE.metaCast.pi_inv hT
    obtain ⟨uB1, huB1, hB1S⟩ := hmE.metaCast.pi_inv_cod hT
    obtain ⟨uD2, huD2, hD2S⟩ := hmE.metaCast.pi_inv hS
    obtain ⟨uB2, huB2, hB2S⟩ := hmE.metaCast.pi_inv_cod hS
    have hD12 := (hDom.2 Δ D1 D2 hwf (fun _ => hcp) htrD1 htrD2 hcbD1 hcbD2 (.sort uD1) (.sort uD2)
      hD1S hD2S).2
    have hwf2 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (Δ.pushLam (some fid) D2).toVCtx :=
      .cons hwf huD2 hD2S
    have hwf2N : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (Δ.pushLam none D2).toVCtx :=
      .cons hwf huD2 hD2S
    have hB1In2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (D2 :: Δ.toVCtx) B1 (.sort uB1) :=
      IsDefEqCastB.ctx_conv (pre := []) huD2 hD12 hB1S
    have hcbB1In2 := v2TrCastB_ctx_conv huD2 (.symm hD12) hNoTP.2 hcbB1
    have htrB1In2 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf2N hcbB1In2 hB1In2
    have htrTB := bm_trExprS_inst1_fvar hFr hBvrTB htrB1In2
    have htrSB := bm_trExprS_inst1_fvar hFr hBvrSB htrB2
    have hcbTB := bm_trCastB_inst1_fvar hFr hBvrTB htrB1In2 hcbB1In2
    have hcbSB := bm_trCastB_inst1_fvar hFr hBvrSB htrB2 hcbB2
    have hcp2 := bm_ctxCompat_pushLam_some_eq hcl hLkNi hcp hFvFid hFr hlcSD hNoSP.1
      htrD2 hcbD2 huD2 hD2S
    have hB12In2 := (hBody.2 (Δ.pushLam (some fid) D2) B1 B2 hwf2 (fun _ => hcp2)
      htrTB htrSB hcbTB hcbSB (.sort uB1) (.sort uB2) hB1In2 hB2S).1
    have hD12_1 := (hDom.2 Δ D1 D2 hwf (fun _ => hcp) htrD1 htrD2 hcbD1 hcbD2 (.sort uD1) (.sort
      uD2) hD1S hD2S).1
    have hB12In1 : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v (D1 :: Δ.toVCtx) B1 B2 (.sort uB1) :=
      IsDefEqCastB.ctx_conv (pre := []) huD1 (.symm hD12_1) hB12In2
    exact v2SemDefEqRel_of_anyType (.forallEDF huD1 huB1 hD12_1 hB12In1) hT hS
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  by_cases hnf : lkExprNoFVar (.forallE tn td tb tbi) = false ∨
    lkExprNoFVar (.forallE sn sd sb sbi) = false
  · obtain ⟨S, hclS, hInS, hNotFid⟩ := hSupp hnf
    let Δk := v2VLCtxKeepSupp S Δ
    have hvc : Δk.toVCtx = Δ.toVCtx := v2VLCtxKeepSupp_toVCtx S Δ
    have hFrK : vLCtxFreshFVar Δk fid := v2VLCtxKeepSupp_fresh S Δ hNotFid
    have hcpK := v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp hnf)
    have htrTK := (v2VLCtxKeepSupp_trExprS_iff (fun id hid => hInS id (Or.inl hid))).mpr ht
    have htrSK := (v2VLCtxKeepSupp_trExprS_iff (fun id hid => hInS id (Or.inr hid))).mpr hs
    have hcbTK := (v2VLCtxKeepSupp_trCastB_iff (fun id hid => hInS id (Or.inl hid))).mpr hcbT
    have hcbSK := (v2VLCtxKeepSupp_trCastB_iff (fun id hid => hInS id (Or.inr hid))).mpr hcbS
    simpa [hvc] using hBase Δk t' s' At As (hvc ▸ hwf) hcpK hFrK
      htrTK htrSK hcbTK hcbSK (hvc ▸ hT) (hvc ▸ hS)
  · have hnfT : lkExprNoFVar (.forallE tn td tb tbi) = true := by
      cases h : lkExprNoFVar (.forallE tn td tb tbi) <;> simp_all
    have hnfS : lkExprNoFVar (.forallE sn sd sb sbi) = true := by
      cases h : lkExprNoFVar (.forallE sn sd sb sbi) <;> simp_all
    let Δa := v2VLCtxAnon Δ
    have hvc : Δa.toVCtx = Δ.toVCtx := v2VLCtxAnon_toVCtx Δ
    have hFrA : vLCtxFreshFVar Δa fid := fun entry hm => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp
    have htrTA := (v2TrExprS_noFVar_anon_iff hNoT hnfT).mpr ht
    have htrSA := (v2TrExprS_noFVar_anon_iff hNoS hnfS).mpr hs
    have hcbTA := (v2TrCastB_noFVar_anon_iff hNoT hnfT).mpr hcbT
    have hcbSA := (v2TrCastB_noFVar_anon_iff hNoS hnfS).mpr hcbS
    simpa [hvc] using hBase Δa t' s' At As (hvc ▸ hwf) (v2CtxCompatCastB_anon Δ) hFrA
      htrTA htrSA hcbTA hcbSA (hvc ▸ hT) (hvc ▸ hS)

/-! ## 3. `v2DefEqPre` Step Combinators for `lean__tc_is_def_eq_binding` -/

/-- Extract domain `v2DefEqPre` + `D2 : Sort u2` from a `.lam` or `.forallE` pair. -/
theorem v2DefEqPre_bind_dom {bud env lkenv lps v Δ}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    {isLam : Bool} {tn sn : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hPre : v2DefEqPre bud env lkenv lps v Δ
      (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
      (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi)) :
    v2DefEqPre bud env lkenv lps v Δ td sd ∧
    ∃ D2 u2, TrExprS env lkenv lps Δ sd D2 ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sd D2 ∧
      u2.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx D2 (.sort u2) := by
  cases isLam with
  | true =>
    simp only [↓reduceIte] at hPre
    rcases hPre with ⟨t', s', _, _, _, _, ht, hs, hcbT, hcbS, hT, hS, _, _, _, _⟩ |
      ⟨t', _, _, _, ht, _, _, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · cases ht with | lam htrD1 _ =>
      cases hs with | lam htrD2 _ =>
      cases hcbT with | lam hcbD1 _ =>
      cases hcbS with | lam hcbD2 _ =>
      obtain ⟨u1, _, _, _, hD1S, _, _⟩ := v2Tc4_lam_inv G hvPos hwf hT
      obtain ⟨u2, _, _, hu2, hD2S, _, _⟩ := v2Tc4_lam_inv G hvPos hwf hS
      exact ⟨Or.inr (Or.inl ⟨_, _, u1, u2, htrD1, htrD2, hcbD1, hcbD2, hD1S, hD2S⟩),
        ⟨_, u2, htrD2, hcbD2, hu2, hD2S⟩⟩
    · cases ht with | lam _ _ => exact False.elim (v2Sem_lam_not_sort G hvPos hwf hT)
    · cases h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPre
    have hOf : ∀ {t' s' At As},
        TrExprS env lkenv lps Δ (.forallE tn td tb tbi) t' →
        TrExprS env lkenv lps Δ (.forallE sn sd sb sbi) s' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE tn td tb tbi) t' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE sn sd sb sbi) s' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx t' At →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx s' As →
        v2DefEqPre bud env lkenv lps v Δ td sd ∧
        ∃ D2 u2, TrExprS env lkenv lps Δ sd D2 ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sd D2 ∧
          u2.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx D2 (.sort u2) := by
      intro t' s' At As ht hs hcbT hcbS hT hS
      cases ht with | forallE htrD1 _ =>
      cases hs with | forallE htrD2 _ =>
      cases hcbT with | forallE hcbD1 _ =>
      cases hcbS with | forallE hcbD2 _ =>
      obtain ⟨u1, _, hD1S⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨u2, hu2, hD2S⟩ := hmE.metaCast.pi_inv hS
      exact ⟨Or.inr (Or.inl ⟨_, _, u1, u2, htrD1, htrD2, hcbD1, hcbD2, hD1S, hD2S⟩),
        ⟨_, u2, htrD2, hcbD2, hu2, hD2S⟩⟩
    rcases hPre with ⟨_, _, _, _, _, _, ht, hs, hcbT, hcbS, hT, hS, _, _, _, _⟩ |
      ⟨_, _, _, _, ht, hs, hcbT, hcbS, hT, hS⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · exact hOf ht hs hcbT hcbS hT hS
    · exact hOf ht hs hcbT hcbS hT hS
    · cases h1

/-- Advance `v2DefEqPre` into the bodies `(tb[fid], sb[fid])` in `Δ.pushLam (some fid) D2`! -/
theorem v2DefEqPre_bind_body_fvar {bud env lkenv lps v fvSt Δ}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    {isLam : Bool} {tn sn fid : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo} {D2 : VExpr}
    (hFr : vLCtxFreshFVar Δ fid)
    (hNoTB : tcNoLitProjMData tb = true) (hNoSB : tcNoLitProjMData sb = true)
    (hBvrTB : tb.structLooseBVarRange ≤ 1) (hBvrSB : sb.structLooseBVarRange ≤ 1)
    (htrD2 : TrExprS env lkenv lps Δ sd D2)
    (hDom : v2SemDefEqRel bud env lkenv lps v fvSt td sd)
    (hPre : v2DefEqPre bud env lkenv lps v Δ
      (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
      (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi)) :
    v2DefEqPre bud env lkenv lps v (Δ.pushLam (some fid) D2)
      (tb.instantiatePure 0 [.fvar fid] false) (sb.instantiatePure 0 [.fvar fid] false) := by
  have _ := hcl; have _ := hNoSB
  cases isLam with
  | true =>
    simp only [↓reduceIte] at hPre
    rcases hPre with ⟨t', s', At, As, u1, u2, ht, hs, hcbT, hcbS, hT, hS, hu1, hAtS, hu2, hAsS⟩ |
      ⟨t', _, _, _, ht, _, _, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · cases ht with | @lam _ _ _ _ _ D1 b1 htrD1 htrB1 =>
      cases hs with | @lam _ _ _ _ _ D2' b2 htrD2' htrB2 =>
      cases hcbT with | lam hcbD1 hcbB1 =>
      cases hcbS with | lam hcbD2 hcbB2 =>
      have hDEq : D2' = D2 := v2TrExprS_det_of_nonInd hLkNi htrD2' htrD2; subst hDEq
      obtain ⟨uD1, B1, _, _, hD1S, hb1B1, hLam1Pi⟩ := v2Tc4_lam_inv G hvPos hwf hT
      obtain ⟨uD2, B2, _, huD2, hD2S, hb2B2, hLam2Pi⟩ := v2Tc4_lam_inv G hvPos hwf hS
      have hPi1Eq := v2Tc4_type_uniq_castB G hvPos hwf hT hLam1Pi hu1 hAtS
      have hPi1S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          (.forallE D1 B1) (.sort u1) := .trans (.symm hPi1Eq) hPi1Eq
      obtain ⟨uB1, huB1, hB1S⟩ := hmE.metaCast.pi_inv_cod hPi1S
      have hPi2Eq := v2Tc4_type_uniq_castB G hvPos hwf hS hLam2Pi hu2 hAsS
      have hPi2S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          (.forallE D2' B2) (.sort u2) := .trans (.symm hPi2Eq) hPi2Eq
      obtain ⟨uB2, huB2, hB2S⟩ := hmE.metaCast.pi_inv_cod hPi2S
      have hD12 := (hDom.2 Δ D1 D2' hwf (fun _ => hcp) htrD1 htrD2' hcbD1 hcbD2
        (.sort uD1) (.sort uD2) hD1S hD2S).2
      have hwf2N : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (Δ.pushLam none D2').toVCtx :=
        .cons hwf huD2 hD2S
      have hb1In2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (D2' :: Δ.toVCtx) b1 B1 :=
        IsDefEqCastB.ctx_conv (pre := []) huD2 hD12 hb1B1
      have hB1In2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (D2' :: Δ.toVCtx) B1 (.sort uB1) :=
        IsDefEqCastB.ctx_conv (pre := []) huD2 hD12 hB1S
      have hcbB1In2 := v2TrCastB_ctx_conv huD2 (.symm hD12) hNoTB hcbB1
      have htrB1In2 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf2N hcbB1In2 hb1In2
      exact Or.inl ⟨b1, b2, B1, B2, uB1, uB2,
        bm_trExprS_inst1_fvar hFr hBvrTB htrB1In2,
        bm_trExprS_inst1_fvar hFr hBvrSB htrB2,
        bm_trCastB_inst1_fvar hFr hBvrTB htrB1In2 hcbB1In2,
        bm_trCastB_inst1_fvar hFr hBvrSB htrB2 hcbB2,
        hb1In2, hb2B2, huB1, hB1In2, huB2, hB2S⟩
    · cases ht with | lam _ _ => exact False.elim (v2Sem_lam_not_sort G hvPos hwf hT)
    · cases h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPre
    have hOf : ∀ {t' s' At As},
        TrExprS env lkenv lps Δ (.forallE tn td tb tbi) t' →
        TrExprS env lkenv lps Δ (.forallE sn sd sb sbi) s' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE tn td tb tbi) t' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE sn sd sb sbi) s' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx t' At →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx s' As →
        v2DefEqPre bud env lkenv lps v (Δ.pushLam (some fid) D2)
          (tb.instantiatePure 0 [.fvar fid] false) (sb.instantiatePure 0 [.fvar fid] false) := by
      intro t' s' At As ht hs hcbT hcbS hT hS
      cases ht with | @forallE _ _ _ _ _ D1 B1 htrD1 htrB1 =>
      cases hs with | @forallE _ _ _ _ _ D2' B2 htrD2' htrB2 =>
      cases hcbT with | forallE hcbD1 hcbB1 =>
      cases hcbS with | forallE hcbD2 hcbB2 =>
      have hDEq : D2' = D2 := v2TrExprS_det_of_nonInd hLkNi htrD2' htrD2; subst hDEq
      obtain ⟨uD1, _, hD1S⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨uB1, _, hB1S⟩ := hmE.metaCast.pi_inv_cod hT
      obtain ⟨uD2, huD2, hD2S⟩ := hmE.metaCast.pi_inv hS
      obtain ⟨uB2, _, hB2S⟩ := hmE.metaCast.pi_inv_cod hS
      have hD12 := (hDom.2 Δ D1 D2' hwf (fun _ => hcp) htrD1 htrD2' hcbD1 hcbD2
        (.sort uD1) (.sort uD2) hD1S hD2S).2
      have hwf2N : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (Δ.pushLam none D2').toVCtx :=
        .cons hwf huD2 hD2S
      have hB1In2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (D2' :: Δ.toVCtx) B1 (.sort uB1) :=
        IsDefEqCastB.ctx_conv (pre := []) huD2 hD12 hB1S
      have hcbB1In2 := v2TrCastB_ctx_conv huD2 (.symm hD12) hNoTB hcbB1
      have htrB1In2 := v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf2N hcbB1In2 hB1In2
      exact Or.inr (Or.inl ⟨B1, B2, uB1, uB2,
        bm_trExprS_inst1_fvar hFr hBvrTB htrB1In2,
        bm_trExprS_inst1_fvar hFr hBvrSB htrB2,
        bm_trCastB_inst1_fvar hFr hBvrTB htrB1In2 hcbB1In2,
        bm_trCastB_inst1_fvar hFr hBvrSB htrB2 hcbB2,
        hB1In2, hB2S⟩)
    rcases hPre with ⟨_, _, _, _, _, _, ht, hs, hcbT, hcbS, hT, hS, _, _, _, _⟩ |
      ⟨_, _, _, _, ht, hs, hcbT, hcbS, hT, hS⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · exact hOf ht hs hcbT hcbS hT hS
    · exact hOf ht hs hcbT hcbS hT hS
    · cases h1

private theorem bmLiftEntries1_ctxLift {Γ : List VExpr} {d' : VExpr}
    (es : List (Option LkName × VLocalDecl)) :
    CtxLift (UnivTcInferCoreWpBase.vlamCount es) 1
      (vLCtxToVCtx es ++ Γ) (vLCtxToVCtx (bmLiftEntries1 es) ++ d' :: Γ) := by
  induction es with
  | nil => exact CtxLift.zero (Δ := [d']) rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩; cases d with
    | vlam ty =>
      simpa [bmLiftEntries1, vLCtxToVCtx, UnivTcInferCoreWpBase.vlamCount] using
        CtxLift.succ (A := ty) ih
    | vlet _ _ =>
      simpa [bmLiftEntries1, vLCtxToVCtx, UnivTcInferCoreWpBase.vlamCount] using ih

private theorem bm_strengthen_sort_or_ty {bud env} {lps : List LkName} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {k : Nat} {Γ Γ' : List VExpr}
    (hwf : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ)
    (hwf' : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ')
    (hl : CtxLift k 1 Γ Γ') :
    (∀ {e0 : VExpr} {u : VLevel}, u.eval v ≤ 8 →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Γ' (e0.liftN 1 k) (.sort u) →
      ∃ u', u'.eval v ≤ 8 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Γ e0 (.sort u')) ∧
    (∀ {e0 T0 : VExpr} {u : VLevel}, u.eval v ≤ 8 →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ T0 (.sort u) →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Γ' (e0.liftN 1 k) (T0.liftN 1 k) →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ e0 T0) := by
  have hcl := G.1
  obtain ⟨M, hM⟩ := UnivV2Tc4DischargeMetaCr.v2ni_get_model boundedHierarchy8 G lps.length v hvPos
  have hwfB := UnivV2Tc4DischargeMetaCr.v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 G hvPos hM hwf
  have hwfB' := UnivV2Tc4DischargeMetaCr.v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 G hvPos hM hwf'
  obtain ⟨ρ0, hS0⟩ := UnivMetaCrNormSound.gSubRel_id_of_ctxWfB boundedHierarchy8 bud env
    lps.length v hcl hvPos hM hwfB
  obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
    UnivMetaCrNormTop.gEnvRel_ctxLift boundedHierarchy8 bud env lps.length v hcl hvPos hM hl
      hwfB' hS0.to_envRel
  constructor
  · intro e0 u hu h
    obtain ⟨_, h1B, hS1⟩ :=
      (UnivV2Tc4DischargeMetaCr.v2ni_castB_to_topB boundedHierarchy8 G hvPos hM hwf' h).hasTypeB_l
    obtain ⟨T1, hT1⟩ :=
      UnivV2Tc4DischargeMetaCr.v2ni_ctx_strengthen_isDefEqB boundedHierarchy8 G hvPos hM e0
        hwfB hwfB' hl h1B
    have hS12 := UnivV2Tc4DischargeMetaCr.v2ni_isDefEqB_type_uniq_wf boundedHierarchy8 G hvPos hM
      hwfB' (_root_.LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy.IsDefEqB.liftN hcl hl hT1)
        h1B
    have hST := UnivV2Tc4DischargeMetaCr.v2ni_spineTyEq_trans_wf boundedHierarchy8 G hvPos hM hwfB'
      hS12 hS1
    have hEvEq : UnivMetaCrNormSoundBase.gEval boundedHierarchy8 bud env lps.length v M ρ0 T1 =
        UnivMetaCrNormGlue.gSort boundedHierarchy8 bud env lps.length v u := by
      have h1 := hST.gEval_eq boundedHierarchy8 bud env lps.length v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [UnivMetaCrNormSoundBase.gEval_liftN boundedHierarchy8 bud env lps.length v M T1 pre mid
        suf] at h1
      simpa only [← hρ0, UnivMetaCrNormSoundBase.gEval] using h1
    have hGT1 := (UnivMetaCrNormSound.gEval_sound_sem_isDefEqB boundedHierarchy8 bud env
      lps.length v hcl hvPos hM hT1 hS0.to_envRel).2.1
    have hSyn1 := (UnivMetaCrNormSound.gEval_sound_rel_isDefEqB boundedHierarchy8 bud env
      lps.length v hcl hvPos hM hT1 hS0).1
    have hId1 : UnivMetaCrNormEnc.vExprInstSub (UnivMetaCrNormEnc.idSub Γ.length) 0 T1 = T1 :=
      UnivMetaCrNormEnc.instSub_idSub (k := 0) (by
        simpa using UnivMetaCrNormSoundBase.isDefEqB_closedN_type (fun k =>
          k ≤ 8) bud env lps.length v hcl
          hS0.to_envRel.ctxClosed hT1)
    by_cases hu7 : u.eval v + 1 ≤ 8
    · have huWf : u.WF lps.length := v2Tc4_isDefEqCastB_levelWF_type hwf' h
      have hIsU := UnivMetaCrNormGlue.isGType_gSort boundedHierarchy8 bud env lps.length v huWf hu
      have hs1 := UnivMetaCrNormSoundBase.gSpineSyn_of_isGType boundedHierarchy8 bud env lps.length
        v M
        (hEvEq.symm ▸ hIsU) hSyn1
      rw [hId1, hEvEq] at hs1; unfold UnivMetaCrNormGlue.gSort at hs1; dsimp only at hs1
      rw [UnivMetaCrNormGlue.gSyn_gType, UnivMetaCrNormEnc.decKSet_encKSet] at hs1
      have hTyS := UnivMetaCrNormGlue.isTySyn_gSortSyn (fun k =>
        k ≤ 8) bud env lps.length v hcl huWf hu7
      have hEqU := hTyS.2.2.2.1 Γ T1 (.sort u) hs1
        (UnivMetaCrNormGlue.gSortSyn_self (fun k => k ≤ 8) bud env lps.length v huWf Γ)
      exact ⟨u, hu, UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB
        (hEqU.transfer_isDefEqB (by change u.eval v + 1 ≤ 8; exact hu7) hT1)⟩
    · cases T1 with
      | sort u' =>
        have heq := UnivMetaCrNormGlue.gSort_inj_lvl boundedHierarchy8 bud env lps.length v hEvEq
        exact ⟨u', by rw [heq v]; exact hu, UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB hT1⟩
      | forallE _ _ =>
        exact False.elim (UnivMetaCrNormGlue.gPi_ne_gSort boundedHierarchy8 bud env lps.length v _ _
          u hEvEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨w, _, hBw, hmem⟩ := hGT1
        rw [hEvEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ :=
          UnivMetaCrNormGlue.mem_gSortCar_isGTypeAt boundedHierarchy8 bud env lps.length v hmem
        have hLvl : UnivMetaCrNormGlue.decLvlSet boundedHierarchy8
            (UnivMetaCrNormGlue.gLvl boundedHierarchy8
              (UnivMetaCrNormGlue.gSort boundedHierarchy8 bud env lps.length v u)) w := by
          rw [hEqG, UnivMetaCrNormGlue.gLvl_gType, UnivMetaCrNormGlue.decLvlSet_encLvlSet]
          exact VLevel.equiv_refl _
        unfold UnivMetaCrNormGlue.gSort at hLvl; dsimp only at hLvl
        rw [UnivMetaCrNormGlue.gLvl_gType, UnivMetaCrNormGlue.decLvlSet_encLvlSet] at hLvl
        have hev : u.eval v + 1 = w.eval v := hLvl v
        exact False.elim (hu7 (hev ▸ hBw))
  · intro e0 T0 u hu hT0S h
    obtain ⟨_, h1B, hS1⟩ :=
      (UnivV2Tc4DischargeMetaCr.v2ni_castB_to_topB boundedHierarchy8 G hvPos hM hwf' h).hasTypeB_l
    obtain ⟨T1, hT1⟩ :=
      UnivV2Tc4DischargeMetaCr.v2ni_ctx_strengthen_isDefEqB boundedHierarchy8 G hvPos hM e0
        hwfB hwfB' hl h1B
    have hS12 := UnivV2Tc4DischargeMetaCr.v2ni_isDefEqB_type_uniq_wf boundedHierarchy8 G hvPos hM
      hwfB' (_root_.LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy.IsDefEqB.liftN hcl hl hT1)
        h1B
    have hST := UnivV2Tc4DischargeMetaCr.v2ni_spineTyEq_trans_wf boundedHierarchy8 G hvPos hM hwfB'
      hS12 hS1
    have hEvEq : UnivMetaCrNormSoundBase.gEval boundedHierarchy8 bud env lps.length v M ρ0 T1 =
        UnivMetaCrNormSoundBase.gEval boundedHierarchy8 bud env lps.length v M ρ0 T0 := by
      have h1 := hST.gEval_eq boundedHierarchy8 bud env lps.length v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1
      rw [UnivMetaCrNormSoundBase.gEval_liftN boundedHierarchy8 bud env lps.length v M T1 pre mid
        suf,
          UnivMetaCrNormSoundBase.gEval_liftN boundedHierarchy8 bud env lps.length v M T0 pre mid
            suf] at h1
      simpa only [← hρ0] using h1
    have hT0Top := (UnivV2Tc4DischargeMetaCr.v2ni_castB_to_topB boundedHierarchy8 G hvPos hM hwf
      hT0S).to_tyEqGen_sort hcl
    obtain ⟨u', _, heq', hT0B⟩ := hT0Top.hasType_l
    have hu' : u'.eval v ≤ 8 := heq' v ▸ hu
    have hwu' : u'.WF lps.length :=
      UnivMetaCrNormSoundBase.isDefEqB_levelWF_type (fun k => k ≤ 8) bud env lps.length v hcl
        hS0.to_envRel.ctxLevelWF hT0B
    have hSemT0 := (UnivMetaCrNormSound.gEval_sound_sem_isDefEqB boundedHierarchy8 bud env
      lps.length v hcl hvPos hM hT0B hS0.to_envRel).2.2.1
    simp only [UnivMetaCrNormSoundBase.gSpineCar, UnivMetaCrNormSoundBase.gEval,
      UnivMetaCrNormGlue.gEffCar_gSort boundedHierarchy8 bud env lps.length v hwu' hu'] at hSemT0
    have hIsT0 := UnivMetaCrNormGlue.isGType_of_mem_gSortCar boundedHierarchy8 bud env lps.length v
      hu' hSemT0
    obtain ⟨_, _, _, synT0, _, _, _, _, hT0eq, _, _, hTyT0, _⟩ :=
      UnivMetaCrNormGlue.mem_gSortCar_isGTypeAt boundedHierarchy8 bud env lps.length v hSemT0
    have hSynT0 := (UnivMetaCrNormSound.gEval_sound_rel_isDefEqB boundedHierarchy8 bud env
      lps.length v hcl hvPos hM hT0B hS0).2.1
    have hSynT1 := (UnivMetaCrNormSound.gEval_sound_rel_isDefEqB boundedHierarchy8 bud env
      lps.length v hcl hvPos hM hT1 hS0).1
    have hIdT0 : UnivMetaCrNormEnc.vExprInstSub (UnivMetaCrNormEnc.idSub Γ.length) 0 T0 = T0 :=
      UnivMetaCrNormEnc.instSub_idSub (k := 0) (by simpa using (UnivMetaCrNormEnc.isDefEqB_closedN
        hcl hT0B).1)
    have hIdT1 : UnivMetaCrNormEnc.vExprInstSub (UnivMetaCrNormEnc.idSub Γ.length) 0 T1 = T1 :=
      UnivMetaCrNormEnc.instSub_idSub (k := 0) (by
        simpa using UnivMetaCrNormSoundBase.isDefEqB_closedN_type (fun k =>
          k ≤ 8) bud env lps.length v hcl
          hS0.to_envRel.ctxClosed hT1)
    have hs1 := UnivMetaCrNormSoundBase.gSpineSyn_of_isGType boundedHierarchy8 bud env lps.length v
      M
      (hEvEq.symm ▸ hIsT0) hSynT1
    rw [hIdT1, hEvEq, hT0eq, UnivMetaCrNormGlue.gSyn_gType] at hs1
    rw [hIdT0] at hSynT0
    simp only [UnivMetaCrNormSoundBase.gSpineRel, UnivMetaCrNormSoundBase.gEval] at hSynT0
    rw [UnivMetaCrNormGlue.gEffRel_gSort boundedHierarchy8 bud env lps.length v hwu' hu' hSemT0,
      hT0eq, UnivMetaCrNormGlue.gSyn_gType] at hSynT0
    have hEqT := hTyT0.2.2.2.1 Γ T1 T0 hs1 hSynT0
    exact UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (hEqT.transfer_isDefEqB hu' hT1)

/-- Advance `v2DefEqPre` into locally-closed bodies `(tb, sb)` in the SAME context `Δ` (for the
`lkDontCareExpr` branch where `tb` and `sb` have no loose bvars)! -/
theorem v2DefEqPre_bind_body_lc {bud env lkenv lps v Δ}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    {isLam : Bool} {tn sn : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo}
    (hlcTB : lkExprLC tb) (hlcSB : lkExprLC sb)
    (hNoTB : tcNoLitProjMData tb = true) (hNoSB : tcNoLitProjMData sb = true)
    (hPre : v2DefEqPre bud env lkenv lps v Δ
      (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
      (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi)) :
    v2DefEqPre bud env lkenv lps v Δ tb sb := by
  have hStr : ∀ {D' : VExpr} {uD : VLevel} {eE : LkExpr} {e' Te : VExpr},
      uD.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx D' (.sort uD) →
      lkExprLC eE → tcNoLitProjMData eE = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v (Δ.pushLam none D') eE e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (D' :: Δ.toVCtx) e' Te →
      ∃ e0' T0, e' = e0'.liftN 1 0 ∧
        TrExprS env lkenv lps Δ eE e0' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ eE e0' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e0' T0 := by
    intro D' uD eE e' Te huD hDS hlcE hNoE hcb hTe
    have hAux : ∀ {esPre : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' Tx : VExpr},
        (∀ p ∈ esPre, p.1 = none) → tcNoLitProjMData x = true →
        x.structLooseBVarRange ≤ esPre.length →
        CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v (vLCtxToVCtx esPre ++ Δ.toVCtx) →
        CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (bmLiftEntries1 esPre) ++ D' :: Δ.toVCtx) →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨bmLiftEntries1 esPre ++ (none, .vlam D') :: Δ.entries⟩ x x' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (bmLiftEntries1 esPre) ++ D' :: Δ.toVCtx) x' Tx →
        ∃ x0', x' = x0'.liftN 1 (UnivTcInferCoreWpBase.vlamCount esPre) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lkenv lps v ⟨esPre ++ Δ.entries⟩ x x0' := by
      intro esPre x x' Tx hMid hNoX hBvr hwf0 hwf1 hcb0 hTx
      generalize hΔ : (⟨bmLiftEntries1 esPre ++ (none, .vlam D') :: Δ.entries⟩ : VLCtx) = Δ0 at hcb0
      induction hcb0 generalizing esPre Tx with
      | @bvar _ i r hlu =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
        have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
            j < xs.length →
            vLCtxLookupBVar (bmLiftEntries1 xs ++ (none, .vlam D') :: Δ.entries) j = some r →
            ∃ r0, r = r0.liftN 1 (UnivTcInferCoreWpBase.vlamCount xs) ∧
              vLCtxLookupBVar (xs ++ Δ.entries) j = some r0 := by
          intro xs; induction xs with
          | nil => intro _ _ hj; cases hj
          | cons hd tl ih =>
            intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
            | vlam ty =>
              cases j with
              | zero =>
                simp only [bmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                  Option.some.injEq] at h
                subst h
                exact ⟨.bvar 0, by simp [VExpr.liftN, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx],
                  rfl⟩
              | succ j' =>
                simp only [bmLiftEntries1, List.cons_append, vLCtxLookupBVar] at h
                cases h0 : vLCtxLookupBVar (bmLiftEntries1 tl ++ (none,
                  .vlam D') :: Δ.entries) j' with
                | none => rw [h0] at h; cases h
                | some w =>
                  rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  obtain ⟨w0, rfl, hw0⟩ := ih j' w (by simp at hj; omega) h0
                  refine ⟨w0.liftN 1 0, ?_, by simp [List.cons_append, vLCtxLookupBVar, hw0]⟩
                  simpa [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
                    (VExpr.liftN_liftN_comm w0 1 1 0 (vLCtxToVCtx tl).length (Nat.zero_le _)).symm
            | vlet ty val =>
              cases j with
              | zero =>
                simp only [bmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                  Option.some.injEq] at h
                subst h; exact ⟨val, rfl, rfl⟩
              | succ j' =>
                simp only [bmLiftEntries1, List.cons_append, vLCtxLookupBVar] at h
                obtain ⟨r0, hr0, hlu0⟩ := ih j' r (by simp at hj; omega) h
                exact ⟨r0, hr0, by simpa [List.cons_append, vLCtxLookupBVar] using hlu0⟩
        obtain ⟨r0, hr0, hlu0⟩ := go esPre i r (by omega) hlu
        exact ⟨r0, hr0, .bvar hlu0⟩
      | @fvar _ id r hlu =>
        subst hΔ
        have hMidL : ∀ p ∈ bmLiftEntries1 esPre, p.1 = none := by
          clear hlu hwf0 hwf1 hTx hBvr; induction esPre with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            rcases hd with ⟨o, d⟩
            have ho : o = none := hMid (o, d) List.mem_cons_self; subst ho
            have iht := ih fun p hp => hMid p (List.mem_cons_of_mem _ hp)
            cases d <;>
              (intro p hp; rcases List.mem_cons.mp hp with rfl | htl; rfl; exact iht p htl)
        rw [VLCtx.lookupFVar,
          UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix (bmLiftEntries1 esPre) _ hMidL,
          bmLiftEntries1_vlam] at hlu
        simp only [vLCtxLookupFVar] at hlu
        cases h0 : vLCtxLookupFVar Δ.entries id with
        | none => rw [h0] at hlu; cases hlu
        | some r0 =>
          rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
          refine ⟨r0.liftN (UnivTcInferCoreWpBase.vlamCount esPre) 0, ?_, ?_⟩
          · rw [VExpr.liftN_liftN_same,
              VExpr.liftN_liftN_add r0 _ 1 0 (UnivTcInferCoreWpBase.vlamCount esPre)
                (Nat.zero_le _) (Nat.le_add_left _ _), Nat.add_comm]
          · apply TrExprCastB.fvar
            rw [VLCtx.lookupFVar,
              UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esPre _ hMid, h0]
            rfl
      | sort hu => exact ⟨.sort _, rfl, .sort hu⟩
      | const hus => exact ⟨.const _ _, rfl, .const hus⟩
      | app _ _ ihf iha =>
        subst hΔ; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
        have hvc1 : (⟨bmLiftEntries1 esPre ++ (none, .vlam D') :: Δ.entries⟩ : VLCtx).toVCtx =
            vLCtxToVCtx (bmLiftEntries1 esPre) ++ D' :: Δ.toVCtx := by
          simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
        obtain ⟨A0, B0, hfT, haT⟩ := hmE.metaCast.app_inv (hvc1 ▸ hTx)
        obtain ⟨f0, rfl, hf⟩ := ihf hMid hNoX.1 hBvr.1 hwf0 hwf1 (hvc1 ▸ hfT) rfl
        obtain ⟨a0, rfl, ha⟩ := iha hMid hNoX.2 hBvr.2 hwf0 hwf1 (hvc1 ▸ haT) rfl
        exact ⟨.app f0 a0, rfl, .app hf ha⟩
      | lam _ _ ihd ihb =>
        subst hΔ; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
        obtain ⟨u1, B1, _, hu1, hD1S, hb1B1, _⟩ := v2Tc4_lam_inv G hvPos hwf1 hTx
        obtain ⟨d0, rfl, hd⟩ := ihd hMid hNoX.1 hBvr.1 hwf0 hwf1 hD1S rfl
        have hL := bmLiftEntries1_ctxLift (Γ := Δ.toVCtx) (d' := D') esPre
        obtain ⟨u0, hu0, hd0S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf0 hwf1 hL).1 hu1 hD1S
        obtain ⟨b0, hb0Eq, hb⟩ := ihb (esPre := (none, .vlam d0) :: esPre)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega)
          (by simpa [vLCtxToVCtx] using CtxWfCastB.cons hwf0 hu0 hd0S)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using CtxWfCastB.cons hwf1 hu1 hD1S)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using hb1B1)
          (by simp [bmLiftEntries1, VLCtx.pushLam])
        exact ⟨.lam d0 b0, by simpa [VExpr.liftN, UnivTcInferCoreWpBase.vlamCount,
          vLCtxToVCtx] using hb0Eq,
          .lam hd hb⟩
      | forallE _ _ ihd ihb =>
        subst hΔ; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
        have hvc1 : (⟨bmLiftEntries1 esPre ++ (none, .vlam D') :: Δ.entries⟩ : VLCtx).toVCtx =
            vLCtxToVCtx (bmLiftEntries1 esPre) ++ D' :: Δ.toVCtx := by
          simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
        obtain ⟨u1, hu1, hD1S⟩ := hmE.metaCast.pi_inv (hvc1 ▸ hTx)
        obtain ⟨u2, _, hB1S⟩ := hmE.metaCast.pi_inv_cod (hvc1 ▸ hTx)
        rw [hvc1] at hD1S hB1S
        obtain ⟨d0, rfl, hd⟩ := ihd hMid hNoX.1 hBvr.1 hwf0 hwf1 hD1S rfl
        have hL := bmLiftEntries1_ctxLift (Γ := Δ.toVCtx) (d' := D') esPre
        obtain ⟨u0, hu0, hd0S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf0 hwf1 hL).1 hu1 hD1S
        obtain ⟨b0, hb0Eq, hb⟩ := ihb (esPre := (none, .vlam d0) :: esPre)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega)
          (by simpa [vLCtxToVCtx] using CtxWfCastB.cons hwf0 hu0 hd0S)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using CtxWfCastB.cons hwf1 hu1 hD1S)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using hB1S)
          (by simp [bmLiftEntries1, VLCtx.pushLam])
        exact ⟨.forallE d0 b0, by simpa [VExpr.liftN, UnivTcInferCoreWpBase.vlamCount,
          vLCtxToVCtx] using hb0Eq,
          .forallE hd hb⟩
      | letE _ _ hu0 hty hval _ iht ihv ihb =>
        subst hΔ; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
        have hvc1 : (⟨bmLiftEntries1 esPre ++ (none, .vlam D') :: Δ.entries⟩ : VLCtx).toVCtx =
            vLCtxToVCtx (bmLiftEntries1 esPre) ++ D' :: Δ.toVCtx := by
          simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
        have hvc0 : (⟨esPre ++ Δ.entries⟩ : VLCtx).toVCtx = vLCtxToVCtx esPre ++ Δ.toVCtx :=
          UnivTcInferCoreWpBase.vLCtxToVCtx_append esPre Δ.entries
        obtain ⟨t0, rfl, ht0⟩ := iht hMid hNoX.1.1 hBvr.1.1 hwf0 hwf1 (hvc1 ▸ hty) rfl
        obtain ⟨v0, rfl, hv0⟩ := ihv hMid hNoX.1.2 hBvr.1.2 hwf0 hwf1 (hvc1 ▸ hval) rfl
        have hL := bmLiftEntries1_ctxLift (Γ := Δ.toVCtx) (d' := D') esPre
        obtain ⟨hStrS, hStrT⟩ := bm_strengthen_sort_or_ty G hvPos hwf0 hwf1 hL
        obtain ⟨u', hu', ht0S⟩ := hStrS hu0 (hvc1 ▸ hty)
        have hv0T := hStrT hu' ht0S (hvc1 ▸ hval)
        obtain ⟨b0, hb0Eq, hb0⟩ := ihb (esPre := (none, .vlet t0 v0) :: esPre)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega)
          (by simpa [vLCtxToVCtx] using hwf0)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using hwf1)
          (by simpa [bmLiftEntries1, vLCtxToVCtx] using hTx)
          (by simp [bmLiftEntries1, VLCtx.pushLet])
        exact ⟨b0, by simpa [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using hb0Eq,
          .letE ht0 hv0 hu' (hvc0 ▸ ht0S) (hvc0 ▸ hv0T) hb0⟩
      | lit | mdata _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNoX
    obtain ⟨e0', rfl, hcb0⟩ := hAux (esPre := []) (fun _ h => nomatch h) hNoE
      (by simpa [lkExprLC] using hlcE) hwf (.cons hwf huD hDS) hcb hTe
    obtain ⟨T0, hT0⟩ := UnivV2Tc4DischargeMetaCr.v2ni_ctx_strengthen_castB
      boundedHierarchy8 G hvPos (.cons hwf huD hDS) hTe
    exact ⟨e0', T0, rfl, v2Tc4_trExprCastB_to_trExprS hmE G hLkNi hvPos hwf hcb0 hT0, hcb0, hT0⟩
  cases isLam with
  | true =>
    simp only [↓reduceIte] at hPre
    rcases hPre with ⟨t', s', At, As, u1, u2, ht, hs, hcbT, hcbS, hT, hS, hu1, hAtS, hu2, hAsS⟩ |
      ⟨t', _, _, _, ht, _, _, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · cases ht with | @lam _ _ _ _ _ D1 b1 _ _ =>
      cases hs with | @lam _ _ _ _ _ D2 b2 _ _ =>
      cases hcbT with | lam _ hcbB1 =>
      cases hcbS with | lam _ hcbB2 =>
      obtain ⟨uD1, B1, _, huD1, hD1S, hb1B1, hLam1Pi⟩ := v2Tc4_lam_inv G hvPos hwf hT
      obtain ⟨uD2, B2, _, huD2, hD2S, hb2B2, hLam2Pi⟩ := v2Tc4_lam_inv G hvPos hwf hS
      have hPi1Eq := v2Tc4_type_uniq_castB G hvPos hwf hT hLam1Pi hu1 hAtS
      have hPi1S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          (.forallE D1 B1) (.sort u1) := .trans (.symm hPi1Eq) hPi1Eq
      obtain ⟨uB1, huB1, hB1S⟩ := hmE.metaCast.pi_inv_cod hPi1S
      have hPi2Eq := v2Tc4_type_uniq_castB G hvPos hwf hS hLam2Pi hu2 hAsS
      have hPi2S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          (.forallE D2 B2) (.sort u2) := .trans (.symm hPi2Eq) hPi2Eq
      obtain ⟨uB2, huB2, hB2S⟩ := hmE.metaCast.pi_inv_cod hPi2S
      obtain ⟨b10, T10, hb1Eq, htr1, hcb1, hT1⟩ := hStr huD1 hD1S hlcTB hNoTB hcbB1 hb1B1
      obtain ⟨b20, T20, hb2Eq, htr2, hcb2, hT2⟩ := hStr huD2 hD2S hlcSB hNoSB hcbB2 hb2B2
      have hT1L := hT1.liftN G.1 (fun h => h.elim) (CtxLift.zero (Δ := [D1]) (Γ := Δ.toVCtx) rfl)
      have hT2L := hT2.liftN G.1 (fun h => h.elim) (CtxLift.zero (Δ := [D2]) (Γ := Δ.toVCtx) rfl)
      have hEq1 := v2Tc4_type_uniq_castB G hvPos (.cons hwf huD1 hD1S) (hb1Eq ▸ hb1B1) hT1L huB1
        hB1S
      have hEq2 := v2Tc4_type_uniq_castB G hvPos (.cons hwf huD2 hD2S) (hb2Eq ▸ hb2B2) hT2L huB2
        hB2S
      obtain ⟨u1', hu1', hT10S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf (.cons hwf huD1 hD1S)
        (CtxLift.zero (Δ := [D1]) rfl)).1 huB1 (.trans (.symm hEq1) hEq1)
      obtain ⟨u2', hu2', hT20S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf (.cons hwf huD2 hD2S)
        (CtxLift.zero (Δ := [D2]) rfl)).1 huB2 (.trans (.symm hEq2) hEq2)
      exact Or.inl ⟨b10, b20, T10, T20, u1', u2', htr1, htr2, hcb1, hcb2, hT1, hT2,
        hu1', hT10S, hu2', hT20S⟩
    · cases ht with | lam _ _ => exact False.elim (v2Sem_lam_not_sort G hvPos hwf hT)
    · cases h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPre
    have hOf : ∀ {t' s' At As},
        TrExprS env lkenv lps Δ (.forallE tn td tb tbi) t' →
        TrExprS env lkenv lps Δ (.forallE sn sd sb sbi) s' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE tn td tb tbi) t' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lkenv lps v Δ (.forallE sn sd sb sbi) s' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx t' At →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx s' As →
        v2DefEqPre bud env lkenv lps v Δ tb sb := by
      intro t' s' At As ht hs hcbT hcbS hT hS
      cases ht with | forallE _ _ =>
      cases hs with | forallE _ _ =>
      cases hcbT with | forallE _ hcbB1 =>
      cases hcbS with | forallE _ hcbB2 =>
      obtain ⟨uD1, huD1, hD1S⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨uB1, huB1, hB1S⟩ := hmE.metaCast.pi_inv_cod hT
      obtain ⟨uD2, huD2, hD2S⟩ := hmE.metaCast.pi_inv hS
      obtain ⟨uB2, huB2, hB2S⟩ := hmE.metaCast.pi_inv_cod hS
      obtain ⟨b10, _, hb1Eq, htr1, hcb1, _⟩ := hStr huD1 hD1S hlcTB hNoTB hcbB1 hB1S
      obtain ⟨b20, _, hb2Eq, htr2, hcb2, _⟩ := hStr huD2 hD2S hlcSB hNoSB hcbB2 hB2S
      obtain ⟨uB1', _, hB10S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf (.cons hwf huD1 hD1S)
        (CtxLift.zero (Δ := [_]) rfl)).1 huB1 (hb1Eq ▸ hB1S)
      obtain ⟨uB2', _, hB20S⟩ := (bm_strengthen_sort_or_ty G hvPos hwf (.cons hwf huD2 hD2S)
        (CtxLift.zero (Δ := [_]) rfl)).1 huB2 (hb2Eq ▸ hB2S)
      exact Or.inr (Or.inl ⟨b10, b20, uB1', uB2', htr1, htr2, hcb1, hcb2, hB10S, hB20S⟩)
    rcases hPre with ⟨_, _, _, _, _, _, ht, hs, hcbT, hcbS, hT, hS, _, _, _, _⟩ |
      ⟨_, _, _, _, ht, hs, hcbT, hcbS, hT, hS⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · exact hOf ht hs hcbT hcbS hT hS
    · exact hOf ht hs hcbT hcbS hT hS
    · cases h1

end

#assert_std3 v2Bind_instPure_of_bvr_le
#assert_std3 v2Bind_instRev_lam
#assert_std3 v2Bind_instRev_forallE
#assert_std3 v2Bind_instPure_snoc
#assert_std3 v2Bind_eqv_instPure
#assert_std3 v2TrCastB_ctx_conv
#assert_std3 v2SemDefEqRel_lam_step_lc
#assert_std3 v2SemDefEqRel_forallE_step_lc
#assert_std3 v2SemDefEqRel_lam_step_fvar
#assert_std3 v2SemDefEqRel_forallE_step_fvar
#assert_std3 v2DefEqPre_bind_dom
#assert_std3 v2DefEqPre_bind_body_fvar
#assert_std3 v2DefEqPre_bind_body_lc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBindMeta
