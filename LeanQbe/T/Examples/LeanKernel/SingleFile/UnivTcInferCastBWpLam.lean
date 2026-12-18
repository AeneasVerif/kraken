/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` Polymorphic-`Frame` `infer_lambda` Proof (`UnivTcInferCastBWpLam`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` proof of `leanTcInferLambdaSpec` +
`leanTcInferLambdaLoop` directly on 19-rule `IsDefEqCastB`, `TrExprCastB`, `TcCheckRuleCastB19`,
`LkExprLevelsBound` + `LkExprSortBound`, `TcInferCastBMeta`, polymorphic `Frame : Type`, literal
`LiveExprIn`, and `SF-C2`-aligned `LiveFootprint`/`BorrowStepH`/`FreshOwnedH`/`OwnedStateRetC`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLam

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpLam leaked arch imports: {arch.toList}"

local macro "ecallL" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem lkMkPiLamPure_bvr_le (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      ds.length ≤ fvs.length →
      (∀ d ∈ ds, d.2.1.structLooseBVarRange = 0) →
      acc.structLooseBVarRange ≤ fvs.length →
      (lkMkPiLamPure r1E fvs ds acc).structLooseBVarRange ≤ fvs.length - ds.length
  | [], acc, _, _, hacc => by simpa [lkMkPiLamPure] using hacc
  | (un, d, bi) :: rest, acc, hle, hds, hacc => by
    simp only [lkMkPiLamPure, LkExpr.structLooseBVarRange, Nat.max_le]
    have hrest := lkMkPiLamPure_bvr_le r1E fvs rest acc (by simp at hle; omega)
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have hd0 : d.structLooseBVarRange = 0 := hds (un, d, bi) List.mem_cons_self
    have habs := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
      (e := d) (off := 0) (by omega)
    simp only [List.length_take, Nat.zero_add] at habs
    simp only [List.length_cons] at hle ⊢
    exact ⟨by omega, by omega⟩

private abbrev LamB := LkName × LkName × LkExpr × LkBinderInfo × VExpr
private def lamBsV (bs : List LamB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlam x.2.2.2.2)
private def lamFvs (bs : List LamB) : List LkExpr := bs.map fun x => .fvar x.1
private def lamRec (bs : List LamB) : List (LkName × LkName × LkExpr × LkBinderInfo) :=
  bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
private def lamDepth : LkExpr → Nat
  | .lam _ _ b _ => lamDepth b + 1
  | _ => 0

private inductive LamPeelC (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ0 : VLCtx) (e0E : LkExpr) :
    List LamB → LkExpr → Prop where
  | nil : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E [] e0E
  | snoc {bs : List LamB} {fid nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {A' : VExpr} {uA : VLevel} :
      LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs (.lam nm domE bodyE bi) →
      (domE.instantiatePure 0 (lamFvs bs) true).structLooseBVarRange = 0 →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ domE A' →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
        (domE.instantiatePure 0 (lamFvs bs) true) A' →
      InBound (uA.eval v) →
      HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxOfBinders (lamBsV bs) ++ Δ0.entries)) A' (.sort uA) →
      LamPeelC InBound bud env oc lkenv lps v Δ0 e0E
        (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')]) bodyE

private theorem lamPeelC_nil_eq {InBound bud env oc lkenv lps v Δ0 e0E eE}
    (h : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List LamB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem lamPeelC_doms {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hp : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ (j : Nat) (hj : j < bs.length),
      let bsJ := lamBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.1 bs[j].2.2.2.2 ∧
      ∃ uJ, InBound (uJ.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxOfBinders bsJ ++ Δ0.entries)) bs[j].2.2.2.2 (.sort uJ) := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm domE bodyE bi A' uA _ hbvr _ hcur hBuA hAT ih =>
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < bs.length
    · have htake : (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')]).take j =
          bs.take j := List.take_append_of_le_length (Nat.le_of_lt hlt)
      have hget : (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')])[j] = bs[j] :=
        List.getElem_append_left hlt
      simpa only [htake, hget] using ih j hlt
    · have hjEq : j = bs.length := by omega
      subst hjEq
      have htake : (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')]).take
          bs.length = bs := by simp
      have hget : (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')])[bs.length] =
          (fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A') := by simp
      simpa only [htake, hget] using ⟨hbvr, hcur, uA, hBuA, hAT⟩

private theorem lamPeelC_wrap {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hp : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ {e' B'},
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' →
      HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' B' →
      ∃ e0', TrExprCastB InBound bud env oc lkenv lps v Δ0 e0E e0' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx e0'
          (VExpr.foralls (bs.map (·.2.2.2.2)) B') ∧
        (∀ x tl, bs = x :: tl → ∃ b0 b0' u0,
          e0E = .lam x.2.1 x.2.2.1 b0 x.2.2.2.1 ∧
          TrExprCastB InBound bud env oc lkenv lps v Δ0 x.2.2.1 x.2.2.2.2 ∧
          InBound (u0.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx x.2.2.2.2 (.sort u0) ∧
          TrExprCastB InBound bud env oc lkenv lps v (Δ0.pushLam none x.2.2.2.2) b0 b0' ∧
          HasTypeCastB InBound bud env oc lps.length v (x.2.2.2.2 :: Δ0.toVCtx) b0'
            (VExpr.foralls (tl.map (·.2.2.2.2)) B')) := by
  induction hp with
  | nil =>
    intro e' B' htr hT
    exact ⟨e', by simpa [lamBsV, vLCtxAnonOfBinders] using htr,
      by simpa [VLCtx.toVCtx, lamBsV, vLCtxAnonOfBinders, VExpr.foralls] using hT,
      fun _ _ h => by cases h⟩
  | @snoc bs fid nm domE bodyE bi A' uA hprev _ hdomOrig _ hBuA hAT ih =>
    intro e' B' htr hT
    have hctx : vLCtxAnonOfBinders (lamBsV (bs ++ [(fid, nm,
        domE.instantiatePure 0 (lamFvs bs) true, bi, A')])) ++ Δ0.entries =
        (none, .vlam A') :: (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries) := by
      simp [lamBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr hT
    have hATa : HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) A' (.sort uA) := by
      simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT
    have htrL : TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩
        (.lam nm domE bodyE bi) (.lam A' e') := .lam hdomOrig htr
    have hLT : HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries))
        (.lam A' e') (.forallE A' B') := .lamDF hBuA hATa hT
    obtain ⟨e0', htr0, h0T, hhd⟩ := ih htrL hLT
    have hfa : ∀ (xs : List VExpr),
        VExpr.foralls (xs ++ [A']) B' = VExpr.foralls xs (.forallE A' B') :=
      fun xs => by simp [VExpr.foralls, List.foldr_append]
    refine ⟨e0', htr0, by simpa [List.map_append, hfa] using h0T, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (lamPeelC_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hd0 : domE.instantiatePure 0 (lamFvs []) true = domE := lkExpr_instantiatePure_nil _ _ _
      simp only [lamBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at hdomOrig hATa htr hT
      exact ⟨bodyE, e', uA, by rw [hd0, he0Eq], by simpa [hd0] using hdomOrig, hBuA,
        by simpa [VLCtx.toVCtx] using hATa, htr,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, VExpr.foralls] using hT⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      obtain ⟨b0, b0', u0, he0, hd0, hBu0, h0, hb0, hb0T⟩ := hhd y rest rfl
      exact ⟨b0, b0', u0, he0, hd0, hBu0, h0, hb0, by simpa [List.map_append, hfa] using hb0T⟩

private theorem mkPiLamPureC_sound {InBound bud env oc lkenv lps v Δ0 r1E r1' uR}
    (hIB : InBoundWf InBound) (bs : List LamB)
    (hnd : (bs.map Prod.fst).Nodup) (hr1Bvr : r1E.structLooseBVarRange = 0)
    (htrR1 : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩ r1E r1')
    (hBuR : InBound (uR.eval v))
    (hr1T : HasTypeCastB InBound bud env oc lps.length v
      (vLCtxToVCtx (vLCtxOfBinders (lamBsV bs) ++ Δ0.entries)) r1' (.sort uR))
    (hdoms : ∀ (j : Nat) (hj : j < bs.length),
      let bsJ := lamBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.1 bs[j].2.2.2.2 ∧
      ∃ uJ, InBound (uJ.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxOfBinders bsJ ++ Δ0.entries)) bs[j].2.2.2.2 (.sort uJ)) :
    let fvs := lamFvs bs
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
    let resV := VExpr.foralls (bs.map (·.2.2.2.2)) r1'
    resE.structLooseBVarRange = 0 ∧ TrExprCastB InBound bud env oc lkenv lps v Δ0 resE resV ∧
    (∃ uAll, InBound (uAll.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx resV (.sort uAll)) ∧
    (∀ x tl b0 b0' u0, bs = x :: tl →
      TrExprCastB InBound bud env oc lkenv lps v Δ0 x.2.2.1 x.2.2.2.2 →
      InBound (u0.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx x.2.2.2.2 (.sort u0) →
      TrExprCastB InBound bud env oc lkenv lps v (Δ0.pushLam none x.2.2.2.2) b0 b0' →
      HasTypeCastB InBound bud env oc lps.length v (x.2.2.2.2 :: Δ0.toVCtx) b0'
        (VExpr.foralls (tl.map (·.2.2.2.2)) r1') →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ0
        (.lam x.2.1 x.2.2.1 b0 x.2.2.2.1) resE) := by
  let fvs := lamFvs bs; let bsV := lamBsV bs
  have hndV : (bsV.map Prod.fst).Nodup := by
    simpa [bsV, lamBsV, List.map_map, Function.comp_def] using hnd
  have htrAbs0 : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (r1E.abstractPure 0 fvs) r1' := by
    have h := trExprCastB_abstract_fvars hndV hr1Bvr htrR1
    simpa [bsV, lamBsV, fvs, lamFvs, List.map_map, Function.comp_def] using h
  have hresBvr : (lkMkPiLamPure r1E fvs (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
      (r1E.abstractPure 0 fvs)).structLooseBVarRange = 0 := by
    have h1 := lkMkPiLamPure_bvr_le r1E fvs (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
      (r1E.abstractPure 0 fvs) (by simp [fvs, lamFvs])
      (fun d hd => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        exact (hdoms j hj).1)
      (by simpa using lkExpr_abstractPure_bvr_le (fvs := fvs) (e := r1E) (off := 0) (by omega))
    simp only [fvs, lamFvs, List.length_map, Nat.sub_self] at h1
    exact Nat.le_zero.mp h1
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      let prefV := lamBsV (bs.take idx); let suff := bs.drop idx
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
        (lkMkPiLamPure r1E fvs (suff.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 fvs))
        (VExpr.foralls (suff.map (·.2.2.2.2)) r1') ∧
      ∃ uS, InBound (uS.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders prefV ++ Δ0.entries))
          (VExpr.foralls (suff.map (·.2.2.2.2)) r1') (.sort uS) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, List.take_length, List.drop_length, List.map_nil,
        lkMkPiLamPure, VExpr.foralls, List.foldr_nil]
      exact ⟨htrAbs0, uR, hBuR, by simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hr1T⟩
    | succ m ih =>
      intro hle
      have hlt : bs.length - (m + 1) < bs.length := by omega
      have hdrop : bs.drop (bs.length - (m + 1)) =
          bs[bs.length - (m + 1)]'hlt :: bs.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hlt
      have htake : bs.take (bs.length - m) =
          bs.take (bs.length - (m + 1)) ++ [bs[bs.length - (m + 1)]'hlt] := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem hlt
      have ⟨htrNext, uNext, hBuNext, hTNext⟩ := ih (by omega)
      have hdom := hdoms (bs.length - (m + 1)) hlt
      let x := bs[bs.length - (m + 1)]'hlt
      let prefV := lamBsV (bs.take (bs.length - (m + 1)))
      have hndP : (prefV.map Prod.fst).Nodup := by
        have h1 : prefV.map Prod.fst = (bs.map Prod.fst).take (bs.length - (m + 1)) := by
          simp [prefV, lamBsV, List.map_map, Function.comp_def, List.map_take]
        rw [h1]
        have hsp := List.take_append_drop (bs.length - (m + 1)) (bs.map Prod.fst)
        rw [← hsp] at hnd; exact (List.nodup_append.mp hnd).1
      have htrDom : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2 := by
        have hf : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
          simp [prefV, lamBsV, fvs, lamFvs, List.map_map, Function.comp_def, List.map_take]
        rw [← hf]; exact trExprCastB_abstract_fvars hndP hdom.1 hdom.2.1
      have hpush : vLCtxAnonOfBinders (lamBsV (bs.take (bs.length - m))) ++ Δ0.entries =
          (none, .vlam x.2.2.2.2) :: (vLCtxAnonOfBinders prefV ++ Δ0.entries) := by
        rw [htake]
        simp only [lamBsV, vLCtxAnonOfBinders, prefV, x, List.map_append, List.map_cons,
          List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
      rw [hpush] at htrNext hTNext
      have hlenEq : fvs.length - ((bs.drop (bs.length - m)).length + 1) =
          bs.length - (m + 1) := by simp [fvs, lamFvs]; omega
      obtain ⟨uJ, hBuJ, hdomT⟩ := hdom.2.2
      have hdomT' : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders prefV ++ Δ0.entries)) x.2.2.2.2 (.sort uJ) := by
        simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hdomT
      simp only [hdrop, List.map_cons, lkMkPiLamPure, List.length_map, hlenEq, VExpr.foralls,
        List.foldr_cons]
      exact ⟨.forallE htrDom htrNext, .imax uJ uNext, inBound_imax hIB hBuJ hBuNext,
        .forallEDF hBuJ hBuNext hdomT' hTNext⟩
  have h0 := hwalk bs.length (Nat.le_refl _)
  simp only [Nat.sub_self, List.take_zero, List.drop_zero, lamBsV, List.map_nil, vLCtxAnonOfBinders,
    List.reverse_nil, List.nil_append] at h0
  refine ⟨hresBvr, h0.1, h0.2, fun x tl b0 b0' u0 hcons htrD0 hBu0 hD0T htrB0 hB0T => ?_⟩
  subst hcons
  have h1 := (hwalk tl.length (by simp)).1
  have hsub1 : (x :: tl).length - tl.length = 1 := by simp
  simp only [hsub1, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    lamBsV, List.map_cons, List.map_nil, vLCtxAnonOfBinders, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append] at h1
  change TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ0 (.lam x.2.1 x.2.2.1 b0 x.2.2.2.1)
    (lkMkPiLamPure r1E (LkExpr.fvar x.1 :: lamFvs tl)
      ((x.2.1, x.2.2.1, x.2.2.2.1) :: tl.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
      (r1E.abstractPure 0 (LkExpr.fvar x.1 :: lamFvs tl)))
  dsimp only [lkMkPiLamPure]
  have h0sub : (LkExpr.fvar x.1 :: lamFvs tl).length -
      ((tl.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1)).length + 1) = 0 := by simp [lamFvs]
  rw [h0sub, List.take_zero]
  have habsNil : x.2.2.1.abstractPure 0 [] = x.2.2.1 := by unfold LkExpr.abstractPure; rfl
  rw [habsNil]; exact .lam htrD0 htrB0 h1 hBu0 hD0T hB0T

private theorem inferLambdaExit_castB
    {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) (hext : ExtSub Γext Γc)
    {H0 H Fr head k Δ0 lps sn io e0E e fd fs fc eE fvPtrs bs m} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSh0 : S0 (hl.headOf Fr))
    (hrest : ∀ H' ext' head' P' Δ' k' m' (S' : BitVec 64 → Prop),
      HeapClosed H0 S' → S' (hl.headOf Fr) → LkHeapLeOn S' H0 H' →
      invH H' (hl.frUpd Fr ext' head' P') Δ' lps k' m' →
      LkLiveObjAtH H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ0 lps k' m'')
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ0 lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS : OwnedStateC S0 H0 H (fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → hl.extOf Fr fd = none)
    (hm : invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
      (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp))
      ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩ lps k m)
    (hbind : LiveLamBindersIn LiveExprIn H (hl.headOf Fr) (lamRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde : LiveExprIn H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrel : ListRel (LiveExprIn H) fvPtrs (lamFvs bs))
    (hpeel : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ io eE) :
    let sh := hl.headOf Fr
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, e, fs, fd, ()) (fun bRaw =>
      mAdoptExpr Γc tc bRaw (fun ec => clean fd fs (false, 0#64, ec, ())) (fun body =>
        cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
          (fun (okR0, r0, errR0, ()) m2 =>
            if okR0 = false then cDec Γc rt body (clean fd fs (false, 0#64, errR0, ())) m2
            else cCall1 Γc "lk_expr_cheap_beta_reduce" t2 i64 (rt, r0, ()) (fun r1Raw =>
              mAdoptExpr Γc tc r1Raw
                (fun ec => cDec Γc rt r0 (cDec Γc rt body (clean fd fs (false, 0#64, ec, ()))))
                (fun r1 => inferLctxMkPi Γc rt tc fs fd r1 0#32
                  (fun ec => cDec Γc rt r1 (cDec Γc rt r0
                    (cDec Γc rt body (clean fd fs (false, 0#64, ec, ())))))
                  (fun res => cDec Γc rt r1 (cDec Γc rt r0
                    (cDec Γc rt body (clean fd fs (true, res, 0#32, ()))))))) m2))) m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
  have hCleanErr : ∀ H' head' d s c cB ps' Δ' ec m',
      OwnedStateC S0 H0 H' (ps' ++ [head']) → (c ≠ 0#64 → ext0 d = none) →
      invH H' (hl.frUpd Fr (allocMapAdd ext0 d c cB) head' (u64VecMem d s c cB ps' ⋆ emp))
        Δ' lps k m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' head' d s c cB ps' Δ' ec m' hOS' hdn hm' =>
      castBObjVecFreeOwned hl hext hfp0 hdn hm' hOS' fun H1 m1 _ hOS1 hm1 =>
        castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
          hQ false 0#64 ec H2 m2 (ownedStateC_to_borrow hOS2) (hl.invH_frUpd_id.mp hm2)
            fun hc => by cases hc
  have hndV : ((lamBsV bs).map Prod.fst).Nodup := by
    simpa [lamBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
  let loc0 := fvPtrs ++ [head]
  have hndH := (hl.invH_wf hm).2.1
  have hheadL := hl.invH_frUpd_head_live hm
  have hfpCur0 : LiveFootprint H (withRootsC H S0 loc0) :=
    liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
      (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel x)
        (fun h => by rw [List.mem_singleton.mp h]; exact hheadL)
  refine castBInstRev0 hl hext hfpCur0 hm hde hrel hfsLen fun bRaw H2 m2 hb2 hm2 hbRaw => ?_
  have hOS2b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
    (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb2
  have hrel2 := listRel_liveExpr_mono_on hb2.1 (withRootsC_closed H S0 loc0)
    (fun _ hp => withRootsC_mem (List.mem_append_left _ hp)) hrel
  have hbind2 := liveLamBindersIn_mono_on hb2.1 (withRootsC_closed H S0 loc0)
    (fun _ _ hS h => liveExprIn_mono_on hb2.1 (withRootsC_closed H S0 loc0) hS h)
    (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hbind
  refine castBAdoptExpr hl hext hm2
    (fun ec H3 m3 hext3 hm3 =>
      hCleanErr H3 head fd fs fc fCapB fvPtrs Δcur ec m3 (ownedStateRetC_heapExt hOS2b hext3)
        hnoneF hm3) fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (lamFvs bs) true
  obtain ⟨hfB2, hdB2⟩ := hbRaw hbRaw0
  have hOS2 : OwnedStateC S0 H0 H2 (bRaw :: loc0) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) hfB2
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
      simp [lamFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur io bE := by
    have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
      simp [lamFvs, List.map_map, Function.comp_def]
    refine ⟨fun hio => ?_, fun hio => ?_⟩
    · have h := lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) (hpre.1 hio)
      simpa [bE, hf] using h
    · obtain ⟨⟨e', T, htrE, hET⟩, hSB⟩ := hpre.2 hio
      have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
        (by simpa [lamBsV] using hbvr) htrE
      refine ⟨⟨e', T, by simpa [Δcur, bE, lamBsV, lamFvs, List.map_map, Function.comp_def] using h,
        by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hET⟩, ?_⟩
      simpa [bE, hf] using lkExprSortBound_instFVars (ids := bs.map Prod.fst) hSB
  let loc1 := bRaw :: loc0
  have hnd2 := (hl.invH_wf hm2).2.1
  have hheadL2 := hl.invH_frUpd_head_live hm2
  have hfpCur1 : LiveFootprint H2 (withRootsC H2 S0 loc1) :=
    liveFootprint_withRootsC hfp0 hOS2.1 hnd2 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveExprIn_liveObjAtH hdB2
      · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel2 x)
          (fun h => by rw [List.mem_singleton.mp h]; exact hheadL2)
  refine cCall_intro (hInferCore (S0 := withRootsC H2 S0 loc1) (fun _ hc => by cases hc)
    hm2 hfpCur1 (withRootsC_mem List.mem_cons_self) hdB2 (fun _ => hbBvr) hpreB
    fun okR0 r0 errR0 H3 m3 hb3 hm3 hr0 => ?_)
  have hOS3b := ownedStateRetC_borrow hOS2 (fun _ => withRootsC_left)
    (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb3
  have hrel3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel2
  have hbind3 := liveLamBindersIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ _ hS h => liveExprIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1) hS h)
    (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hbind2
  dsimp only
  by_cases hok : okR0 = false
  · rw [ite_eq_left hok]
    exact castBDecOwned hl hext hfp0 hm3 hOS3b fun H4 m4 _ hOS4 hm4 =>
      hCleanErr H4 head fd fs fc fCapB fvPtrs Δcur errR0 m4 hOS4 hnoneF hm4
  · rw [ite_eq_right hok]
    obtain ⟨hfR0, r0E, e', r0', uR, hdr0, hr0Bvr, _, htrB, htrR0, he'R0, hBuR, hr0U⟩ :=
      hr0 (bool_ne_false hok)
    have hOS3 : OwnedStateC S0 H0 H3 (r0 :: loc1) :=
      ownedStateC_push_fresh (loc1 := []) (loc2 := loc1) hOS2 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) hfR0
    have hnd3 := (hl.invH_wf hm3).2.1
    have hheadL3 := hl.invH_frUpd_head_live hm3
    have hdB3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
      (withRootsC_mem List.mem_cons_self) hdB2
    let loc2 := r0 :: loc1
    have hfpCur2 : LiveFootprint H3 (withRootsC H3 S0 loc2) :=
      liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdr0
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdB3
          · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel3 x)
              (fun h => by rw [List.mem_singleton.mp h]; exact hheadL3)
    ecallL hext hl.cheapBeta_ok H3 (withRootsC H3 S0 loc2) _ Δcur lps k r0 r0E r0' uR m3 _
      hfpCur2 hm3 hdr0 hr0Bvr (hl.invH_appNumArgs_lt hm3 hdr0) htrR0 hBuR hr0U
      fun r1Raw H4 m4 hb4 hm4 hr1 => ?_
    have hOS4b := ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb4
    have hdB4 := liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2)
      (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdB3
    have hdr04 := liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2)
      (withRootsC_mem List.mem_cons_self) hdr0
    have hrel4 := listRel_liveExpr_mono_on hb4.1 (withRootsC_closed H3 S0 loc2)
      (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hp)))) hrel3
    have hbind4 := liveLamBindersIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2)
      (fun _ _ hS h => liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2) hS h)
      (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self)))) hbind3
    refine castBAdoptExpr hl hext hm4 (fun ec H5 m5 hext5 hm5 => ?_) fun hr10 => ?_
    · have hOS5 := ownedStateRetC_heapExt hOS4b hext5
      refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 _ hOS6 hm6 =>
        castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 _ hOS7 hm7 =>
          hCleanErr H7 head fd fs fc fCapB fvPtrs Δcur ec m7 hOS7 hnoneF hm7
    · obtain ⟨hfR1, r1E, r1', hdr1, hr1Bvr, htrR1, hdeq⟩ := hr1 hr10
      have hOS4 : OwnedStateC S0 H0 H4 (r1Raw :: loc2) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS3 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfR1
      have he'R1 : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx e' r1' :=
        .defeq hBuR hdeq he'R0
      have hr1U : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx r1' (.sort uR) :=
        IsDefEqCastB.refl_r hdeq
      have htrOrig : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' := by
        have habs := trExprCastB_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (lamBsV bs).map (fun p => LkExpr.fvar p.1) = lamFvs bs := by
          simp [lamBsV, lamFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
          simp [lamFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      have he'R1a : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' r1' := by
        simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using he'R1
      obtain ⟨e0', htr0, h0T, hhd⟩ := lamPeelC_wrap hpeel htrOrig he'R1a
      obtain ⟨hresBvr, htrRes, ⟨uAll, hBuAll, hresU⟩, hchk⟩ :=
        mkPiLamPureC_sound hmI.inBound_wf bs hnd hr1Bvr htrR1 hBuR hr1U (lamPeelC_doms hpeel)
      let loc3 := r1Raw :: loc2
      have hnd4 := (hl.invH_wf hm4).2.1
      have hheadL4 := hl.invH_frUpd_head_live hm4
      have hfpCur3 : LiveFootprint H4 (withRootsC H4 S0 loc3) :=
        liveFootprint_withRootsC hfp0 hOS4.1 hnd4 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdr1
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdr04
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact liveExprIn_liveObjAtH hdB4
              · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel4 x)
                  (fun h => by rw [List.mem_singleton.mp h]; exact hheadL4)
      dsimp only [inferLctxMkPi]
      ecallL hext hl.mkPiLam_ok H4 (withRootsC H4 S0 loc3) Fr (allocMapAdd ext0 fd fc fCapB) head
        sh emp Δ0 lps k fd fs fc fCapB fvPtrs r1Raw r1E bs m4 _ hfpCur3 hm4 hbind4 hnd hdisj0 hdr1
        hrel4 fun res H5 m5 hb5 hm5 hres => ?_
      have hOS5b := ownedStateRetC_borrow hOS4 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5
      have hdr15 := liveExprIn_mono_on hb5.1 (withRootsC_closed H4 S0 loc3)
        (withRootsC_mem List.mem_cons_self) hdr1
      have hrel5 := listRel_liveExpr_mono_on hb5.1 (withRootsC_closed H4 S0 loc3)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel4
      dsimp only
      by_cases hres0 : res = 0#64
      · rw [ite_eq_left hres0]
        ecallL hext hl.validateFvars_ok H5 Fr (allocMapAdd ext0 fd fc fCapB) head emp Δcur lps k
          fd fs fc fCapB fvPtrs (lamFvs bs) m5 _ hm5 hrel5 fun okV m6 hm6 => ?_
        dsimp only
        have hErrClean : ∀ ec H7 m7, OwnedStateC S0 H0 H7 loc3 →
            invH H7 (hl.frUpd Fr (allocMapAdd ext0 fd fc fCapB) head
              (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m7 →
            cDec Γc rt r1Raw (cDec Γc rt r0 (cDec Γc rt bRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))) m7 :=
          fun ec H7 m7 hOS7 hm7 =>
            castBDecOwned hl hext hfp0 hm7 hOS7 fun H8 m8 _ hOS8 hm8 =>
              castBDecOwned hl hext hfp0 hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
                castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
                  hCleanErr H10 head fd fs fc fCapB fvPtrs Δcur ec m10 hOS10 hnoneF hm10
        by_cases hokV : okV = 0#32
        · rw [ite_eq_left hokV]
          exact castBFail hl hext hm6 (liveExprIn_liveObjAtH hdr15) (Or.inl rfl) (Or.inl rfl)
            fun ec H7 m7 hext7 hm7 => hErrClean ec H7 m7 (ownedStateRetC_heapExt hOS5b hext7) hm7
        · rw [ite_eq_right hokV]
          exact castBFail hl hext hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H7 m7 hext7 hm7 => hErrClean ec H7 m7 (ownedStateRetC_heapExt hOS5b hext7) hm7
      · rw [ite_eq_right hres0]
        obtain ⟨hfRes, hdRes5⟩ := hres hres0
        have hOS5 : OwnedStateRetC S0 H0 H5 loc3 (some res) :=
          ownedStateC_to_ret hOS4 (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfRes
        refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 hle6 hOS6 hm6 => ?_
        have hdRes6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _)
          (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hdRes5
        refine castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 hle7 hOS7 hm7 => ?_
        have hdRes7 := liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _)
          (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hdRes6
        refine castBDecOwned hl hext hfp0 hm7 hOS7 fun H8 m8 hle8 hOS8 hm8 => ?_
        have hdRes8 := liveExprIn_mono_on hle8 (withRootsC_closed H7 S0 _)
          (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hdRes7
        refine castBObjVecFreeOwned hl hext hfp0 hnoneF hm8 hOS8 fun H9 m9 hle9 hOS9 hm9 => ?_
        have hdRes9 := liveExprIn_mono_on hle9 (withRootsC_closed H8 S0 _)
          (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hdRes8
        refine castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm9 hOS9
          fun H10 m10 hle10 hOS10 hm10 => ?_
        have ⟨hwf10, hnd10, _⟩ := hl.invH_wf hm10
        have hfFin := ownedStateRetC_finish hfp0 hwf10 hnd10 hOS10
        refine hQ true res 0#32 H10 m10 hfFin.1 (hl.invH_frUpd_id.mp hm10) fun _ => ⟨hfFin, ?_⟩
        have hdRes10 := liveExprIn_mono_on hle10 (withRootsC_closed H9 S0 _)
          (withRootsC_mem List.mem_cons_self) hdRes9
        cases hcons : bs with
        | nil => exact absurd hcons hbsNe
        | cons x tl =>
          obtain ⟨b0, b0', u0, he0, hd0, hBu0, hD0T, htrB0, hb0T⟩ := hhd x tl hcons
          have htrRes' : TrExprCastB InBound bud env oc lkenv lps v Δ0
              (lkMkPiLamPure r1E (bs.map fun y => .fvar y.1)
                (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
                (r1E.abstractPure 0 (bs.map fun y => .fvar y.1)))
              (VExpr.foralls (bs.map (·.2.2.2.2)) r1') := htrRes
          have hresBvr' : lkExprLC (lkMkPiLamPure r1E (bs.map fun y => .fvar y.1)
              (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
              (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))) := hresBvr
          refine ⟨_, e0', VExpr.foralls (bs.map (·.2.2.2.2)) r1', uAll, hdRes10, hresBvr',
            ?_, htr0, htrRes', h0T, hBuAll, hresU⟩
          rw [he0]; exact hchk x tl b0 b0' u0 hcons hd0 hBu0 hD0T htrB0 hb0T

private theorem inferLambdaLoop_castB
    {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) (hext : ExtSub Γext Γc)
    {H0 Fr k Δ0 lps sn io e0E} {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSh0 : S0 (hl.headOf Fr))
    (hrest : ∀ H' ext' head' P' Δ' k' m' (S' : BitVec 64 → Prop),
      HeapClosed H0 S' → S' (hl.headOf Fr) → LkHeapLeOn S' H0 H' →
      invH H' (hl.frUpd Fr ext' head' P') Δ' lps k' m' →
      LkLiveObjAtH H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ0 lps k' m'')
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hEnsureSort : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ0 lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Lam : ∃ nm d b bi, e0E = .lam nm d b bi) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc : BitVec 64) (fCapB : Nat) (eE : LkExpr)
      (fvPtrs : List (BitVec 64)) (bs : List LamB) (m : Mem 64),
      lamDepth eE < n → OwnedStateC S0 H0 H (fvPtrs ++ [head]) →
      (fc ≠ 0#64 → hl.extOf Fr fd = none) → S0 e →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
      invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m →
      LiveLamBindersIn LiveExprIn H (hl.headOf Fr) (lamRec bs) head →
      (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      LiveExprIn H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (LiveExprIn H) fvPtrs (lamFvs bs) →
      LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE →
      TcInferPreCastB19 InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ io eE →
      leanTcInferLambdaLoop Γc rt tc st (hl.headOf Fr) sn io Q n e fd fs fc m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc fCapB eE fvPtrs bs m hlt hOS hnoneF hSe Δcur hm hbind hdisj0 hde hbvr
      hnd hfresh hrel hpeel hpre
    dsimp only [leanTcInferLambdaLoop]
    have hCleanErr : ∀ H' head' d s c cB ps' Δ' ec m',
        OwnedStateC S0 H0 H' (ps' ++ [head']) → (c ≠ 0#64 → ext0 d = none) →
        invH H' (hl.frUpd Fr (allocMapAdd ext0 d c cB) head' (u64VecMem d s c cB ps' ⋆ emp))
          Δ' lps k m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
      fun H' head' d s c cB ps' Δ' ec m' hOS' hdn hm' =>
        castBObjVecFreeOwned hl hext hfp0 hdn hm' hOS' fun H1 m1 _ hOS1 hm1 =>
          castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
            hQ false 0#64 ec H2 m2 (ownedStateC_to_borrow hOS2) (hl.invH_frUpd_id.mp hm2)
              fun hc => by cases hc
    have hndV : ((lamBsV bs).map Prod.fst).Nodup := by
      simpa [lamBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
    ecallL hext hl.tag_ok H _ Δcur lps k e eE m _ hm hde fun tag m1 hm1 hT6 _ _ _ hlamT _ _ => ?_
    dsimp only
    by_cases ht6 : tag = 6#32
    · rw [ite_eq_left ht6]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT6 ht6
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallL hext hl.ctorGet_ok H _ Δcur lps k e (.lam nm domE bodyE bi) 1#32 m1 _ hm1 hde
        (Or.inr (Or.inl rfl)) fun domP m2 hm2 _ _ _ _ _ hdomP _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdDomP : LiveExprIn H domP domE := hdomP rfl nm domE bodyE bi rfl
      let loc0 := fvPtrs ++ [head]
      have hndH := (hl.invH_wf hm2).2.1
      have hheadL := hl.invH_frUpd_head_live hm2
      have hfpCur0 : LiveFootprint H (withRootsC H S0 loc0) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
          (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel x)
            (fun h => by rw [List.mem_singleton.mp h]; exact hheadL)
      refine castBInstRev0 hl hext hfpCur0 hm2 hdDomP hrel hfsLen
        fun dRaw H3 m3 hb3 hm3 hdRaw => ?_
      have hOS3b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb3
      have hde3 : LiveExprIn H3 e (.lam nm domE bodyE bi) :=
        liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 loc0) (withRootsC_left hSe) hde
      have hrel3 : ListRel (LiveExprIn H3) fvPtrs (lamFvs bs) :=
        listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H S0 loc0)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ hp)) hrel
      have hbind3 : LiveLamBindersIn LiveExprIn H3 sh (lamRec bs) head :=
        liveLamBindersIn_mono_on hb3.1 (withRootsC_closed H S0 loc0)
          (fun _ _ hS h => liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 loc0) hS h)
          (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hbind
      refine castBAdoptExpr hl hext hm3
        (fun ec H4 m4 hext4 hm4 =>
          hCleanErr H4 head fd fs fc fCapB fvPtrs Δcur ec m4 (ownedStateRetC_heapExt hOS3b hext4)
            hnoneF hm4) fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (lamFvs bs) true
      obtain ⟨hfD3, hdD3⟩ := hdRaw hdRaw0
      have hOS3 : OwnedStateC S0 H0 H3 (dRaw :: loc0) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfD3
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
          simp [lamFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hafterChk : ∀ H4 A' uA m4, OwnedStateC S0 H0 H4 (dRaw :: loc0) →
          invH H4 (hl.frUpd Fr (allocMapAdd ext0 fd fc fCapB) head
            (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m4 →
          LiveLamBindersIn LiveExprIn H4 sh (lamRec bs) head →
          LiveExprIn H4 e (.lam nm domE bodyE bi) → LiveExprIn H4 dRaw dE →
          ListRel (LiveExprIn H4) fvPtrs (lamFvs bs) →
          TrExprCastB InBound bud env oc lkenv lps v Δcur dE A' →
          InBound (uA.eval v) →
          HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx A' (.sort uA) →
          TcInferPreCastB19 InBound bud env oc lkenv lps v
            ⟨(none, .vlam A') :: vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ io bodyE →
          cGet Γc e 0#32 (fun bn => cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun biW =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
            (rt, tc + 8#64, st + 24#64, bn, dRaw, biW, ()) (fun fvRaw =>
              mAdoptExpr Γc tc fvRaw
                (fun ec => cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                  (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))
                (fun fv => inferObjVecPush Γc rt fd fs fc fv
                  (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                      (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                  (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                    cDec Γc rt dRaw
                      (leanTcInferLambdaLoop Γc rt tc st sh sn io Q n eb d' s' c')))))))) m4 :=
        fun H4 A' uA m4 hOS4 hm4 hbind4 hde4 hdD4 hrel4 htrD hBuA hAT hbodyPre => by
        have hdomOrig : TrExprCastB InBound bud env oc lkenv lps v
            ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ domE A' := by
          have habs := trExprCastB_abstract_fvars hndV hdBvr htrD
          have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := domE) (off := 0)
            (by simpa using hdomBvr) (fun id hid => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrD p hp)
          have hf1 : (lamBsV bs).map (fun p => LkExpr.fvar p.1) = lamFvs bs := by
            simp [lamBsV, lamFvs, List.map_map, Function.comp_def]
          have hf2 : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
            simp [lamFvs, List.map_map, Function.comp_def]
          rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
        ecallL hext hl.ctorGet_ok H4 _ Δcur lps k e (.lam nm domE bodyE bi) 0#32 m4 _ hm4 hde4
          (Or.inl rfl) fun bn m5 hm5 _ _ _ _ hbn _ _ _ _ _ _ _ _ _ _ _ _ => ?_
        ecallL hext hl.binderInfo_ok H4 _ Δcur lps k e (.lam nm domE bodyE bi) m5 _ hm5 hde4
          (Or.inl ⟨nm, domE, bodyE, bi, rfl⟩) fun biW m6 hm6 hbiL _ => ?_
        let locD := dRaw :: loc0
        have hnd4 := (hl.invH_wf hm6).2.1
        have hheadL4 := hl.invH_frUpd_head_live hm6
        have hfpCur4 : LiveFootprint H4 (withRootsC H4 S0 locD) :=
          liveFootprint_withRootsC hfp0 hOS4.1 hnd4 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdD4
            · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel4 x)
                (fun h => by rw [List.mem_singleton.mp h]; exact hheadL4)
        ecallL hext hl.mkCdeclFresh_ok H4 (withRootsC H4 S0 locD) Fr
          (allocMapAdd ext0 fd fc fCapB) head (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp) Δcur lps k
          bn dRaw biW nm dE bi A' uA e (.lam nm domE bodyE bi) m6 _ hfpCur4 hm6
          (hbn rfl nm domE bodyE bi rfl) hdD4 (hbiL nm domE bodyE bi rfl) htrD hBuA hAT hde4
          fun fvRaw H7 m7 hfv0 hfvNe => ?_
        dsimp only [mAdoptExpr]
        by_cases h0 : fvRaw = 0#64
        · rw [ite_eq_left h0]
          obtain ⟨hb7, hm7⟩ := hfv0 h0
          have hOS7b := ownedStateRetC_borrow hOS4 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb7
          refine castBFail hl hext hm7 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H8 m8 hext8 hm8 =>
              castBDecOwned hl hext hfp0 hm8 (ownedStateRetC_heapExt hOS7b hext8)
                fun H9 m9 _ hOS9 hm9 =>
                  hCleanErr H9 head fd fs fc fCapB fvPtrs Δcur ec m9 hOS9 hnoneF hm9
        · rw [ite_eq_right h0]
          obtain ⟨fid, head', dp, idxp, fidp, unp, typ, idx, hpPush, hm7', hc7, hdc7, hi7, hf7,
            hu7, hdT7, hdfv, hfrNew, hnotIn⟩ := hfvNe h0
          have hde7 : LiveExprIn H7 e (.lam nm domE bodyE bi) :=
            liveExprIn_mono_on hpPush.1.1.to_on (heapClosed_true H4) trivial hde4
          have hrel7 : ListRel (LiveExprIn H7) fvPtrs (lamFvs bs) :=
            listRel_liveExpr_mono_on hpPush.1.1.to_on (heapClosed_true H4)
              (fun _ _ => trivial) hrel4
          have hbind7 : LiveLamBindersIn LiveExprIn H7 sh (lamRec bs) head :=
            liveLamBindersIn_mono_on hpPush.1.1.to_on (heapClosed_true H4)
              (fun _ _ _ h => liveExprIn_mono_on hpPush.1.1.to_on (heapClosed_true H4) trivial h)
              trivial hbind4
          have hOS7_fail : OwnedStateC S0 H0 H7 (fvRaw :: dRaw :: fvPtrs ++ [head']) := by
            simpa [List.append_assoc] using
              ownedStateC_lctx_push (loc1 := []) (loc2 := dRaw :: fvPtrs)
                (by simpa [loc0, List.append_assoc] using hOS4) (fun _ => withRootsC_left)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRootsC_mem List.mem_cons_self
                  · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
                hpPush
          have hOS7_ok : OwnedStateC S0 H0 H7 (dRaw :: (fvPtrs ++ [fvRaw]) ++ [head']) := by
            simpa [List.append_assoc] using
              ownedStateC_lctx_push (loc1 := dRaw :: fvPtrs) (loc2 := [])
                (by simpa [loc0, List.append_assoc] using hOS4) (fun _ => withRootsC_left)
                (fun x hx => by
                  simp only [List.append_nil] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRootsC_mem List.mem_cons_self
                  · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
                hpPush
          let bs' : List LamB := bs ++ [(fid, nm, dE, bi, A')]
          have hΔ' : Δcur.pushLam (some fid) A' = ⟨vLCtxOfBinders (lamBsV bs') ++ Δ0.entries⟩ := by
            simp [Δcur, bs', lamBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
          rw [hΔ'] at hm7'
          have ⟨hwf7, hnd7, _⟩ := hl.invH_wf hm7'
          let S_push := withRootsC H7 S0 (dRaw :: fvPtrs ++ [head'])
          have hfpPush : LiveFootprint H7 S_push := by
            simpa [S_push] using ownedStateRetC_tail_liveFootprint hfp0 hnd7 hOS7_fail
          have hDropFv : LkDecDropSafe H7 S_push fvRaw := by
            simpa [S_push] using ownedStateRetC_head_dropSafe hfp0 hwf7 hnd7 hOS7_fail
          refine castBObjVecPush hl hext (S := S_push) hnoneF hfpPush hDropFv hm7'
            (fun H8 m8 hst8 hm8 => ?_) (fun d' c' cB' m8 hdn' hm8 => ?_)
          · have ⟨hwf8, hnd8, _⟩ := hl.invH_wf hm8
            have hOS8 := ownedStateRetC_pop_dec hwf7 hnd7 hwf8 hnd8 hOS7_fail
              (by simpa [S_push] using hst8)
            have hOS8' := ownedStateC_push_scalar (loc1 := []) (loc2 := dRaw :: fvPtrs ++ [head'])
              (o := 1#64) (Or.inr (by decide)) hOS8
            refine castBDecOwned hl hext hfp0 hm8 hOS8' fun H9 m9 _ hOS9 hm9 =>
              castBFail hl hext hm9 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun ec H10 m10 hext10 hm10 =>
                  castBDecOwned hl hext hfp0 hm10 (ownedStateRetC_heapExt hOS9 hext10)
                    fun H11 m11 _ hOS11 hm11 =>
                      hCleanErr H11 head' fd fs fc fCapB fvPtrs _ ec m11 hOS11 hnoneF hm11
          · have hrel7' : ListRel (LiveExprIn H7) (fvPtrs ++ [fvRaw]) (lamFvs bs') := by
              simp only [bs', lamFvs, List.map_append, List.map_singleton]
              exact listRel_append hrel7 (.cons hdfv .nil)
            have hbind7' : LiveLamBindersIn LiveExprIn H7 sh (lamRec bs') head' := by
              have hrev : lamRec bs' = (fid, nm, dE, bi) :: lamRec bs := by
                simp [bs', lamRec, List.reverse_append]
              rw [hrev]
              exact ⟨dp, head, idxp, fidp, unp, typ, idx, hc7, hdc7, hi7, hf7, hu7, hdT7, hbind7⟩
            have hOS7s := ownedStateC_push_scalar (loc1 := [])
              (loc2 := dRaw :: (fvPtrs ++ [fvRaw]) ++ [head']) (o := 1#64) (Or.inr (by decide))
              hOS7_ok
            refine castBDecOwned hl hext hfp0 hm8 hOS7s fun H9 m9 hle9 hOS9 hm9 => ?_
            have hde9 := liveExprIn_mono_on hle9 (withRootsC_closed H7 S0 _)
              (withRootsC_left hSe) hde7
            have hrel9 := listRel_liveExpr_mono_on hle9 (withRootsC_closed H7 S0 _)
              (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hp)))) hrel7'
            have hbind9 := liveLamBindersIn_mono_on hle9 (withRootsC_closed H7 S0 _)
              (fun _ _ hS h => liveExprIn_mono_on hle9 (withRootsC_closed H7 S0 _) hS h)
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self)))) hbind7'
            ecallL hext hl.ctorGet_ok H9 _ _ lps k e (.lam nm domE bodyE bi) 2#32 m9 _ hm9 hde9
              (Or.inr (Or.inr rfl)) fun eb m10 hm10 hclEb _ _ _ _ _ heb _ _ _ _ _ _ _ _ _ _ => ?_
            have hdeb9 : LiveExprIn H9 eb bodyE := heb rfl nm domE bodyE bi rfl
            have hSeb : S0 eb := hclEb S0 (liveFootprint_mono_on hfp0 hOS9.1).1 hSe
            refine castBDecOwned hl hext hfp0 hm10 hOS9 fun H11 m11 hle11 hOS11 hm11 => ?_
            have hdeb11 := liveExprIn_mono_on hle11 (withRootsC_closed H9 S0 _)
              (withRootsC_left hSeb) hdeb9
            have hrel11 := listRel_liveExpr_mono_on hle11 (withRootsC_closed H9 S0 _)
              (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_left _ hp)))
              hrel9
            have hbind11 := liveLamBindersIn_mono_on hle11 (withRootsC_closed H9 S0 _)
              (fun _ _ hS h => liveExprIn_mono_on hle11 (withRootsC_closed H9 S0 _) hS h)
              (withRootsC_mem (List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self))) hbind9
            have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
              hnotIn (some p.1, .vlam p.2.2.2.2) (List.mem_append_left _ <|
                List.mem_map.mpr ⟨(p.1, .vlam p.2.2.2.2), List.mem_reverse.mpr <|
                  List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩) (congrArg some heq)
            have hdisj0' : ∀ p ∈ bs', ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1 := fun p hp =>
              (List.mem_append.mp hp).elim (hdisj0 p) (fun h2 => by
                rw [List.mem_singleton.mp h2]
                exact fun entry he => hnotIn entry (List.mem_append_right _ he))
            have hnd' : (bs'.map Prod.fst).Nodup := by
              simp only [bs', List.map_append, List.map_singleton]
              exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                rw [List.mem_singleton.mp hy] at hxy; exact hnotBs p hp hxy⟩
            have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp =>
              (List.mem_append.mp hp).elim (hfrB p) (fun h2 => by
                rw [List.mem_singleton.mp h2]; exact hfrNew.2)
            have hpeel' : LamPeelC InBound bud env oc lkenv lps v Δ0 e0E bs' bodyE :=
              .snoc hpeel hdBvr hdomOrig htrD hBuA hAT
            have hA' : vLCtxAnonOfBinders (lamBsV bs') ++ Δ0.entries =
                (none, .vlam A') :: (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries) := by
              simp [bs', lamBsV, vLCtxAnonOfBinders, List.reverse_append]
            exact ih H11 head' eb d' (fs + 1#64) c' cB' bodyE (fvPtrs ++ [fvRaw]) bs' m11
              (by simp [lamDepth] at hlt; omega) hOS11 hdn' hSeb hm11 hbind11 hdisj0' hdeb11
              (by simpa [bs'] using hbodyBvr) hnd' hfr' hrel11 hpeel' (by rwa [hA'])
      cases io
      · simp only [↓reduceIte]
        have hLvlDomBody := hpre.1 rfl
        have hDomPre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur false dE := by
          have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
            simp [lamFvs, List.map_map, Function.comp_def]
          exact ⟨fun _ => by simpa [dE, hf] using
            lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) hLvlDomBody.1,
            fun hc => by cases hc⟩
        let loc1 := dRaw :: loc0
        have hnd3 := (hl.invH_wf hm3).2.1
        have hheadL3 := hl.invH_frUpd_head_live hm3
        have hfpCur1 : LiveFootprint H3 (withRootsC H3 S0 loc1) :=
          liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdD3
            · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel3 x)
                (fun h => by rw [List.mem_singleton.mp h]; exact hheadL3)
        refine cCall_intro (hInferCore (S0 := withRootsC H3 S0 loc1) (fun _ hc => by cases hc)
          hm3 hfpCur1 (withRootsC_mem List.mem_cons_self) hdD3 (fun _ => hdBvr) hDomPre
          fun okDt dt errDt H4 m4 hb4 hm4 hdt => ?_)
        have hOS4b := ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb4
        have hde4 := liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
          (withRootsC_left hSe) hde3
        have hdD4 := liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
          (withRootsC_mem List.mem_cons_self) hdD3
        have hrel4 := listRel_liveExpr_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
          (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel3
        have hbind4 := liveLamBindersIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
          (fun _ _ hS h => liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1) hS h)
          (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
          hbind3
        dsimp only
        by_cases hok : okDt = false
        · rw [ite_eq_left hok]
          exact castBDecOwned hl hext hfp0 hm4 hOS4b fun H5 m5 _ hOS5 hm5 =>
            hCleanErr H5 head fd fs fc fCapB fvPtrs Δcur errDt m5 hOS5 hnoneF hm5
        · rw [ite_eq_right hok]
          obtain ⟨hfDt, dtE, A', dt', w, hddt, hdtBvr, _, htrD, htrDt, hADt, hBw, hdtW⟩ :=
            hdt (bool_ne_false hok)
          have hOS4 : OwnedStateC S0 H0 H4 (dt :: loc1) :=
            ownedStateC_push_fresh (loc1 := []) (loc2 := loc1) hOS3 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) hfDt
          let loc2 := dt :: loc1
          have hnd4 := (hl.invH_wf hm4).2.1
          have hheadL4 := hl.invH_frUpd_head_live hm4
          have hfpCur2 : LiveFootprint H4 (withRootsC H4 S0 loc2) :=
            liveFootprint_withRootsC hfp0 hOS4.1 hnd4 fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact liveExprIn_liveObjAtH hddt
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact liveExprIn_liveObjAtH hdD4
                · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel4 x)
                    (fun h => by rw [List.mem_singleton.mp h]; exact hheadL4)
          have hHead2 : withRootsC H4 S0 loc2 head :=
            withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self)))
          refine castBEnsureSort hl hext hEnsureSort (S := withRootsC H4 S0 loc2) hfpCur2
            (withRootsC_mem List.mem_cons_self)
            (Or.inr (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
            hm4 ⟨dtE, hddt, hdtBvr, htrDt⟩ hBw hdtW
            (fun ec H5 m5 hb5 hm5 => ?_) (fun ds uE uA H5 m5 hfDs hm5 _ _ hBuA hdeq => ?_)
          · have hOS5 := ownedStateRetC_borrow hOS4 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5
            refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 _ hOS6 hm6 =>
              castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 _ hOS7 hm7 =>
                hCleanErr H7 head fd fs fc fCapB fvPtrs Δcur ec m7 hOS7 hnoneF hm7
          · have hOS5 : OwnedStateC S0 H0 H5 (ds :: loc2) :=
              ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS4 (fun _ => withRootsC_left)
                (fun _ hx => withRootsC_mem hx) hfDs
            have hde5 := liveExprIn_mono_on hfDs.1.1 (withRootsC_closed H4 S0 loc2)
              (withRootsC_left hSe) hde4
            have hdD5 := liveExprIn_mono_on hfDs.1.1 (withRootsC_closed H4 S0 loc2)
              (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdD4
            have hrel5 := listRel_liveExpr_mono_on hfDs.1.1 (withRootsC_closed H4 S0 loc2)
              (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hp)))) hrel4
            have hbind5 := liveLamBindersIn_mono_on hfDs.1.1 (withRootsC_closed H4 S0 loc2)
              (fun _ _ hS h => liveExprIn_mono_on hfDs.1.1 (withRootsC_closed H4 S0 loc2) hS h)
              hHead2 hbind4
            refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 hle6 hOS6 hm6 => ?_
            have hde6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _)
              (withRootsC_left hSe) hde5
            have hdD6 := liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _)
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              hdD5
            have hrel6 := listRel_liveExpr_mono_on hle6 (withRootsC_closed H5 S0 _)
              (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel5
            have hbind6 := liveLamBindersIn_mono_on hle6 (withRootsC_closed H5 S0 _)
              (fun _ _ hS h => liveExprIn_mono_on hle6 (withRootsC_closed H5 S0 _) hS h)
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) hbind5
            refine castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 hle7 hOS7 hm7 => ?_
            have hde7 := liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _)
              (withRootsC_left hSe) hde6
            have hdD7 := liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _)
              (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdD6
            have hrel7 := listRel_liveExpr_mono_on hle7 (withRootsC_closed H6 S0 _)
              (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hp)))) hrel6
            have hbind7 := liveLamBindersIn_mono_on hle7 (withRootsC_closed H6 S0 _)
              (fun _ _ hS h => liveExprIn_mono_on hle7 (withRootsC_closed H6 S0 _) hS h)
              (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self)))) hbind6
            exact hafterChk H7 A' uA m7 hOS7 hm7 hbind7 hde7 hdD7 hrel7 htrD hBuA
              (.defeq hBw hdeq hADt) ⟨fun _ => hLvlDomBody.2, fun hc => by cases hc⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨⟨v', T, htrL, hvT⟩, hSB⟩ := hpre.2 rfl
        cases htrL with | @lam _ _ _ _ _ A' b' htrDom htrBody =>
        obtain ⟨uA, B', hBuA, hAT, hbT⟩ := hmI.lam_inv hvT
        have htrD : TrExprCastB InBound bud env oc lkenv lps v Δcur dE A' := by
          have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
            (by simpa [lamBsV] using hdomBvr) htrDom
          simpa [Δcur, dE, lamBsV, lamFvs, List.map_map, Function.comp_def] using h
        have hATc : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx A' (.sort uA) := by
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT
        exact hafterChk H3 A' uA m3 hOS3 hm3 hbind3 hde3 hdD3 hrel3 htrD hBuA hATc
          ⟨(fun hc => by cases hc), fun _ => ⟨⟨b', B', htrBody, hbT⟩, hSB.2⟩⟩
    · rw [ite_eq_right ht6]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := lamPeelC_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hlam⟩ := hE0Lam; rw [hlam] at hEq; subst hEq
        exact ht6 (hlamT nm d b bi rfl)
      exact inferLambdaExit_castB hl hmI hext hfp0 hSh0 hrest hInferCore hQ hOS hnoneF hm1
        hbind hdisj0 hde hbvr hnd hfresh hrel hpeel hbsNe hpre

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_lambda_realizes` (`SF-D4a`)**:
walks `leanTcInferLambdaSpec` + `leanTcInferLambdaLoop` directly over 19-rule `IsDefEqCastB`,
`TrExprCastB`, `TcCheckRuleCastB19`, `LkExprLevelsBound`/`LkExprSortBound`, and `SF-C2`-aligned
RC ownership (`LiveFootprint`/`BorrowStepH`/`FreshOwnedH`). -/
theorem infer_lambda_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e0 io nm dom body bi m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e0 (.lam nm dom body bi))
    (hlc : lkExprLC (.lam nm dom body bi))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.lam nm dom body bi))
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hEnsureSort : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLambdaSpec]
  have ⟨_, hnd0, hheadL⟩ := hl.invH_wf hm
  let S0 := withRootsC H S [hl.headOf Fr, e0]
  have hfp0 : LiveFootprint H S0 := liveFootprint_withRootsC hfp (LkHeapLeOn.refl S H) hnd0
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hheadL
      · rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hde
  have hSh0 : S0 (hl.headOf Fr) := withRootsC_mem List.mem_cons_self
  have hSe0 : S0 e0 := withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  refine castB_rd64 (hl.inv_ptrs hm).1 <|
    castBLctxSave hl hext hfp0 hSh0 hm fun sn H1 m1 hb1 hfr1 _ hm1 hrest => ?_
  have hm1' : invH H1 (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) 0#64 0#64 0) (hl.headOf Fr)
      (u64VecMem 0#64 0#64 0#64 0 [] ⋆ emp))
      ⟨vLCtxOfBinders (lamBsV []) ++ Δ.entries⟩ lps k m1 := by
    rw [allocMapAdd_zero]
    have h1 := hl.invH_frUpd_id.mpr hm1
    have h2 := hl.invH_frUpd_congr (Q := u64VecMem 0#64 0#64 0#64 0 [] ⋆ emp)
      (fun _ hP => by have t := u64VecMem_empty_intro hP; rw [sep_comm] at t; exact t) h1
    simpa [lamBsV, vLCtxOfBinders] using h2
  have hOS1 : OwnedStateC S0 H H1 ([] ++ [hl.headOf Fr]) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := []) (ownedStateC_refl S0 H)
      (fun _ hp => hp) (fun _ hx => by cases hx) hfr1
  have hde1 := liveExprIn_mono_on hb1.1 hfp0.1 hSe0 hde
  exact ⟨lamDepth (.lam nm dom body bi) + 1,
    inferLambdaLoop_castB hl hmI hext hfp0 hSh0 hrest hInferCore hEnsureSort
      (fun ok r err H' m' hb' hm' hok =>
        hQ ok r err H' m' (borrowStepH_anti (fun _ => withRootsC_left) hb') hm' fun h =>
          let ⟨hf, hp⟩ := hok h; ⟨freshOwnedH_anti (fun _ => withRootsC_left) hf, hp⟩)
      ⟨nm, dom, body, bi, rfl⟩ (lamDepth (.lam nm dom body bi) + 1) H1 (hl.headOf Fr) e0
      0#64 0#64 0#64 0 (.lam nm dom body bi) [] [] m1 (Nat.lt_succ_self _) hOS1
      (fun h => (h rfl).elim) hSe0 hm1' rfl (fun _ h => by cases h) hde1
      (by simp [show (LkExpr.lam nm dom body bi).structLooseBVarRange = 0 from hlc]) .nil
      (fun _ h => by cases h) .nil .nil (by simpa [lamBsV, vLCtxAnonOfBinders] using hpre)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_lambda_castB_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLam
