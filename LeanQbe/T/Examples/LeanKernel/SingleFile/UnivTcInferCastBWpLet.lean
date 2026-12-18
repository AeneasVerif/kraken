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
# 19-Rule `IsDefEqCastB` Polymorphic-`Frame` `infer_let` Proof (`UnivTcInferCastBWpLet`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` proof of `leanTcInferLetSpec` +
`leanTcInferLetLoop` directly on 19-rule `IsDefEqCastB`, `TrExprCastB`, `TcCheckRuleCastB19`,
`LkExprLevelsBound`/`LkExprSortBound`, polymorphic `Frame : Type`, literal `LiveExprIn`, and
`SF-C2`-aligned `LiveFootprint`/`BorrowStepH`/`FreshOwnedH`/`OwnedStateRetC`/`LctxPushOwnedC`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLet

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
    throwError "SingleFile.UnivTcInferCastBWpLet leaked arch imports: {arch.toList}"

local macro "ecallE" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem lkMkPiLetPure_bvr_le (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      ds.length ≤ fvs.length →
      (∀ d ∈ ds, d.2.1.structLooseBVarRange = 0 ∧ d.2.2.structLooseBVarRange = 0) →
      acc.structLooseBVarRange ≤ fvs.length →
      (lkMkPiLetPure r1E fvs ds acc).structLooseBVarRange ≤ fvs.length - ds.length
  | [], acc, _, _, hacc => by simpa [lkMkPiLetPure] using hacc
  | (un, ty, val) :: rest, acc, hle, hds, hacc => by
    simp only [lkMkPiLetPure]
    have hrest := lkMkPiLetPure_bvr_le r1E fvs rest acc (by simp at hle; omega)
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have htv := hds (un, ty, val) List.mem_cons_self
    simp only [List.length_cons] at hle ⊢
    split
    · simp only [LkExpr.structLooseBVarRange, Nat.max_le]
      have h1 := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
        (e := ty) (off := 0) (by rw [htv.1]; omega)
      have h2 := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
        (e := val) (off := 0) (by rw [htv.2]; omega)
      simp only [List.length_take, Nat.zero_add] at h1 h2
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rename_i hnb
      have hlow := lkExpr_lowerLooseBVarsPure_deadLet_bvr (s := 0)
        (k := fvs.length - (rest.length + 1)) (Bool.eq_false_iff.mpr hnb) (by omega)
      simpa using hlow

private abbrev LetB := LkName × LkName × LkExpr × LkExpr × VExpr × VExpr
private def letBsV (bs : List LetB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlet x.2.2.2.2.1 x.2.2.2.2.2)
private def letFvs (bs : List LetB) : List LkExpr := bs.map fun x => .fvar x.1
private def letRec (bs : List LetB) : List (LkName × LkName × LkExpr × LkExpr) :=
  bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
private def letDepth : LkExpr → Nat
  | .letE _ _ _ b _ => letDepth b + 1
  | _ => 0

private theorem letBsV_toVCtx (bs : List LetB) (Δ0 : VLCtx) :
    vLCtxToVCtx (vLCtxOfBinders (letBsV bs) ++ Δ0.entries) = Δ0.toVCtx := by
  rw [vLCtxToVCtx_append, VLCtx.toVCtx]
  suffices h : vLCtxToVCtx (vLCtxOfBinders (letBsV bs)) = [] by rw [h, List.nil_append]
  unfold vLCtxOfBinders letBsV; rw [← List.map_reverse, List.map_map]
  generalize bs.reverse = bsR
  induction bsR with | nil => rfl | cons _ _ ih => exact ih

private theorem letBsV_anon_toVCtx (bs : List LetB) (Δ0 : VLCtx) :
    vLCtxToVCtx (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) = Δ0.toVCtx := by
  rw [vLCtxToVCtx_append, ← vLCtxToVCtx_ofBinders, ← vLCtxToVCtx_append, letBsV_toVCtx]

private inductive LetPeelC (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ0 : VLCtx) (e0E : LkExpr) :
    List LetB → LkExpr → Prop where
  | nil : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E [] e0E
  | snoc {bs : List LetB} {fid nm : LkName} {tyE valE bodyE : LkExpr} {nd : Bool}
      {ty' val' : VExpr} {uTy : VLevel} :
      LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs (.letE nm tyE valE bodyE nd) →
      (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0 →
      (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0 →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ tyE ty' →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ valE val' →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (tyE.instantiatePure 0 (letFvs bs) true) ty' →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (valE.instantiatePure 0 (letFvs bs) true) val' →
      InBound (uTy.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx ty' (.sort uTy) →
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx val' ty' →
      LetPeelC InBound bud env oc lkenv lps v Δ0 e0E
        (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')]) bodyE

private theorem letPeelC_nil_eq {InBound bud env oc lkenv lps v Δ0 e0E eE}
    (h : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List LetB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem letPeelC_decls {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hp : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ (j : Nat) (_hj : j < bs.length),
      let bsJ := letBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧ bs[j].2.2.2.1.structLooseBVarRange = 0 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.1 bs[j].2.2.2.2.1 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.2.1 bs[j].2.2.2.2.2 ∧
      (∃ uJ, InBound (uJ.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx bs[j].2.2.2.2.1 (.sort uJ)) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx bs[j].2.2.2.2.2 bs[j].2.2.2.2.1 := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm tyE valE bodyE nd ty' val' uTy _ htb hvb _ _ htC hvC hBuTy htT hvT ih =>
    intro j hj; simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < bs.length
    · have htake : (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')]).take j = bs.take j :=
        List.take_append_of_le_length (Nat.le_of_lt hlt)
      have hget : (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')])[j] = bs[j] :=
        List.getElem_append_left hlt
      simpa only [htake, hget] using ih j hlt
    · have hjEq : j = bs.length := by omega
      subst hjEq
      have htake : (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')]).take bs.length = bs := by simp
      have hget : (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')])[bs.length] =
          (fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
            valE.instantiatePure 0 (letFvs bs) true, ty', val') := by simp
      simpa only [htake, hget] using ⟨htb, hvb, htC, hvC, ⟨uTy, hBuTy, htT⟩, hvT⟩

private theorem letPeelC_wrap {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hp : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ {e'},
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ0 e0E e' ∧
      (∀ x tl, bs = x :: tl → ∃ b0 nd0 u0,
        e0E = .letE x.2.1 x.2.2.1 x.2.2.2.1 b0 nd0 ∧
        TrExprCastB InBound bud env oc lkenv lps v Δ0 x.2.2.1 x.2.2.2.2.1 ∧
        TrExprCastB InBound bud env oc lkenv lps v Δ0 x.2.2.2.1 x.2.2.2.2.2 ∧
        InBound (u0.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx x.2.2.2.2.1 (.sort u0) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx x.2.2.2.2.2 x.2.2.2.2.1 ∧
        TrExprCastB InBound bud env oc lkenv lps v
          (Δ0.pushLet none x.2.2.2.2.1 x.2.2.2.2.2) b0 e') := by
  induction hp with
  | nil =>
    intro e' htr
    exact ⟨by simpa [letBsV, vLCtxAnonOfBinders] using htr, fun _ _ h => by cases h⟩
  | @snoc bs fid nm tyE valE bodyE nd ty' val' uTy hprev _ _ htO hvO _ _ hBuTy htT hvT ih =>
    intro e' htr
    have hctx : vLCtxAnonOfBinders (letBsV (bs ++ [(fid, nm,
        tyE.instantiatePure 0 (letFvs bs) true, valE.instantiatePure 0 (letFvs bs) true,
        ty', val')])) ++ Δ0.entries =
        (none, .vlet ty' val') :: (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) := by
      simp [letBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr
    have htTa : HasTypeCastB InBound bud env oc lps.length v
        (VLCtx.toVCtx ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩) ty' (.sort uTy) := by
      simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using htT
    have hvTa : HasTypeCastB InBound bud env oc lps.length v
        (VLCtx.toVCtx ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩) val' ty' := by
      simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using hvT
    have htrL : TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ (.letE nm tyE valE bodyE nd) e' :=
      .letE htO hvO hBuTy htTa hvTa htr
    obtain ⟨htr0, hhd⟩ := ih htrL
    refine ⟨htr0, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (letPeelC_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have ht0 : tyE.instantiatePure 0 (letFvs []) true = tyE := lkExpr_instantiatePure_nil _ _ _
      have hv0 : valE.instantiatePure 0 (letFvs []) true = valE := lkExpr_instantiatePure_nil _ _ _
      simp only [letBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at htO hvO htr
      exact ⟨bodyE, nd, uTy, by rw [ht0, hv0, he0Eq], by simpa [ht0] using htO,
        by simpa [hv0] using hvO, hBuTy, htT, hvT, htr⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      exact hhd y rest rfl

private theorem mkPiLetPureC_sound {InBound bud env oc lkenv lps v Δ0 r1E r1'} (bs : List LetB)
    (hnd : (bs.map Prod.fst).Nodup) (hr1Bvr : r1E.structLooseBVarRange = 0)
    (htrR1 : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ r1E r1')
    (hdecls : ∀ (j : Nat) (_hj : j < bs.length),
      let bsJ := letBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧ bs[j].2.2.2.1.structLooseBVarRange = 0 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.1 bs[j].2.2.2.2.1 ∧
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩
        bs[j].2.2.2.1 bs[j].2.2.2.2.2 ∧
      (∃ uJ, InBound (uJ.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx bs[j].2.2.2.2.1 (.sort uJ)) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx bs[j].2.2.2.2.2 bs[j].2.2.2.2.1) :
    let fvs := letFvs bs
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let resE := lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)
    resE.structLooseBVarRange = 0 ∧ TrExprCastB InBound bud env oc lkenv lps v Δ0 resE r1' := by
  let fvs := letFvs bs; let bsV := letBsV bs
  have hndV : (bsV.map Prod.fst).Nodup := by
    simpa [bsV, letBsV, List.map_map, Function.comp_def] using hnd
  have htrAbs0 : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (r1E.abstractPure 0 fvs) r1' := by
    have h := trExprCastB_abstract_fvars hndV hr1Bvr htrR1
    simpa [bsV, letBsV, fvs, letFvs, List.map_map, Function.comp_def] using h
  have hresBvr : (lkMkPiLetPure r1E fvs (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
      (r1E.abstractPure 0 fvs)).structLooseBVarRange = 0 := by
    have h1 := lkMkPiLetPure_bvr_le r1E fvs (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
      (r1E.abstractPure 0 fvs) (by simp [fvs, letFvs])
      (fun d hd => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨(hdecls j hj).1, (hdecls j hj).2.1⟩)
      (by simpa using lkExpr_abstractPure_bvr_le (fvs := fvs) (e := r1E) (off := 0) (by omega))
    simp only [fvs, letFvs, List.length_map, Nat.sub_self] at h1
    exact Nat.le_zero.mp h1
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      let prefV := letBsV (bs.take idx); let suff := bs.drop idx
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
        (lkMkPiLetPure r1E fvs (suff.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 fvs)) r1' := by
    intro k; induction k with
    | zero =>
      intro _; simpa [Nat.sub_zero, List.take_length, List.drop_length, lkMkPiLetPure] using htrAbs0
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
      have htrNext := ih (by omega)
      have hdec := hdecls (bs.length - (m + 1)) hlt
      let x := bs[bs.length - (m + 1)]'hlt
      let prefV := letBsV (bs.take (bs.length - (m + 1)))
      have hndP : (prefV.map Prod.fst).Nodup := by
        have h1 : prefV.map Prod.fst = (bs.map Prod.fst).take (bs.length - (m + 1)) := by
          simp [prefV, letBsV, List.map_map, Function.comp_def, List.map_take]
        rw [h1]
        have hsp := List.take_append_drop (bs.length - (m + 1)) (bs.map Prod.fst)
        rw [← hsp] at hnd; exact (List.nodup_append.mp hnd).1
      have hfTake : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
        simp [prefV, letBsV, fvs, letFvs, List.map_map, Function.comp_def, List.map_take]
      have htrTy : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2.1 := by
        rw [← hfTake]; exact trExprCastB_abstract_fvars hndP hdec.1 hdec.2.2.1
      have htrVal : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2.2 := by
        rw [← hfTake]; exact trExprCastB_abstract_fvars hndP hdec.2.1 hdec.2.2.2.1
      have hpush : vLCtxAnonOfBinders (letBsV (bs.take (bs.length - m))) ++ Δ0.entries =
          (none, .vlet x.2.2.2.2.1 x.2.2.2.2.2) :: (vLCtxAnonOfBinders prefV ++ Δ0.entries) := by
        rw [htake]
        simp only [letBsV, vLCtxAnonOfBinders, prefV, x, List.map_append, List.map_cons,
          List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
      dsimp only at htrNext; rw [hpush] at htrNext
      have hlenEq : fvs.length - ((bs.drop (bs.length - m)).length + 1) =
          bs.length - (m + 1) := by simp [fvs, letFvs]; omega
      simp only [hdrop, List.map_cons, lkMkPiLetPure, List.length_map, hlenEq]
      split
      · obtain ⟨uJ, hBuJ, htT⟩ := hdec.2.2.2.2.1
        have htT' : HasTypeCastB InBound bud env oc lps.length v
            (VLCtx.toVCtx ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩) x.2.2.2.2.1 (.sort uJ) := by
          simpa [VLCtx.toVCtx, prefV, letBsV_anon_toVCtx] using htT
        have hvT' : HasTypeCastB InBound bud env oc lps.length v
            (VLCtx.toVCtx ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩) x.2.2.2.2.2 x.2.2.2.2.1 := by
          simpa [VLCtx.toVCtx, prefV, letBsV_anon_toVCtx] using hdec.2.2.2.2.2
        exact .letE htrTy htrVal hBuJ htT' hvT' htrNext
      · rename_i hnb
        exact trExprCastB_lowerLooseBVars_deadLet (Bool.eq_false_iff.mpr hnb) htrNext
  exact ⟨hresBvr,
    by simpa [Nat.sub_self, List.take_zero, List.drop_zero, letBsV, vLCtxAnonOfBinders] using
      hwalk bs.length (Nat.le_refl _)⟩

private theorem inferLetExit_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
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
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k m)
    (hbind : LiveLetBindersIn LiveExprIn H (hl.headOf Fr) (letRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde : LiveExprIn H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrel : ListRel (LiveExprIn H) fvPtrs (letFvs bs))
    (hpeel : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ io eE) :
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
                (fun r1 => inferLctxMkPi Γc rt tc fs fd r1 1#32
                  (fun ec => cDec Γc rt r1 (cDec Γc rt r0
                    (cDec Γc rt body (clean fd fs (false, 0#64, ec, ())))))
                  (fun res => cDec Γc rt r1 (cDec Γc rt r0
                    (cDec Γc rt body (clean fd fs (true, res, 0#32, ()))))))) m2))) m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  let loc0 := fvPtrs ++ [head]
  have hndV : ((letBsV bs).map Prod.fst).Nodup := by
    simpa [letBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
  have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
  have hCleanErr : ∀ H' ec m', OwnedStateC S0 H0 H' loc0 →
      invH H' (hl.frUpd Fr (allocMapAdd ext0 fd fc fCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' ec m' hOS' hm' =>
      castBObjVecFreeOwned hl hext hfp0 hnoneF hm' hOS' fun H1 m1 _ hOS1 hm1 =>
        castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
          hQ false 0#64 ec H2 m2 (ownedStateC_to_borrow hOS2) (hl.invH_frUpd_id.mp hm2)
            fun hc => by cases hc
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
  have hbind2 := liveLetBindersIn_mono_on hb2.1 (withRootsC_closed H S0 loc0)
    (fun _ _ hS h => liveExprIn_mono_on hb2.1 (withRootsC_closed H S0 loc0) hS h)
    (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hbind
  refine castBAdoptExpr hl hext hm2
    (fun ec H3 m3 hext3 hm3 => hCleanErr H3 ec m3 (ownedStateRetC_heapExt hOS2b hext3) hm3)
    fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (letFvs bs) true
  obtain ⟨hfB2, hdB2⟩ := hbRaw hbRaw0
  have hOS2 : OwnedStateC S0 H0 H2 (bRaw :: loc0) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) hfB2
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur io bE := by
    have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    refine ⟨fun hio => ?_, fun hio => ?_⟩
    · simpa [bE, hf] using lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) (hpre.1 hio)
    · obtain ⟨⟨e', T, htrE, hET⟩, hSB⟩ := hpre.2 hio
      have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
        (by simpa [letBsV] using hbvr) htrE
      refine ⟨⟨e', T, by simpa [Δcur, bE, letBsV, letFvs, List.map_map, Function.comp_def] using h,
        by simpa [Δcur, VLCtx.toVCtx, letBsV_toVCtx, letBsV_anon_toVCtx] using hET⟩, ?_⟩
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
  have hdB3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (withRootsC_mem List.mem_cons_self) hdB2
  have hrel3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel2
  have hbind3 := liveLetBindersIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ _ hS h => liveExprIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1) hS h)
    (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hbind2
  dsimp only
  by_cases hok : okR0 = false
  · rw [ite_eq_left hok]
    exact castBDecOwned hl hext hfp0 hm3 hOS3b fun H4 m4 _ hOS4 hm4 =>
      hCleanErr H4 errR0 m4 hOS4 hm4
  · rw [ite_eq_right hok]
    obtain ⟨hfR0, r0E, e', r0', uR, hdr0, hr0Bvr, _, htrB, htrR0, he'R0, hBuR, hr0U⟩ :=
      hr0 (bool_ne_false hok)
    have hOS3 : OwnedStateC S0 H0 H3 (r0 :: loc1) :=
      ownedStateC_push_fresh (loc1 := []) (loc2 := loc1) hOS2 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) hfR0
    let loc2 := r0 :: loc1
    have hnd3 := (hl.invH_wf hm3).2.1
    have hheadL3 := hl.invH_frUpd_head_live hm3
    have hfpCur2 : LiveFootprint H3 (withRootsC H3 S0 loc2) :=
      liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdr0
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdB3
          · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel3 x)
              (fun h => by rw [List.mem_singleton.mp h]; exact hheadL3)
    ecallE hext hl.cheapBeta_ok H3 (withRootsC H3 S0 loc2) _ Δcur lps k r0 r0E r0' uR m3 _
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
    have hbind4 := liveLetBindersIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2)
      (fun _ _ hS h => liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc2) hS h)
      (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self)))) hbind3
    refine castBAdoptExpr hl hext hm4 (fun ec H5 m5 hext5 hm5 => ?_) fun hr10 => ?_
    · refine castBDecOwned hl hext hfp0 hm5 (ownedStateRetC_heapExt hOS4b hext5)
        fun H6 m6 _ hOS6 hm6 =>
          castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 _ hOS7 hm7 =>
            hCleanErr H7 ec m7 hOS7 hm7
    · obtain ⟨hfR1, r1E, r1', hdr1, hr1Bvr, htrR1, hdeq⟩ := hr1 hr10
      have hOS4 : OwnedStateC S0 H0 H4 (r1Raw :: loc2) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS3 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfR1
      have he'R1 : HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx e' r1' :=
        hctxEq ▸ IsDefEqCastB.defeq hBuR hdeq he'R0
      have hr1U : HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx r1' (.sort uR) :=
        hctxEq ▸ IsDefEqCastB.refl_r hdeq
      have htrOrig : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' := by
        have habs := trExprCastB_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
          simp [letBsV, letFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      obtain ⟨htr0, hhd⟩ := letPeelC_wrap hpeel htrOrig
      obtain ⟨hresBvr, htrRes⟩ := mkPiLetPureC_sound bs hnd hr1Bvr htrR1 (letPeelC_decls hpeel)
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
      ecallE hext hl.mkPiLet_ok H4 (withRootsC H4 S0 loc3) Fr (allocMapAdd ext0 fd fc fCapB) head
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
        ecallE hext hl.validateFvars_ok H5 Fr (allocMapAdd ext0 fd fc fCapB) head emp Δcur lps k
          fd fs fc fCapB fvPtrs (letFvs bs) m5 _ hm5 hrel5 fun okV m6 hm6 => ?_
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
                  hCleanErr H10 ec m10 hOS10 hm10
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
          obtain ⟨b0, nd0, u0, he0, hd0, hv0, hBu0, hD0T, hV0T, htrB0⟩ := hhd x tl hcons
          have htrRes' : TrExprCastB InBound bud env oc lkenv lps v Δ0
              (lkMkPiLetPure r1E (bs.map fun y => .fvar y.1)
                (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
                (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))) r1' := htrRes
          have hresBvr' : lkExprLC (lkMkPiLetPure r1E (bs.map fun y => .fvar y.1)
              (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
              (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))) := hresBvr
          refine ⟨_, e', r1', uR, hdRes10, hresBvr', ?_, htr0, htrRes', he'R1, hBuR, hr1U⟩
          rw [he0]; exact .letE hd0 hv0 hBu0 hD0T hV0T htrB0 htrRes' he'R1

private theorem inferLetPushBinder_castB
    {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H6 Fr head k Δ0 lps sn io e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw ty' val' uTy fvPtrs bs m6 n} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSh0 : S0 (hl.headOf Fr)) (hSe : S0 e)
    (hrest : ∀ H' ext' head' P' Δ' k' m' (S' : BitVec 64 → Prop),
      HeapClosed H0 S' → S' (hl.headOf Fr) → LkHeapLeOn S' H0 H' →
      invH H' (hl.frUpd Fr ext' head' P') Δ' lps k' m' →
      LkLiveObjAtH H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ0 lps k' m'')
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ0 lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS6 : OwnedStateC S0 H0 H6 (valRaw :: tyRaw :: fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → hl.extOf Fr fd = none)
    (hm6 : invH H6 (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
      (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp))
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k m6)
    (hbind6 : LiveLetBindersIn LiveExprIn H6 (hl.headOf Fr) (letRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde6 : LiveExprIn H6 e (.letE nm tyE valE bodyE nd))
    (hdT6 : LiveExprIn H6 tyRaw (tyE.instantiatePure 0 (letFvs bs) true))
    (hdV6 : LiveExprIn H6 valRaw (valE.instantiatePure 0 (letFvs bs) true))
    (hrel6 : ListRel (LiveExprIn H6) fvPtrs (letFvs bs))
    (htyBvr : tyE.structLooseBVarRange ≤ bs.length)
    (hvalBvr : valE.structLooseBVarRange ≤ bs.length)
    (hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1)
    (htBvr : (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hvBvr : (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hnd : (bs.map Prod.fst).Nodup)
    (hfrT : ∀ p ∈ bs, lkExprNoFVar p.1 tyE) (hfrV : ∀ p ∈ bs, lkExprNoFVar p.1 valE)
    (hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE)
    (hpeel : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs (.letE nm tyE valE bodyE nd))
    (htrT : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ (tyE.instantiatePure 0 (letFvs bs) true) ty')
    (htrV : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ (valE.instantiatePure 0 (letFvs bs) true) val')
    (hBuTy : InBound (uTy.eval v))
    (htyT : HasTypeCastB InBound bud env oc lps.length v
      (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx ty' (.sort uTy))
    (hvalT : HasTypeCastB InBound bud env oc lps.length v
      (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx val' ty')
    (hbodyPre : TcInferPreCastB19 InBound bud env oc lkenv lps v
      ⟨(none, .vlet ty' val') :: vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ io bodyE)
    (hNext : ∀ (H : LkHeapMap) (head' eb d' c' : BitVec 64) (fCapB' : Nat)
      (fvPtrs' : List (BitVec 64)) (bs' : List LetB) (m : Mem 64),
      OwnedStateC S0 H0 H (fvPtrs' ++ [head']) → (c' ≠ 0#64 → hl.extOf Fr d' = none) → S0 eb →
      invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) d' c' fCapB') head'
        (u64VecMem d' (fs + 1#64) c' fCapB' fvPtrs' ⋆ emp))
        ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ lps k m →
      LiveLetBindersIn LiveExprIn H (hl.headOf Fr) (letRec bs') head' →
      (∀ p ∈ bs', ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      LiveExprIn H eb bodyE → bodyE.structLooseBVarRange ≤ bs'.length →
      (bs'.map Prod.fst).Nodup → (∀ p ∈ bs', lkExprNoFVar p.1 bodyE) →
      ListRel (LiveExprIn H) fvPtrs' (letFvs bs') →
      LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs' bodyE →
      TcInferPreCastB19 InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries⟩ io bodyE →
      leanTcInferLetLoop Γc rt tc st (hl.headOf Fr) sn io Q n eb d' (fs + 1#64) c' m) :
    let sh := hl.headOf Fr
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cGet Γc e 0#32 (fun ln =>
    cCall1 Γc "lk_lctx_mk_ldecl_fresh" inferT6 i64
      (rt, tc + 8#64, st + 24#64, ln, tyRaw, valRaw, ()) (fun fvRaw =>
        mAdoptExpr Γc tc fvRaw
          (fun ec => cDec Γc rt valRaw (cDec Γc rt tyRaw
            (clean fd fs (false, 0#64, ec, ()))))
          (fun fv => inferObjVecPush Γc rt fd fs fc fv
            (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
              cDec Γc rt valRaw (cDec Γc rt tyRaw
                (clean d' s' (false, 0#64, ec, ()))))))
            (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 3#32 (fun eb =>
              cDec Γc rt valRaw (cDec Γc rt tyRaw
                (leanTcInferLetLoop Γc rt tc st sh sn io Q n eb d' s' c')))))))) m6 := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  let tE := tyE.instantiatePure 0 (letFvs bs) true
  let vE := valE.instantiatePure 0 (letFvs bs) true
  have hndV : ((letBsV bs).map Prod.fst).Nodup := by
    simpa [letBsV, List.map_map, Function.comp_def] using hnd
  have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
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
  have htOrig : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ tyE ty' := by
    have habs := trExprCastB_abstract_fvars hndV htBvr htrT
    have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := tyE) (off := 0)
      (by simpa using htyBvr) (fun id hid => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrT p hp)
    have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
      simp [letBsV, letFvs, List.map_map, Function.comp_def]
    have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
  have hvOrig : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ valE val' := by
    have habs := trExprCastB_abstract_fvars hndV hvBvr htrV
    have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := valE) (off := 0)
      (by simpa using hvalBvr) (fun id hid => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrV p hp)
    have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
      simp [letBsV, letFvs, List.map_map, Function.comp_def]
    have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
  ecallE hext hl.ctorGet_ok H6 _ Δcur lps k e (.letE nm tyE valE bodyE nd) 0#32 m6 _ hm6 hde6
    (Or.inl rfl) fun ln m7 hm7 _ _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
  let loc6 := valRaw :: tyRaw :: fvPtrs ++ [head]
  have hnd6 := (hl.invH_wf hm7).2.1
  have hheadL6 := hl.invH_frUpd_head_live hm7
  have hfpCur6 : LiveFootprint H6 (withRootsC H6 S0 loc6) :=
    liveFootprint_withRootsC hfp0 hOS6.1 hnd6 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveExprIn_liveObjAtH hdV6
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdT6
        · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel6 x)
            (fun h => by rw [List.mem_singleton.mp h]; exact hheadL6)
  ecallE hext hl.mkLdeclFresh_ok H6 (withRootsC H6 S0 loc6) Fr (allocMapAdd ext0 fd fc fCapB) head
    (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp) Δcur lps k ln tyRaw valRaw nm tE vE ty' val' uTy e
    (.letE nm tyE valE bodyE nd) m7 _ hfpCur6 hm7 (hln rfl nm tyE valE bodyE nd rfl) hdT6 hdV6
    htrT htrV hBuTy htyT hvalT hde6 fun fvRaw H8 m8 hfv0 hfvNe => ?_
  dsimp only [mAdoptExpr]
  by_cases h0 : fvRaw = 0#64
  · rw [ite_eq_left h0]
    obtain ⟨hb8, hm8⟩ := hfv0 h0
    have hOS8b := ownedStateRetC_borrow hOS6 (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb8
    refine castBFail hl hext hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hext9 hm9 =>
        castBDecOwned hl hext hfp0 hm9 (ownedStateRetC_heapExt hOS8b hext9)
          fun H10 m10 _ hOS10 hm10 =>
          castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
            hCleanErr H11 head fd fs fc fCapB fvPtrs Δcur ec m11 hOS11 hnoneF hm11
  · rw [ite_eq_right h0]
    obtain ⟨fid, head', dp, idxp, fidp, unp, typ, valp, idx, hpPush, hm8', hc8, hdc8, hi8, hf8,
      hu8, ht8', hv8', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
    have hde8 := liveExprIn_mono_on hpPush.1.1.to_on (heapClosed_true H6) trivial hde6
    have hrel8 := listRel_liveExpr_mono_on hpPush.1.1.to_on (heapClosed_true H6)
      (fun _ _ => trivial) hrel6
    have hbind8 := liveLetBindersIn_mono_on hpPush.1.1.to_on (heapClosed_true H6)
      (fun _ _ _ h => liveExprIn_mono_on hpPush.1.1.to_on (heapClosed_true H6) trivial h) trivial
      hbind6
    have hOS8_fail : OwnedStateC S0 H0 H8 (fvRaw :: valRaw :: tyRaw :: fvPtrs ++ [head']) := by
      simpa [List.append_assoc] using
        ownedStateC_lctx_push (loc1 := []) (loc2 := valRaw :: tyRaw :: fvPtrs)
          (by simpa [List.append_assoc] using hOS6) (fun _ => withRootsC_left)
          (fun x hx => by
            simp only [List.nil_append] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact withRootsC_mem List.mem_cons_self
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ hx))))
          hpPush
    have hOS8_ok : OwnedStateC S0 H0 H8 (valRaw :: tyRaw :: (fvPtrs ++ [fvRaw]) ++ [head']) := by
      simpa [List.append_assoc] using
        ownedStateC_lctx_push (loc1 := valRaw :: tyRaw :: fvPtrs) (loc2 := [])
          (by simpa [List.append_assoc] using hOS6) (fun _ => withRootsC_left)
          (fun x hx => by
            simp only [List.append_nil] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact withRootsC_mem List.mem_cons_self
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ hx))))
          hpPush
    let bs' : List LetB := bs ++ [(fid, nm, tE, vE, ty', val')]
    have hΔ' : Δcur.pushLet (some fid) ty' val' =
        ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ := by
      simp [Δcur, bs', letBsV, vLCtxOfBinders, VLCtx.pushLet, List.reverse_append]
    rw [hΔ'] at hm8'
    let loc8 := valRaw :: tyRaw :: fvPtrs ++ [head']
    have ⟨hwf8, hnd8, _⟩ := hl.invH_wf hm8'
    have hfp8 : LiveFootprint H8 (withRootsC H8 S0 loc8) := by
      simpa [loc8, List.append_assoc] using ownedStateRetC_tail_liveFootprint hfp0 hnd8 hOS8_fail
    have hDropFv : LkDecDropSafe H8 (withRootsC H8 S0 loc8) fvRaw := by
      simpa [loc8, List.append_assoc] using ownedStateRetC_head_dropSafe hfp0 hwf8 hnd8 hOS8_fail
    refine castBObjVecPush hl hext (S := withRootsC H8 S0 loc8) hnoneF hfp8 hDropFv hm8'
      (fun H9 m9 hst9 hm9 => ?_) (fun d' c' cB' m9 hdn' hm9 => ?_)
    · have ⟨hwf9, hnd9, _⟩ := hl.invH_wf hm9
      have hOS9 := ownedStateRetC_pop_dec hwf8 hnd8 hwf9 hnd9 hOS8_fail
        (by simpa [loc8, List.append_assoc] using hst9)
      have hOS9s := ownedStateC_push_scalar (loc1 := []) (loc2 := loc8) (o := 1#64)
        (Or.inr (by decide)) hOS9
      refine castBDecOwned hl hext hfp0 hm9 hOS9s fun H10 m10 _ hOS10 hm10 =>
        castBFail hl hext hm10 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H11 m11 hext11 hm11 =>
            castBDecOwned hl hext hfp0 hm11 (ownedStateRetC_heapExt hOS10 hext11)
              fun H12 m12 _ hOS12 hm12 =>
                castBDecOwned hl hext hfp0 hm12 hOS12 fun H13 m13 _ hOS13 hm13 =>
                  hCleanErr H13 head' fd fs fc fCapB fvPtrs _ ec m13 hOS13 hnoneF hm13
    · have hrel8' : ListRel (LiveExprIn H8) (fvPtrs ++ [fvRaw]) (letFvs bs') := by
        simp only [bs', letFvs, List.map_append, List.map_singleton]
        exact listRel_append hrel8 (.cons hdfv .nil)
      have hbind8' : LiveLetBindersIn LiveExprIn H8 sh (letRec bs') head' := by
        have hrev : letRec bs' = (fid, nm, tE, vE) :: letRec bs := by
          simp [bs', letRec, List.reverse_append]
        rw [hrev]
        exact ⟨dp, head, idxp, fidp, unp, typ, valp, idx, hc8, hdc8, hi8, hf8, hu8, ht8',
          hv8', hbind8⟩
      let loc8ok := valRaw :: tyRaw :: (fvPtrs ++ [fvRaw]) ++ [head']
      have hOS8s := ownedStateC_push_scalar (loc1 := []) (loc2 := loc8ok) (o := 1#64)
        (Or.inr (by decide)) hOS8_ok
      refine castBDecOwned hl hext hfp0 hm9 hOS8s fun H10 m10 hle10 hOS10 hm10 => ?_
      have hde10 := liveExprIn_mono_on hle10 (withRootsC_closed H8 S0 _) (withRootsC_left hSe) hde8
      have hrel10 := listRel_liveExpr_mono_on hle10 (withRootsC_closed H8 S0 _)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel8'
      have hbind10 := liveLetBindersIn_mono_on hle10 (withRootsC_closed H8 S0 _)
        (fun _ _ hS h => liveExprIn_mono_on hle10 (withRootsC_closed H8 S0 _) hS h)
        (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) hbind8'
      ecallE hext hl.ctorGet_ok H10 _ _ lps k e (.letE nm tyE valE bodyE nd) 3#32 m10 _ hm10 hde10
        (Or.inr (Or.inr (Or.inr rfl))) fun eb m11 hm11 hclEb _ _ _ _ _ _ _ _ _ _ _ _ heb _ _ _ => ?_
      have hdeb10 : LiveExprIn H10 eb bodyE := heb rfl nm tyE valE bodyE nd rfl
      have hSeb : S0 eb := hclEb S0 (liveFootprint_mono_on hfp0 hOS10.1).1 hSe
      refine castBDecOwned hl hext hfp0 hm11 hOS10 fun H12 m12 hle12 hOS12 hm12 => ?_
      have hdeb12 := liveExprIn_mono_on hle12 (withRootsC_closed H10 S0 _)
        (withRootsC_left hSeb) hdeb10
      have hrel12 := listRel_liveExpr_mono_on hle12 (withRootsC_closed H10 S0 _)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_append_left _ hp)))) hrel10
      have hbind12 := liveLetBindersIn_mono_on hle12 (withRootsC_closed H10 S0 _)
        (fun _ _ hS h => liveExprIn_mono_on hle12 (withRootsC_closed H10 S0 _) hS h)
        (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_append_right _ List.mem_cons_self)))) hbind10
      refine castBDecOwned hl hext hfp0 hm12 hOS12 fun H13 m13 hle13 hOS13 hm13 => ?_
      have hdeb13 := liveExprIn_mono_on hle13 (withRootsC_closed H12 S0 _)
        (withRootsC_left hSeb) hdeb12
      have hrel13 := listRel_liveExpr_mono_on hle13 (withRootsC_closed H12 S0 _)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrel12
      have hbind13 := liveLetBindersIn_mono_on hle13 (withRootsC_closed H12 S0 _)
        (fun _ _ hS h => liveExprIn_mono_on hle13 (withRootsC_closed H12 S0 _) hS h)
        (withRootsC_mem (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))) hbind12
      have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
        hnotIn (some p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2) (List.mem_append_left _ <|
          List.mem_map.mpr ⟨(p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2), List.mem_reverse.mpr <|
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
          rw [List.mem_singleton.mp h2]; exact hfrNew.2.2)
      have hpeel' : LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs' bodyE :=
        .snoc hpeel htBvr hvBvr htOrig hvOrig htrT htrV hBuTy (hctxEq ▸ htyT) (hctxEq ▸ hvalT)
      have hA' : vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries =
          (none, .vlet ty' val') :: (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) := by
        simp [bs', letBsV, vLCtxAnonOfBinders, List.reverse_append]
      exact hNext H13 head' eb d' c' cB' (fvPtrs ++ [fvRaw]) bs' m13 hOS13 hdn' hSeb hm13
        hbind13 hdisj0' hdeb13 (by simpa [bs'] using hbodyBvr) hnd' hfr' hrel13 hpeel'
        (by rwa [hA'])

private theorem inferLetCheckBranch_castB
    {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H5 Fr head k Δ0 lps sn e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw fvPtrs bs m5} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE} {afterChk : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hSh0 : S0 (hl.headOf Fr)) (hSe : S0 e)
    (hrest : ∀ H' ext' head' P' Δ' k' m' (S' : BitVec 64 → Prop),
      HeapClosed H0 S' → S' (hl.headOf Fr) → LkHeapLeOn S' H0 H' →
      invH H' (hl.frUpd Fr ext' head' P') Δ' lps k' m' →
      LkLiveObjAtH H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ0 lps k' m'')
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hEnsureSort : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hIsDefEq : TcCalleeLkIsDefEq19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ0 lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS5 : OwnedStateC S0 H0 H5 (valRaw :: tyRaw :: fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → hl.extOf Fr fd = none)
    (hm5 : invH H5 (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
      (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp))
      ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k m5)
    (hbind5 : LiveLetBindersIn LiveExprIn H5 (hl.headOf Fr) (letRec bs) head)
    (hde5 : LiveExprIn H5 e (.letE nm tyE valE bodyE nd))
    (hdT5 : LiveExprIn H5 tyRaw (tyE.instantiatePure 0 (letFvs bs) true))
    (hdV5 : LiveExprIn H5 valRaw (valE.instantiatePure 0 (letFvs bs) true))
    (hrel5 : ListRel (LiveExprIn H5) fvPtrs (letFvs bs))
    (htBvr : (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hvBvr : (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hLvlT : LkExprLevelsBound InBound bud env lps v tyE)
    (hLvlV : LkExprLevelsBound InBound bud env lps v valE)
    (hafterChk : ∀ H6 ty' val' uTy m6,
      OwnedStateC S0 H0 H6 (valRaw :: tyRaw :: fvPtrs ++ [head]) →
      invH H6 (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp))
        ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k m6 →
      LiveLetBindersIn LiveExprIn H6 (hl.headOf Fr) (letRec bs) head →
      LiveExprIn H6 e (.letE nm tyE valE bodyE nd) →
      LiveExprIn H6 tyRaw (tyE.instantiatePure 0 (letFvs bs) true) →
      LiveExprIn H6 valRaw (valE.instantiatePure 0 (letFvs bs) true) →
      ListRel (LiveExprIn H6) fvPtrs (letFvs bs) →
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (tyE.instantiatePure 0 (letFvs bs) true) ty' →
      TrExprCastB InBound bud env oc lkenv lps v ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (valE.instantiatePure 0 (letFvs bs) true) val' →
      InBound (uTy.eval v) →
      HasTypeCastB InBound bud env oc lps.length v
        (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx ty' (.sort uTy) →
      HasTypeCastB InBound bud env oc lps.length v
        (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx val' ty' →
      afterChk m6) :
    let sh := hl.headOf Fr
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, tyRaw, false, ())
      (fun (okTt, tt, errTt, ()) m3 =>
        if okTt = false then
          cDec Γc rt valRaw (cDec Γc rt tyRaw (clean fd fs (false, 0#64, errTt, ()))) m3
        else inferEnsureSortCall Γc rt tc tt tyRaw
          (fun ec => cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
            (clean fd fs (false, 0#64, ec, ())))))
          (fun ts =>
            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, valRaw, false, ())
              (fun (okVt, vt, errVt, ()) m4 =>
                if okVt = false then
                  cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
                    (clean fd fs (false, 0#64, errVt, ()))))) m4
                else inferIsDefEqCall Γc tc vt tyRaw
                  (fun ec => cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt
                    (cDec Γc rt valRaw (cDec Γc rt tyRaw
                      (clean fd fs (false, 0#64, ec, ())))))))
                  (fun eq m5' =>
                    if eq = false then
                      cGet Γc e 0#32 (fun ln =>
                        mTcFail Γc tc 8#32 vt tyRaw ln (fun ec =>
                          cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt
                            (cDec Γc rt valRaw (cDec Γc rt tyRaw
                              (clean fd fs (false, 0#64, ec, ())))))))) m5'
                    else cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt afterChk)) m5')
                  m4)) m3) m5 := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  let tE := tyE.instantiatePure 0 (letFvs bs) true
  let vE := valE.instantiatePure 0 (letFvs bs) true
  let loc0 := fvPtrs ++ [head]
  let loc1 := valRaw :: tyRaw :: loc0
  have hfEq : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
    simp [letFvs, List.map_map, Function.comp_def]
  have hPreT : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur false tE :=
    ⟨fun _ => by simpa [tE, hfEq] using lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) hLvlT,
     fun hc => by cases hc⟩
  have hPreV : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur false vE :=
    ⟨fun _ => by simpa [vE, hfEq] using lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) hLvlV,
     fun hc => by cases hc⟩
  have hCleanErr : ∀ H' ec m', OwnedStateC S0 H0 H' loc0 →
      invH H' (hl.frUpd Fr (allocMapAdd ext0 fd fc fCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' ec m' hOS' hm' =>
      castBObjVecFreeOwned hl hext hfp0 hnoneF hm' hOS' fun H1 m1 _ hOS1 hm1 =>
        castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
          hQ false 0#64 ec H2 m2 (ownedStateC_to_borrow hOS2) (hl.invH_frUpd_id.mp hm2)
            fun hc => by cases hc
  have hnd5 := (hl.invH_wf hm5).2.1
  have hheadL5 := hl.invH_frUpd_head_live hm5
  have hfpCur1 : LiveFootprint H5 (withRootsC H5 S0 loc1) :=
    liveFootprint_withRootsC hfp0 hOS5.1 hnd5 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveExprIn_liveObjAtH hdV5
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdT5
        · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel5 x)
            (fun h => by rw [List.mem_singleton.mp h]; exact hheadL5)
  refine cCall_intro (hInferCore (S0 := withRootsC H5 S0 loc1) (fun _ hc => by cases hc)
    hm5 hfpCur1 (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdT5
    (fun _ => htBvr) hPreT fun okTt tt errTt H6 m6 hb6 hm6 htt => ?_)
  have hOS6b := ownedStateRetC_borrow hOS5 (fun _ => withRootsC_left)
    (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb6
  have hde6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H5 S0 loc1) (withRootsC_left hSe) hde5
  have hdT6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H5 S0 loc1)
    (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdT5
  have hdV6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H5 S0 loc1)
    (withRootsC_mem List.mem_cons_self) hdV5
  have hrel6 := listRel_liveExpr_mono_on hb6.1 (withRootsC_closed H5 S0 loc1)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hp)))) hrel5
  have hbind6 := liveLetBindersIn_mono_on hb6.1 (withRootsC_closed H5 S0 loc1)
    (fun _ _ hS h => liveExprIn_mono_on hb6.1 (withRootsC_closed H5 S0 loc1) hS h)
    (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)))) hbind5
  dsimp only
  by_cases hok : okTt = false
  · rw [ite_eq_left hok]
    refine castBDecOwned hl hext hfp0 hm6 hOS6b fun H7 m7 _ hOS7 hm7 =>
      castBDecOwned hl hext hfp0 hm7 hOS7 fun H8 m8 _ hOS8 hm8 => hCleanErr H8 errTt m8 hOS8 hm8
  · rw [ite_eq_right hok]
    obtain ⟨hfTt, ttE, ty', tt', wT, hdtt, httBvr, _, htrT, htrTt, htyTt, hBwT, httW⟩ :=
      htt (bool_ne_false hok)
    have hOS6 : OwnedStateC S0 H0 H6 (tt :: loc1) :=
      ownedStateC_push_fresh (loc1 := []) (loc2 := loc1) hOS5 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) hfTt
    let loc2 := tt :: loc1
    have hnd6 := (hl.invH_wf hm6).2.1
    have hheadL6 := hl.invH_frUpd_head_live hm6
    have hfpCur2 : LiveFootprint H6 (withRootsC H6 S0 loc2) :=
      liveFootprint_withRootsC hfp0 hOS6.1 hnd6 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdtt
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdV6
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdT6
            · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel6 x)
                (fun h => by rw [List.mem_singleton.mp h]; exact hheadL6)
    have hHead2 : withRootsC H6 S0 loc2 head :=
      withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
    refine castBEnsureSort hl hext hEnsureSort (S := withRootsC H6 S0 loc2) hfpCur2
      (withRootsC_mem List.mem_cons_self)
      (Or.inr (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      hm6 ⟨ttE, hdtt, httBvr, htrTt⟩ hBwT httW
      (fun ec H7 m7 hb7 hm7 => ?_) (fun ts uE uTy H7 m7 hfTs hm7 hdts _ hBuTy hdeqT => ?_)
    · have hOS7 := ownedStateRetC_borrow hOS6 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb7
      refine castBDecOwned hl hext hfp0 hm7 hOS7 fun H8 m8 _ hOS8 hm8 =>
        castBDecOwned hl hext hfp0 hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
          castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
            hCleanErr H10 ec m10 hOS10 hm10
    · have hOS7 : OwnedStateC S0 H0 H7 (ts :: loc2) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS6 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfTs
      have hde7 := liveExprIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (withRootsC_left hSe) hde6
      have hdtt7 := liveExprIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (withRootsC_mem List.mem_cons_self) hdtt
      have hdV7 := liveExprIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdV6
      have hdT7 := liveExprIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdT6
      have hrel7 := listRel_liveExpr_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel6
      have hbind7 := liveLetBindersIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2)
        (fun _ _ hS h => liveExprIn_mono_on hfTs.1.1 (withRootsC_closed H6 S0 loc2) hS h)
        hHead2 hbind6
      have htyU : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx ty' (.sort uTy) :=
        .defeq hBwT hdeqT htyTt
      let loc3 := ts :: loc2
      have hnd7 := (hl.invH_wf hm7).2.1
      have hheadL7 := hl.invH_frUpd_head_live hm7
      have hfpCur3 : LiveFootprint H7 (withRootsC H7 S0 loc3) :=
        liveFootprint_withRootsC hfp0 hOS7.1 hnd7 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdts
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdtt7
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact liveExprIn_liveObjAtH hdV7
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact liveExprIn_liveObjAtH hdT7
                · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel7 x)
                    (fun h => by rw [List.mem_singleton.mp h]; exact hheadL7)
      refine cCall_intro (hInferCore (S0 := withRootsC H7 S0 loc3) (fun _ hc => by cases hc)
        hm7 hfpCur3 (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))) hdV7 (fun _ => hvBvr) hPreV
        fun okVt vt errVt H8 m8 hb8 hm8 hvt => ?_)
      have hOS8b := ownedStateRetC_borrow hOS7 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb8
      have hde8 :=
        liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3) (withRootsC_left hSe) hde7
      have hdts8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (withRootsC_mem List.mem_cons_self) hdts
      have hdtt8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdtt7
      have hdV8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdV7
      have hdT8 := liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))) hdT7
      have hrel8 := listRel_liveExpr_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))))) hrel7
      have hbind8 := liveLetBindersIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3)
        (fun _ _ hS h => liveExprIn_mono_on hb8.1 (withRootsC_closed H7 S0 loc3) hS h)
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))))) hbind7
      dsimp only
      by_cases hokV : okVt = false
      · rw [ite_eq_left hokV]
        refine castBDecOwned hl hext hfp0 hm8 hOS8b fun H9 m9 _ hOS9 hm9 =>
          castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
            castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
              castBDecOwned hl hext hfp0 hm11 hOS11 fun H12 m12 _ hOS12 hm12 =>
                hCleanErr H12 errVt m12 hOS12 hm12
      · rw [ite_eq_right hokV]
        obtain ⟨hfVt, vtE, val', vt', wV, hdvt, hvtBvr, _, htrV, htrVt, hvalVt, hBwV, hvtW⟩ :=
          hvt (bool_ne_false hokV)
        have hOS8 : OwnedStateC S0 H0 H8 (vt :: loc3) :=
          ownedStateC_push_fresh (loc1 := []) (loc2 := loc3) hOS7 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) hfVt
        let loc4 := vt :: loc3
        have hDec5 : ∀ ec Hc mc, OwnedStateC S0 H0 Hc loc4 →
            invH Hc (hl.frUpd Fr (allocMapAdd ext0 fd fc fCapB) head
              (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k mc →
            cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))))) mc :=
          fun ec Hc mc hOSc hmc =>
            castBDecOwned hl hext hfp0 hmc hOSc fun Hd md _ hOSd hmd =>
              castBDecOwned hl hext hfp0 hmd hOSd fun He me _ hOSe hme =>
                castBDecOwned hl hext hfp0 hme hOSe fun Hf mf _ hOSf hmf =>
                  castBDecOwned hl hext hfp0 hmf hOSf fun Hg mg _ hOSg hmg =>
                    castBDecOwned hl hext hfp0 hmg hOSg fun Hh mh _ hOSh hmh =>
                      hCleanErr Hh ec mh hOSh hmh
        have hnd8 := (hl.invH_wf hm8).2.1
        have hheadL8 := hl.invH_frUpd_head_live hm8
        have hfpCur4 : LiveFootprint H8 (withRootsC H8 S0 loc4) :=
          liveFootprint_withRootsC hfp0 hOS8.1 hnd8 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdvt
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact liveExprIn_liveObjAtH hdts8
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact liveExprIn_liveObjAtH hdtt8
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact liveExprIn_liveObjAtH hdV8
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact liveExprIn_liveObjAtH hdT8
                    · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel8 x)
                        (fun h => by rw [List.mem_singleton.mp h]; exact hheadL8)
        refine castBIsDefEq hl hext hIsDefEq (S := withRootsC H8 S0 loc4) hfpCur4
          (withRootsC_mem List.mem_cons_self)
          (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))
          hm8 hdvt hdT8 hvtBvr htBvr htrVt htrT (tcDefEqPairCastB_of_typed hvtW htyU)
          (fun ec H9 m9 hb9 hm9 =>
            hDec5 ec H9 m9 (ownedStateRetC_borrow hOS8 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb9) hm9)
          fun eq H9 m9 hb9 hm9 heq => ?_
        have hOS9 := ownedStateRetC_borrow hOS8 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb9
        have hde9 := liveExprIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (withRootsC_left hSe) hde8
        have hdvt9 := liveExprIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (withRootsC_mem List.mem_cons_self) hdvt
        have hdV9 := liveExprIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))) hdV8
        have hdT9 := liveExprIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) hdT8
        have hrel9 := listRel_liveExpr_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ hp))))))) hrel8
        have hbind9 := liveLetBindersIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4)
          (fun _ _ hS h => liveExprIn_mono_on hb9.1 (withRootsC_closed H8 S0 loc4) hS h)
          (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self))))))) hbind8
        by_cases heqF : eq = false
        · rw [ite_eq_left heqF]
          ecallE hext hl.ctorGet_ok H9 _ Δcur lps k e (.letE nm tyE valE bodyE nd) 0#32 m9 _ hm9
            hde9 (Or.inl rfl) fun ln m10 hm10 _ _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
          have hdLn : LiveNameIn H9 ln nm := hln rfl nm tyE valE bodyE nd rfl
          exact castBFail hl hext hm10 (liveExprIn_liveObjAtH hdvt9) (liveExprIn_liveObjAtH hdT9)
            (liveNameIn_liveObjAtH hdLn) fun ec H10 m10' hext10 hm10' =>
              hDec5 ec H10 m10' (ownedStateRetC_heapExt hOS9 hext10) hm10'
        · rw [ite_eq_right heqF]
          have hvalTy : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx val' ty' :=
            .defeq hBwV (heq (bool_ne_false heqF)) hvalVt
          refine castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 hle10 hOS10 hm10 => ?_
          have hde10 := liveExprIn_mono_on hle10 (withRootsC_closed H9 S0 _)
            (withRootsC_left hSe) hde9
          have hdV10 := liveExprIn_mono_on hle10 (withRootsC_closed H9 S0 _)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hdV9
          have hdT10 := liveExprIn_mono_on hle10 (withRootsC_closed H9 S0 _)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))) hdT9
          have hrel10 := listRel_liveExpr_mono_on hle10 (withRootsC_closed H9 S0 _)
            (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hp))))))) hrel9
          have hbind10 := liveLetBindersIn_mono_on hle10 (withRootsC_closed H9 S0 _)
            (fun _ _ hS h => liveExprIn_mono_on hle10 (withRootsC_closed H9 S0 _) hS h)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self))))))) hbind9
          refine castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 hle11 hOS11 hm11 => ?_
          have hde11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
            (withRootsC_left hSe) hde10
          have hdV11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            hdV10
          have hdT11 := liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hdT10
          have hrel11 := listRel_liveExpr_mono_on hle11 (withRootsC_closed H10 S0 _)
            (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))))
            hrel10
          have hbind11 := liveLetBindersIn_mono_on hle11 (withRootsC_closed H10 S0 _)
            (fun _ _ hS h => liveExprIn_mono_on hle11 (withRootsC_closed H10 S0 _) hS h)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))))) hbind10
          refine castBDecOwned hl hext hfp0 hm11 hOS11 fun H12 m12 hle12 hOS12 hm12 => ?_
          have hde12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
            (withRootsC_left hSe) hde11
          have hdV12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
            (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdV11
          have hdT12 := liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            hdT11
          have hrel12 := listRel_liveExpr_mono_on hle12 (withRootsC_closed H11 S0 _)
            (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel11
          have hbind12 := liveLetBindersIn_mono_on hle12 (withRootsC_closed H11 S0 _)
            (fun _ _ hS h => liveExprIn_mono_on hle12 (withRootsC_closed H11 S0 _) hS h)
            (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) hbind11
          exact hafterChk H12 ty' val' uTy m12 hOS12 hm12 hbind12 hde12 hdT12 hdV12 hrel12
            htrT htrV hBuTy htyU hvalTy

private theorem inferLetLoop_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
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
    (hIsDefEq : TcCalleeLkIsDefEq19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ0 lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Let : ∃ nm ty val b nd, e0E = .letE nm ty val b nd) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc : BitVec 64) (fCapB : Nat) (eE : LkExpr)
      (fvPtrs : List (BitVec 64)) (bs : List LetB) (m : Mem 64),
      letDepth eE < n → OwnedStateC S0 H0 H (fvPtrs ++ [head]) →
      (fc ≠ 0#64 → hl.extOf Fr fd = none) → S0 e →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) fd fc fCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)) Δcur lps k m →
      LiveLetBindersIn LiveExprIn H (hl.headOf Fr) (letRec bs) head →
      (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      LiveExprIn H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (LiveExprIn H) fvPtrs (letFvs bs) →
      LetPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE →
      TcInferPreCastB19 InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ io eE →
      leanTcInferLetLoop Γc rt tc st (hl.headOf Fr) sn io Q n e fd fs fc m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc fCapB eE fvPtrs bs m hlt hOS hnoneF hSe Δcur hm hbind hdisj0 hde hbvr
      hnd hfresh hrel hpeel hpre
    dsimp only [leanTcInferLetLoop]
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
    have hndV : ((letBsV bs).map Prod.fst).Nodup := by
      simpa [letBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
    have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
    ecallE hext hl.tag_ok H _ Δcur lps k e eE m _ hm hde fun tag m1 hm1 _ _ hT8 _ _ _ hletT => ?_
    dsimp only
    by_cases ht8 : tag = 8#32
    · rw [ite_eq_left ht8]
      obtain ⟨nm, tyE, valE, bodyE, nd, rfl⟩ := hT8 ht8
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have htyBvr : tyE.structLooseBVarRange ≤ bs.length := hbvr.1.1
      have hvalBvr : valE.structLooseBVarRange ≤ bs.length := hbvr.1.2
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrT : ∀ p ∈ bs, lkExprNoFVar p.1 tyE := fun p hp => (hfresh p hp).1
      have hfrV : ∀ p ∈ bs, lkExprNoFVar p.1 valE := fun p hp => (hfresh p hp).2.1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2.2
      ecallE hext hl.ctorGet_ok H _ Δcur lps k e (.letE nm tyE valE bodyE nd) 1#32 m1 _ hm1 hde
        (Or.inr (Or.inl rfl)) fun lTy m2 hm2 _ _ _ _ _ _ _ _ _ _ _ htyP _ _ _ _ _ => ?_
      have hdLTy : LiveExprIn H lTy tyE := htyP rfl nm tyE valE bodyE nd rfl
      let loc0 := fvPtrs ++ [head]
      have hndH := (hl.invH_wf hm2).2.1
      have hheadL := hl.invH_frUpd_head_live hm2
      have hfpCur0 : LiveFootprint H (withRootsC H S0 loc0) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
          (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel x)
            (fun h => by rw [List.mem_singleton.mp h]; exact hheadL)
      refine castBInstRev0 hl hext hfpCur0 hm2 hdLTy hrel hfsLen
        fun tyRaw H3 m3 hb3 hm3 htyRaw => ?_
      have hOS3b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb3
      have hde3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 loc0) (withRootsC_left hSe) hde
      have hrel3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H S0 loc0)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ hp)) hrel
      have hbind3 := liveLetBindersIn_mono_on hb3.1 (withRootsC_closed H S0 loc0)
        (fun _ _ hS h => liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 loc0) hS h)
        (withRootsC_mem (List.mem_append_right _ List.mem_cons_self)) hbind
      refine castBAdoptExpr hl hext hm3
        (fun ec H4 m4 hext4 hm4 =>
          hCleanErr H4 head fd fs fc fCapB fvPtrs Δcur ec m4 (ownedStateRetC_heapExt hOS3b hext4)
            hnoneF hm4) fun htyRaw0 => ?_
      let tE := tyE.instantiatePure 0 (letFvs bs) true
      obtain ⟨hfT3, hdT3⟩ := htyRaw htyRaw0
      have hOS3 : OwnedStateC S0 H0 H3 (tyRaw :: loc0) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfT3
      have htBvr : tE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := tyE) (off := 0) (by simpa using htyBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      ecallE hext hl.ctorGet_ok H3 _ Δcur lps k e (.letE nm tyE valE bodyE nd) 2#32 m3 _ hm3 hde3
        (Or.inr (Or.inr (Or.inl rfl))) fun lVal m4 hm4 _ _ _ _ _ _ _ _ _ _ _ _ hvalP _ _ _ _ => ?_
      have hdLVal : LiveExprIn H3 lVal valE := hvalP rfl nm tyE valE bodyE nd rfl
      let locT := tyRaw :: loc0
      have hnd3 := (hl.invH_wf hm4).2.1
      have hheadL3 := hl.invH_frUpd_head_live hm4
      have hfpCurT : LiveFootprint H3 (withRootsC H3 S0 locT) :=
        liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdT3
          · exact (List.mem_append.mp hx).elim (listRel_liveExpr_liveObjAt hrel3 x)
              (fun h => by rw [List.mem_singleton.mp h]; exact hheadL3)
      refine castBInstRev0 hl hext hfpCurT hm4 hdLVal hrel3 hfsLen
        fun valRaw H5 m5 hb5 hm5 hvalRaw => ?_
      have hOS5b := ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5
      have hde5 :=
        liveExprIn_mono_on hb5.1 (withRootsC_closed H3 S0 locT) (withRootsC_left hSe) hde3
      have hdT5 := liveExprIn_mono_on hb5.1 (withRootsC_closed H3 S0 locT)
        (withRootsC_mem List.mem_cons_self) hdT3
      have hrel5 := listRel_liveExpr_mono_on hb5.1 (withRootsC_closed H3 S0 locT)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel3
      have hbind5 := liveLetBindersIn_mono_on hb5.1 (withRootsC_closed H3 S0 locT)
        (fun _ _ hS h => liveExprIn_mono_on hb5.1 (withRootsC_closed H3 S0 locT) hS h)
        (withRootsC_mem
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hbind3
      refine castBAdoptExpr hl hext hm5
        (fun ec H6 m6 hext6 hm6 =>
          castBDecOwned hl hext hfp0 hm6 (ownedStateRetC_heapExt hOS5b hext6)
            fun H7 m7 _ hOS7 hm7 =>
              hCleanErr H7 head fd fs fc fCapB fvPtrs Δcur ec m7 hOS7 hnoneF hm7)
        fun hvalRaw0 => ?_
      let vE := valE.instantiatePure 0 (letFvs bs) true
      obtain ⟨hfV5, hdV5⟩ := hvalRaw hvalRaw0
      have hOS5 : OwnedStateC S0 H0 H5 (valRaw :: tyRaw :: loc0) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := locT) hOS3 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfV5
      have hvBvr : vE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := valE) (off := 0) (by simpa using hvalBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      cases io
      · simp only [↓reduceIte]
        have hLvl := hpre.1 rfl
        exact inferLetCheckBranch_castB hl hext hfp0 hSh0 hSe hrest hInferCore hEnsureSort hIsDefEq
          hQ hOS5 hnoneF hm5 hbind5 hde5 hdT5 hdV5 hrel5 htBvr hvBvr hLvl.1 hLvl.2.1
          fun H6 ty' val' uTy m6 hOS6 hm6 hbind6 hde6 hdT6 hdV6 hrel6 htrT htrV hBuTy htyT hvalT =>
            inferLetPushBinder_castB hl hext hfp0 hSh0 hSe hrest hQ hOS6 hnoneF hm6 hbind6 hdisj0
              hde6 hdT6 hdV6 hrel6 htyBvr hvalBvr hbodyBvr htBvr hvBvr hnd hfrT hfrV hfrB hpeel
              htrT htrV hBuTy htyT hvalT ⟨fun _ => hLvl.2.2, fun hc => by cases hc⟩
              fun H' head' eb d' c' cB' fvPtrs' bs' m' hOS' hdn' hSeb' hm' hbind' hdisj' hdeb'
                hbvr' hnd' hfr' hrel' hpeel' hpre' =>
                ih H' head' eb d' (fs + 1#64) c' cB' bodyE fvPtrs' bs' m'
                  (by simp [letDepth] at hlt; omega) hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
                  hnd' hfr' hrel' hpeel' hpre'
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨⟨e', T, htrL, he'T⟩, hSB⟩ := hpre.2 rfl
        cases htrL with | letE htrTy htrVal hBuTy htyT hvalT htrBody =>
        rename_i ty' val' uTy
        have htrT : TrExprCastB InBound bud env oc lkenv lps v Δcur tE ty' := by
          have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrT q hq)
            (by simpa [letBsV] using htyBvr) htrTy
          simpa [Δcur, tE, letBsV, letFvs, List.map_map, Function.comp_def] using h
        have htrV : TrExprCastB InBound bud env oc lkenv lps v Δcur vE val' := by
          have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrV q hq)
            (by simpa [letBsV] using hvalBvr) htrVal
          simpa [Δcur, vE, letBsV, letFvs, List.map_map, Function.comp_def] using h
        have htyTc : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx ty' (.sort uTy) := by
          rw [hctxEq]; simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using htyT
        have hvalTc : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx val' ty' := by
          rw [hctxEq]; simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using hvalT
        exact inferLetPushBinder_castB hl hext hfp0 hSh0 hSe hrest hQ hOS5 hnoneF
          hm5 hbind5 hdisj0 hde5 hdT5 hdV5 hrel5 htyBvr hvalBvr hbodyBvr
          htBvr hvBvr hnd hfrT hfrV hfrB hpeel htrT htrV hBuTy htyTc hvalTc
          ⟨(fun hc => by cases hc), fun _ => ⟨⟨e', T, htrBody, he'T⟩, hSB.2.2⟩⟩
          fun H' head' eb d' c' cB' fvPtrs' bs' m' hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
            hnd' hfr' hrel' hpeel' hpre' =>
            ih H' head' eb d' (fs + 1#64) c' cB' bodyE fvPtrs' bs' m'
              (by simp [letDepth] at hlt; omega) hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
              hnd' hfr' hrel' hpeel' hpre'
    · rw [ite_eq_right ht8]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := letPeelC_nil_eq hpeel
        obtain ⟨nm, ty, val, b, nd, hlet⟩ := hE0Let; rw [hlet] at hEq; subst hEq
        exact ht8 (hletT nm ty val b nd rfl)
      exact inferLetExit_castB hl hext hfp0 hSh0 hrest hInferCore hQ hOS hnoneF hm1
        hbind hdisj0 hde hbvr hnd hfresh hrel hpeel hbsNe hpre

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_let_realizes` (`SF-D4a`)**:
walks `leanTcInferLetSpec` + `leanTcInferLetLoop` directly over 19-rule `IsDefEqCastB`,
`TrExprCastB`, `TcCheckRuleCastB19`, `LkExprLevelsBound`/`LkExprSortBound`, literal `LiveExprIn`,
and `SF-C2`-aligned RC ownership (`LiveFootprint`/`BorrowStepH`/`FreshOwnedH`/`LctxPushOwnedC`). -/
theorem infer_let_castB_of_lower {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e0 io nm ty val body nd m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e0 (.letE nm ty val body nd))
    (hlc : lkExprLC (.letE nm ty val body nd))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.letE nm ty val body nd))
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hEnsureSort : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hIsDefEq : TcCalleeLkIsDefEq19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLetSpec]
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
      ⟨vLCtxOfBinders (letBsV []) ++ Δ.entries⟩ lps k m1 := by
    rw [allocMapAdd_zero]
    have h1 := hl.invH_frUpd_id.mpr hm1
    have h2 := hl.invH_frUpd_congr (Q := u64VecMem 0#64 0#64 0#64 0 [] ⋆ emp)
      (fun _ hP => by have t := u64VecMem_empty_intro hP; rw [sep_comm] at t; exact t) h1
    simpa [letBsV, vLCtxOfBinders] using h2
  have hOS1 : OwnedStateC S0 H H1 ([] ++ [hl.headOf Fr]) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := []) (ownedStateC_refl S0 H)
      (fun _ hp => hp) (fun _ hx => by cases hx) hfr1
  have hde1 := liveExprIn_mono_on hb1.1 hfp0.1 hSe0 hde
  exact ⟨letDepth (.letE nm ty val body nd) + 1,
    inferLetLoop_castB hl hext hfp0 hSh0 hrest hInferCore hEnsureSort hIsDefEq
      (fun ok r err H' m' hb' hm' hok =>
        hQ ok r err H' m' (borrowStepH_anti (fun _ => withRootsC_left) hb') hm' fun h =>
          let ⟨hf, hp⟩ := hok h; ⟨freshOwnedH_anti (fun _ => withRootsC_left) hf, hp⟩)
      ⟨nm, ty, val, body, nd, rfl⟩ (letDepth (.letE nm ty val body nd) + 1) H1 (hl.headOf Fr) e0
      0#64 0#64 0#64 0 (.letE nm ty val body nd) [] [] m1 (Nat.lt_succ_self _) hOS1
      (fun h => (h rfl).elim) hSe0 hm1' rfl (fun _ h => by cases h) hde1
      (by simp [show (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0 from hlc]) .nil
      (fun _ h => by cases h) .nil .nil (by simpa [letBsV, vLCtxAnonOfBinders] using hpre)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_let_castB_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLet
