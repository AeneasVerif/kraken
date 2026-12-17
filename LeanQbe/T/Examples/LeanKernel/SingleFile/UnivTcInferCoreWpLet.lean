/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TcLowerDeepInv` Hardened `infer_let` Proof (`SingleFile/UnivTcInferCoreWpLet`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) heap-indexed separation-logic framed proof of
`leanTcInferLetSpec` + `leanTcInferLetLoop` coupling concrete `LiveLetBindersIn`, live `avoidP`,
`MultiHeapInv`-tracked `allocMapAdd`, `LkHeapLeOn`, and closed `structLooseBVarRange = 0` results.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpLet

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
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
    throwError "SingleFile.UnivTcInferCoreWpLet leaked arch imports: {arch.toList}"

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem framedInstRev0 {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head Δ lps k eP eE data sz cap ptrs es m} {F : Mem 64 → Prop}
    {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m)
    (he : den.expr H eP eE) (hrel : ListRel (den.expr H) ptrs es) (hlen : ptrs.length = sz.toNat)
    (hk : ∀ r H' m', H ⊆_heap H' →
      (invH H' ext head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (eE.instantiatePure 0 es true)) → cont r m') :
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, eP, sz, data, ()) cont m := by
  have h : Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, sz, data + 0#64 * 8#64, ()) m
      (fun r => cont r.1) (fun _ _ _ _ => False) :=
    hl.instRev_ok H ext head Δ lps k eP eE data sz cap ptrs es 0#64 sz m F _ hm he hrel
      (by simp [hlen]) fun r H' m' hle hm' hr => hk r H' m' hle hm' fun hr0 => by
        have htake : (es.drop (0#64 : BitVec 64).toNat).take sz.toNat = es := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [h0, List.drop_zero, ← hlen, listRel_length hrel]; exact List.take_length
        have h1 := hr hr0; rwa [htake] at h1
  have h0 : data + 0#64 * 8#64 = data := by simp
  rw [h0] at h
  exact cCall_extSub hext h (by decide)

private theorem listRel_denExpr_mono_on {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, (∀ p ∈ ps, S p) →
      ListRel (den.expr H) ps es → ListRel (den.expr H') ps es
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (hl.denExpr_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_denExpr_mono_on hl hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

private theorem listRel_denExpr_liveAny {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, ListRel (den.expr H) ps es →
      ∀ p ∈ ps, LiveAnyIn H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hl.denExpr_liveAny h1
    · exact listRel_denExpr_liveAny hl hr p h'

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

private inductive LetPeel (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ0 : VLCtx)
    (e0E : LkExpr) : List LetB → LkExpr → Prop where
  | nil : LetPeel env lkenv lps Δ0 e0E [] e0E
  | snoc {bs : List LetB} {fid nm : LkName} {tyE valE bodyE : LkExpr} {nd : Bool}
      {ty' val' : VExpr} {uTy : VLevel} :
      LetPeel env lkenv lps Δ0 e0E bs (.letE nm tyE valE bodyE nd) →
      (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0 →
      (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0 →
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ tyE ty' →
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ valE val' →
      TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (tyE.instantiatePure 0 (letFvs bs) true) ty' →
      TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (valE.instantiatePure 0 (letFvs bs) true) val' →
      env.HasType lps.length Δ0.toVCtx ty' (.sort uTy) →
      env.HasType lps.length Δ0.toVCtx val' ty' →
      LetPeel env lkenv lps Δ0 e0E
        (bs ++ [(fid, nm, tyE.instantiatePure 0 (letFvs bs) true,
          valE.instantiatePure 0 (letFvs bs) true, ty', val')]) bodyE

private theorem letPeel_nil_eq {env lkenv lps Δ0 e0E eE}
    (h : LetPeel env lkenv lps Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List LetB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem letPeel_decls {env lkenv lps Δ0 e0E bs eE}
    (hp : LetPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ (j : Nat) (_hj : j < bs.length),
      let bsJ := letBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧ bs[j].2.2.2.1.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.1 bs[j].2.2.2.2.1 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.2.1 bs[j].2.2.2.2.2 ∧
      (∃ uJ, env.HasType lps.length Δ0.toVCtx bs[j].2.2.2.2.1 (.sort uJ)) ∧
      env.HasType lps.length Δ0.toVCtx bs[j].2.2.2.2.2 bs[j].2.2.2.2.1 := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm tyE valE bodyE nd ty' val' uTy _ htb hvb _ _ htC hvC htT hvT ih =>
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
      simpa only [htake, hget] using ⟨htb, hvb, htC, hvC, ⟨uTy, htT⟩, hvT⟩

private theorem letPeel_wrap {env lkenv lps Δ0 e0E bs eE}
    (hp : LetPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ {e'}, TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' →
      TrExprS env lkenv lps Δ0 e0E e' ∧
      (∀ x tl, bs = x :: tl → ∃ b0 nd0 u0,
        e0E = .letE x.2.1 x.2.2.1 x.2.2.2.1 b0 nd0 ∧
        TrExprS env lkenv lps Δ0 x.2.2.1 x.2.2.2.2.1 ∧
        TrExprS env lkenv lps Δ0 x.2.2.2.1 x.2.2.2.2.2 ∧
        env.HasType lps.length Δ0.toVCtx x.2.2.2.2.1 (.sort u0) ∧
        env.HasType lps.length Δ0.toVCtx x.2.2.2.2.2 x.2.2.2.2.1 ∧
        TrExprS env lkenv lps (Δ0.pushLet none x.2.2.2.2.1 x.2.2.2.2.2) b0 e') := by
  induction hp with
  | nil =>
    intro e' htr
    exact ⟨by simpa [letBsV, vLCtxAnonOfBinders] using htr, fun _ _ h => by cases h⟩
  | @snoc bs fid nm tyE valE bodyE nd ty' val' uTy hprev _ _ htO hvO _ _ htT hvT ih =>
    intro e' htr
    have hctx : vLCtxAnonOfBinders (letBsV (bs ++ [(fid, nm,
        tyE.instantiatePure 0 (letFvs bs) true, valE.instantiatePure 0 (letFvs bs) true,
        ty', val')])) ++ Δ0.entries =
        (none, .vlet ty' val') :: (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) := by
      simp [letBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr
    have htTa : env.HasType lps.length
        (VLCtx.toVCtx ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩) ty' (.sort uTy) := by
      simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using htT
    have hvTa : env.HasType lps.length
        (VLCtx.toVCtx ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩) val' ty' := by
      simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using hvT
    have htrL : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩
        (.letE nm tyE valE bodyE nd) e' := .letE htO hvO htTa hvTa htr
    obtain ⟨htr0, hhd⟩ := ih htrL
    refine ⟨htr0, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (letPeel_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have ht0 : tyE.instantiatePure 0 (letFvs []) true = tyE := lkExpr_instantiatePure_nil _ _ _
      have hv0 : valE.instantiatePure 0 (letFvs []) true = valE := lkExpr_instantiatePure_nil _ _ _
      simp only [letBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at htO hvO htr
      exact ⟨bodyE, nd, uTy, by rw [ht0, hv0, he0Eq], by simpa [ht0] using htO,
        by simpa [hv0] using hvO, htT, hvT, htr⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      exact hhd y rest rfl

private theorem mkPiLetPure_sound {env lkenv lps Δ0 r1E r1'} (bs : List LetB)
    (hnd : (bs.map Prod.fst).Nodup) (hr1Bvr : r1E.structLooseBVarRange = 0)
    (htrR1 : TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ r1E r1')
    (hdecls : ∀ (j : Nat) (_hj : j < bs.length),
      let bsJ := letBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧ bs[j].2.2.2.1.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.1 bs[j].2.2.2.2.1 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.2.1 bs[j].2.2.2.2.2 ∧
      (∃ uJ, env.HasType lps.length Δ0.toVCtx bs[j].2.2.2.2.1 (.sort uJ)) ∧
      env.HasType lps.length Δ0.toVCtx bs[j].2.2.2.2.2 bs[j].2.2.2.2.1) :
    let fvs := letFvs bs
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let resE := lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)
    resE.structLooseBVarRange = 0 ∧ TrExprS env lkenv lps Δ0 resE r1' := by
  let fvs := letFvs bs; let bsV := letBsV bs
  have hndV : (bsV.map Prod.fst).Nodup := by
    simpa [bsV, letBsV, List.map_map, Function.comp_def] using hnd
  have htrAbs0 : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
      (r1E.abstractPure 0 fvs) r1' := by
    have h := trExprS_abstract_fvars hndV hr1Bvr htrR1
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
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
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
      have htrTy : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2.1 := by
        rw [← hfTake]; exact trExprS_abstract_fvars hndP hdec.1 hdec.2.2.1
      have htrVal : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2.2 := by
        rw [← hfTake]; exact trExprS_abstract_fvars hndP hdec.2.1 hdec.2.2.2.1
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
      · obtain ⟨uJ, htT⟩ := hdec.2.2.2.2.1
        have htT' : env.HasType lps.length
            (VLCtx.toVCtx ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩) x.2.2.2.2.1 (.sort uJ) := by
          simpa [VLCtx.toVCtx, prefV, letBsV_anon_toVCtx] using htT
        have hvT' : env.HasType lps.length
            (VLCtx.toVCtx ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩) x.2.2.2.2.2 x.2.2.2.2.1 := by
          simpa [VLCtx.toVCtx, prefV, letBsV_anon_toVCtx] using hdec.2.2.2.2.2
        exact .letE htrTy htrVal htT' hvT' htrNext
      · rename_i hnb
        exact trExprS_lowerLooseBVars_deadLet (Bool.eq_false_iff.mpr hnb) htrNext
  exact ⟨hresBvr,
    by simpa [Nat.sub_self, List.take_zero, List.drop_zero, letBsV, vLCtxAnonOfBinders] using
      hwalk bs.length (Nat.le_refl _)⟩

private theorem inferLetExit_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 H ext0 sh head k Δ0 lps sn io e0E e fd fs fc eE fvPtrs bs m}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hcl0 : HeapClosed H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hle0 : LkHeapLeOn S0 H0 H) (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm : (invH H (allocMapAdd ext0 fd fc) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k ⋆
      u64VecMem fd fs fc fvPtrs ⋆ F0) m)
    (hbind : LiveLetBindersIn den.expr H sh (letRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde : den.expr H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrel : ListRel (den.expr H) fvPtrs (letFvs bs))
    (hpeel : LetPeel env lkenv lps Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : io = true → ∃ e' T,
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' ∧
      env.HasType lps.length Δ0.toVCtx e' T) :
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
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  have hndV : ((letBsV bs).map Prod.fst).Nodup := by
    simpa [letBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
  have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
  have hCleanErr : ∀ H' ec m', LkHeapLeOn S0 H0 H' →
      ListRel (den.expr H') fvPtrs (letFvs bs) →
      (invH H' (allocMapAdd ext0 fd fc) head Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' ec m' hle' hrf hm' => by
      ecallI hext hl.objVecFree_ok H' ext0 head Δcur lps k fd fs fc fvPtrs m'
        (withRoots H' S0 []) F0 _ (withRoots_closed H' S0 []) hnoneF
        (listRel_denExpr_liveAny hl hrf) hm' fun H1 m1 hle1 hm1 =>
        framedLctxRestore hl hext hrest hcl0 hSh0 (hle'.trans (leOn_of_withRoots hle1))
          (withRoots_closed H1 S0 []) hm1 fun H2 m2 hle2 hm2 =>
            hQ false 0#64 ec H2 m2
              ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)) hm2
              fun hc => by cases hc
  refine framedInstRev0 hl hext hm hde hrel hfsLen fun bRaw H2 m2 hle2 hm2 hbRaw => ?_
  have hle02 : LkHeapLeOn S0 H0 H2 := hle0.trans hle2.to_on
  have hrel2 := listRel_denExpr_mono_on hl hle2.to_on (heapClosed_true H)
    (fun _ _ => trivial) hrel
  have hbind2 := liveLetBindersIn_mono_on hle2.to_on (heapClosed_true H)
    (fun _ _ _ h => hl.denExpr_mono_on hle2.to_on (heapClosed_true H) trivial h) trivial hbind
  refine framedAdoptExpr hl hext (S := withRoots H2 S0 fvPtrs) (withRoots_closed H2 S0 _)
    (sep_reassoc_r hm2) (fun ec H3 m3 hle3 hm3 =>
      hCleanErr H3 ec m3 (hle02.trans (leOn_of_withRoots hle3))
        (listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 _)
          (fun _ hp => withRoots_mem hp) hrel2) (sep_reassoc_l hm3)) fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (letFvs bs) true
  have hdB2 : den.expr H2 bRaw bE := hbRaw hbRaw0
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPre env lkenv lps Δcur io bE := fun hio => by
    obtain ⟨e', T, htrE, hET⟩ := hpre hio
    have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
      (by simpa [letBsV] using hbvr) htrE
    exact ⟨e', T, by simpa [Δcur, bE, letBsV, letFvs, List.map_map, Function.comp_def] using h,
      hctxEq.symm ▸ hET⟩
  let R1 := head :: bRaw :: fvPtrs
  refine cCall_intro (hInferCore (S := withRoots H2 S0 R1) (withRoots_closed H2 S0 R1)
    (sep_reassoc_r hm2) hdB2 hbBvr hpreB fun okR0 r0 errR0 H3 m3 hle3 hm3 hr0 => ?_)
  have hle03 : LkHeapLeOn S0 H0 H3 := hle02.trans (leOn_of_withRoots hle3)
  have hdB3 := hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 R1)
    (withRoots_mem (by simp [R1])) hdB2
  have hrel3 := listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 R1)
    (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel2
  have hbind3 := liveLetBindersIn_mono_on hle3 (withRoots_closed H2 S0 R1)
    (fun _ _ hS h => hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 R1) hS h)
    (withRoots_mem (by simp [R1])) hbind2
  dsimp only
  by_cases hok : okR0 = false
  · rw [ite_eq_left hok]
    ecallI hext hl.dec_ok H3 (allocMapAdd ext0 fd fc) head Δcur lps k bRaw m3
      (withRoots H3 S0 fvPtrs) _ _ (withRoots_closed H3 S0 _) hm3 (hl.denExpr_liveAny hdB3)
      fun _ H4 m4 hle4 hm4 =>
        hCleanErr H4 errR0 m4 (hle03.trans (leOn_of_withRoots hle4))
          (listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 _)
            (fun _ hp => withRoots_mem hp) hrel3) (sep_reassoc_l hm4)
  · rw [ite_eq_right hok]
    obtain ⟨r0E, e', r0', uR, hdr0, hr0Bvr, _, htrB, htrR0, he'R0, hr0U⟩ :=
      hr0 (bool_ne_false hok)
    have hH3 : hl.invHeap H3 := by
      obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp hm3
      exact hl.invH_heap H3 _ head Δcur lps k m3a h3a
    ecallI hext hl.cheapBeta_ok H3 (allocMapAdd ext0 fd fc) head Δcur lps k r0 r0E r0' uR m3 _ _
      hm3 hdr0 hr0Bvr (hl.denExpr_appNumArgs_lt hH3 hdr0) htrR0 hr0U
      fun r1Raw H4 m4 hle4 hm4 hr1 => ?_
    have hle04 : LkHeapLeOn S0 H0 H4 := hle03.trans hle4.to_on
    have hdB4 := hl.denExpr_mono_on hle4.to_on (heapClosed_true H3) trivial hdB3
    have hdr04 := hl.denExpr_mono_on hle4.to_on (heapClosed_true H3) trivial hdr0
    have hrel4 := listRel_denExpr_mono_on hl hle4.to_on (heapClosed_true H3)
      (fun _ _ => trivial) hrel3
    have hbind4 := liveLetBindersIn_mono_on hle4.to_on (heapClosed_true H3)
      (fun _ _ _ h => hl.denExpr_mono_on hle4.to_on (heapClosed_true H3) trivial h) trivial hbind3
    refine framedAdoptExpr hl hext (S := withRoots H4 S0 (r0 :: bRaw :: fvPtrs))
      (withRoots_closed H4 S0 _) hm4 (fun ec H5 m5 hle5 hm5 => ?_) fun hr10 => ?_
    · have hdr05 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 _)
        (withRoots_mem (by simp)) hdr04
      have hdB5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 _)
        (withRoots_mem (by simp)) hdB4
      have hrel5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 _)
        (fun _ hp => withRoots_mem (by simp [hp])) hrel4
      ecallI hext hl.dec_ok H5 (allocMapAdd ext0 fd fc) head Δcur lps k r0 m5
        (withRoots H5 S0 (bRaw :: fvPtrs)) _ _ (withRoots_closed H5 S0 _) hm5
        (hl.denExpr_liveAny hdr05) fun _ H6 m6 hle6 hm6 => ?_
      have hdB6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
        (withRoots_mem List.mem_cons_self) hdB5
      have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel5
      ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k bRaw m6
        (withRoots H6 S0 fvPtrs) _ _ (withRoots_closed H6 S0 _) hm6 (hl.denExpr_liveAny hdB6)
        fun _ H7 m7 hle7 hm7 =>
          hCleanErr H7 ec m7
            (((hle04.trans (leOn_of_withRoots hle5)).trans (leOn_of_withRoots hle6)).trans
              (leOn_of_withRoots hle7))
            (listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 _)
              (fun _ hp => withRoots_mem hp) hrel6) (sep_reassoc_l hm7)
    · obtain ⟨r1E, r1', hdr1, hr1Bvr, htrR1, hdeq⟩ := hr1 hr10
      have he'R1 : env.HasType lps.length Δ0.toVCtx e' r1' :=
        hctxEq ▸ VEnv.HasType.defeq hdeq he'R0
      have hr1U : env.HasType lps.length Δ0.toVCtx r1' (.sort uR) :=
        hctxEq ▸ hdeq.symm.trans hdeq
      have htrOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩
          eE e' := by
        have habs := trExprS_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
          simp [letBsV, letFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      obtain ⟨htr0, hhd⟩ := letPeel_wrap hpeel htrOrig
      obtain ⟨hresBvr, htrRes⟩ := mkPiLetPure_sound bs hnd hr1Bvr htrR1 (letPeel_decls hpeel)
      dsimp only [inferLctxMkPi]
      ecallI hext hl.mkPiLet_ok H4 (allocMapAdd ext0 fd fc) head sh Δ0 lps k fd fs fc fvPtrs
        r1Raw r1E bs m4 F0 _ (sep_reassoc_l hm4) hbind4 hnd hdisj0 hdr1 hrel4
        fun res H5 m5 hle5 hm5 hres => ?_
      have hle05 : LkHeapLeOn S0 H0 H5 := hle04.trans hle5.to_on
      have hdr15 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H4) trivial hdr1
      have hdr05 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H4) trivial hdr04
      have hdB5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H4) trivial hdB4
      have hrel5 := listRel_denExpr_mono_on hl hle5.to_on (heapClosed_true H4)
        (fun _ _ => trivial) hrel4
      dsimp only
      by_cases hres0 : res = 0#64
      · rw [ite_eq_left hres0]
        ecallI hext hl.validateFvars_ok H5 (allocMapAdd ext0 fd fc) head Δcur lps k fd fs fc
          fvPtrs (letFvs bs) m5 F0 _ hm5 hrel5 fun okV m6 hm6 => ?_
        dsimp only
        let R3 := r1Raw :: r0 :: bRaw :: fvPtrs
        have hErrClean : ∀ ec H7 m7, LkHeapLeOn S0 H0 H7 →
            den.expr H7 r1Raw r1E → den.expr H7 r0 r0E → den.expr H7 bRaw bE →
            ListRel (den.expr H7) fvPtrs (letFvs bs) →
            (invH H7 (allocMapAdd ext0 fd fc) head Δcur lps k ⋆
              (u64VecMem fd fs fc fvPtrs ⋆ F0)) m7 →
            cDec Γc rt r1Raw (cDec Γc rt r0 (cDec Γc rt bRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))) m7 :=
          fun ec H7 m7 hle07 hr17 hr07 hb7 hrel7 hm7 => by
            ecallI hext hl.dec_ok H7 (allocMapAdd ext0 fd fc) head Δcur lps k r1Raw m7
              (withRoots H7 S0 (r0 :: bRaw :: fvPtrs)) _ _ (withRoots_closed H7 S0 _) hm7
              (hl.denExpr_liveAny hr17) fun _ H8 m8 hle8 hm8 => ?_
            have hr08 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
              (withRoots_mem (by simp)) hr07
            have hb8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
              (withRoots_mem (by simp)) hb7
            have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
              (fun _ hp => withRoots_mem (by simp [hp])) hrel7
            ecallI hext hl.dec_ok H8 (allocMapAdd ext0 fd fc) head Δcur lps k r0 m8
              (withRoots H8 S0 (bRaw :: fvPtrs)) _ _ (withRoots_closed H8 S0 _) hm8
              (hl.denExpr_liveAny hr08) fun _ H9 m9 hle9 hm9 => ?_
            have hb9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
              (withRoots_mem List.mem_cons_self) hb8
            have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel8
            ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k bRaw m9
              (withRoots H9 S0 fvPtrs) _ _ (withRoots_closed H9 S0 _) hm9
              (hl.denExpr_liveAny hb9) fun _ H10 m10 hle10 hm10 =>
                hCleanErr H10 ec m10
                  (((hle07.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)).trans
                    (leOn_of_withRoots hle10))
                  (listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
                    (fun _ hp => withRoots_mem hp) hrel9) (sep_reassoc_l hm10)
        by_cases hokV : okV = 0#32
        · rw [ite_eq_left hokV]
          refine framedFail hl hext (S := withRoots H5 S0 R3) (withRoots_closed H5 S0 R3)
            (sep_reassoc_r hm6) (Or.inr (hl.denExpr_liveAny hdr15)) (Or.inl rfl) (Or.inl rfl)
            fun ec H7 m7 hle7 hm7 =>
              hErrClean ec H7 m7 (hle05.trans (leOn_of_withRoots hle7))
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdr15)
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdr05)
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdB5)
                (listRel_denExpr_mono_on hl hle7 (withRoots_closed H5 S0 R3)
                  (fun _ hp => withRoots_mem (by simp [R3, hp])) hrel5) hm7
        · rw [ite_eq_right hokV]
          refine framedFail hl hext (S := withRoots H5 S0 R3) (withRoots_closed H5 S0 R3)
            (sep_reassoc_r hm6) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H7 m7 hle7 hm7 =>
              hErrClean ec H7 m7 (hle05.trans (leOn_of_withRoots hle7))
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdr15)
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdr05)
                (hl.denExpr_mono_on hle7 (withRoots_closed H5 S0 R3)
                  (withRoots_mem (by simp [R3])) hdB5)
                (listRel_denExpr_mono_on hl hle7 (withRoots_closed H5 S0 R3)
                  (fun _ hp => withRoots_mem (by simp [R3, hp])) hrel5) hm7
      · rw [ite_eq_right hres0]
        have hdRes5 := hres hres0
        ecallI hext hl.dec_ok H5 (allocMapAdd ext0 fd fc) head Δcur lps k r1Raw m5
          (withRoots H5 S0 (res :: r0 :: bRaw :: fvPtrs)) _ _ (withRoots_closed H5 S0 _)
          (sep_reassoc_r hm5) (hl.denExpr_liveAny hdr15) fun _ H6 m6 hle6 hm6 => ?_
        have hdRes6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
          (withRoots_mem (by simp)) hdRes5
        have hdr06 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
          (withRoots_mem (by simp)) hdr05
        have hdB6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
          (withRoots_mem (by simp)) hdB5
        have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrel5
        ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k r0 m6
          (withRoots H6 S0 (res :: bRaw :: fvPtrs)) _ _ (withRoots_closed H6 S0 _) hm6
          (hl.denExpr_liveAny hdr06) fun _ H7 m7 hle7 hm7 => ?_
        have hdRes7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
          (withRoots_mem (by simp)) hdRes6
        have hdB7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
          (withRoots_mem (by simp)) hdB6
        have hrel7 := listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrel6
        ecallI hext hl.dec_ok H7 (allocMapAdd ext0 fd fc) head Δcur lps k bRaw m7
          (withRoots H7 S0 (res :: fvPtrs)) _ _ (withRoots_closed H7 S0 _) hm7
          (hl.denExpr_liveAny hdB7) fun _ H8 m8 hle8 hm8 => ?_
        have hdRes8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
          (withRoots_mem (by simp)) hdRes7
        have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrel7
        ecallI hext hl.objVecFree_ok H8 ext0 head Δcur lps k fd fs fc fvPtrs m8
          (withRoots H8 S0 [res]) F0 _ (withRoots_closed H8 S0 [res]) hnoneF
          (listRel_denExpr_liveAny hl hrel8) (sep_reassoc_l hm8) fun H9 m9 hle9 hm9 => ?_
        have hdRes9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 [res])
          (withRoots_mem (by simp)) hdRes8
        have hle09 : LkHeapLeOn S0 H0 H9 :=
          (((hle05.trans (leOn_of_withRoots hle6)).trans (leOn_of_withRoots hle7)).trans
            (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)
        refine framedLctxRestore hl hext hrest hcl0 hSh0 hle09 (withRoots_closed H9 S0 [res])
          hm9 fun H10 m10 hle10 hm10 => hQ true res 0#32 H10 m10
            (hle09.trans (leOn_of_withRoots hle10)) hm10 fun _ => ?_
        have hdRes10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 [res])
          (withRoots_mem (by simp)) hdRes9
        cases hcons : bs with
        | nil => exact absurd hcons hbsNe
        | cons x tl =>
          obtain ⟨b0, nd0, u0, he0, hd0, hv0, hD0T, hV0T, htrB0⟩ := hhd x tl hcons
          have htrRes' : TrExprS env lkenv lps Δ0
              (lkMkPiLetPure r1E (bs.map fun y => .fvar y.1)
                (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
                (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))) r1' := htrRes
          have hresBvr' : (lkMkPiLetPure r1E (bs.map fun y => .fvar y.1)
              (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
              (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))).structLooseBVarRange = 0 := hresBvr
          refine ⟨_, e', r1', uR, hdRes10, hresBvr', ?_, htr0, htrRes', he'R1, hr1U⟩
          rw [he0]; exact .letE hd0 hv0 hD0T hV0T htrB0 htrRes' he'R1

private theorem inferLetPushBinder_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 H6 ext0 sh head k Δ0 lps sn io e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw ty' val' uTy fvPtrs bs m6 n}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hcl0 : HeapClosed H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hle06 : LkHeapLeOn S0 H0 H6) (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm6 : (invH H6 (allocMapAdd ext0 fd fc) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k ⋆
      (u64VecMem fd fs fc fvPtrs ⋆ F0)) m6)
    (hbind6 : LiveLetBindersIn den.expr H6 sh (letRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde6 : den.expr H6 e (.letE nm tyE valE bodyE nd))
    (hdT6 : den.expr H6 tyRaw (tyE.instantiatePure 0 (letFvs bs) true))
    (hdV6 : den.expr H6 valRaw (valE.instantiatePure 0 (letFvs bs) true))
    (hrel6 : ListRel (den.expr H6) fvPtrs (letFvs bs))
    (htyBvr : tyE.structLooseBVarRange ≤ bs.length)
    (hvalBvr : valE.structLooseBVarRange ≤ bs.length)
    (hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1)
    (htBvr : (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hvBvr : (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hnd : (bs.map Prod.fst).Nodup)
    (hfrT : ∀ p ∈ bs, lkExprNoFVar p.1 tyE) (hfrV : ∀ p ∈ bs, lkExprNoFVar p.1 valE)
    (hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE)
    (hpeel : LetPeel env lkenv lps Δ0 e0E bs (.letE nm tyE valE bodyE nd))
    (htrT : TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      (tyE.instantiatePure 0 (letFvs bs) true) ty')
    (htrV : TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      (valE.instantiatePure 0 (letFvs bs) true) val')
    (htyT : env.HasType lps.length (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx
      ty' (.sort uTy))
    (hvalT : env.HasType lps.length (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx
      val' ty')
    (hbodyPre : io = true → ∃ body' T',
      TrExprS env lkenv lps
        ⟨(none, .vlet ty' val') :: vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩
        bodyE body' ∧
      env.HasType lps.length Δ0.toVCtx body' T')
    (hNext : ∀ (H : LkHeapMap) (head' eb d' c' : BitVec 64)
      (fvPtrs' : List (BitVec 64)) (bs' : List LetB) (m : Mem 64),
      LkHeapLeOn S0 H0 H → (c' ≠ 0#64 → ext0 d' = none) →
      (invH H (allocMapAdd ext0 d' c') head' ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ lps k ⋆
        u64VecMem d' (fs + 1#64) c' fvPtrs' ⋆ F0) m →
      LiveLetBindersIn den.expr H sh (letRec bs') head' →
      (∀ p ∈ bs', ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      den.expr H eb bodyE → bodyE.structLooseBVarRange ≤ bs'.length →
      (bs'.map Prod.fst).Nodup → (∀ p ∈ bs', lkExprNoFVar p.1 bodyE) →
      ListRel (den.expr H) fvPtrs' (letFvs bs') →
      LetPeel env lkenv lps Δ0 e0E bs' bodyE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
        env.HasType lps.length Δ0.toVCtx e' T) →
      leanTcInferLetLoop Γc rt tc hl.tcSt sh sn io Q n eb d' (fs + 1#64) c' m) :
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cGet Γc e 0#32 (fun ln =>
    cCall1 Γc "lk_lctx_mk_ldecl_fresh" inferT6 i64
      (rt, tc + 8#64, hl.tcSt + 24#64, ln, tyRaw, valRaw, ()) (fun fvRaw =>
        mAdoptExpr Γc tc fvRaw
          (fun ec => cDec Γc rt valRaw (cDec Γc rt tyRaw
            (clean fd fs (false, 0#64, ec, ()))))
          (fun fv => inferObjVecPush Γc rt fd fs fc fv
            (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
              cDec Γc rt valRaw (cDec Γc rt tyRaw
                (clean d' s' (false, 0#64, ec, ()))))))
            (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 3#32 (fun eb =>
              cDec Γc rt valRaw (cDec Γc rt tyRaw
                (leanTcInferLetLoop Γc rt tc hl.tcSt sh sn io Q n eb d' s' c')))))))) m6 := by
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  let tE := tyE.instantiatePure 0 (letFvs bs) true
  let vE := valE.instantiatePure 0 (letFvs bs) true
  have hndV : ((letBsV bs).map Prod.fst).Nodup := by
    simpa [letBsV, List.map_map, Function.comp_def] using hnd
  have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
  have hCleanErr : ∀ H' head' d s c ps' Δ' ec m',
      LkHeapLeOn S0 H0 H' → (c ≠ 0#64 → ext0 d = none) → (∀ p ∈ ps', LiveAnyIn H' p) →
      (invH H' (allocMapAdd ext0 d c) head' Δ' lps k ⋆ u64VecMem d s c ps' ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' head' d s c ps' Δ' ec m' hle' hdn hlp hm' => by
      ecallI hext hl.objVecFree_ok H' ext0 head' Δ' lps k d s c ps' m' (withRoots H' S0 []) F0 _
        (withRoots_closed H' S0 []) hdn hlp hm' fun H1 m1 hle1 hm1 =>
        framedLctxRestore hl hext hrest hcl0 hSh0 (hle'.trans (leOn_of_withRoots hle1))
          (withRoots_closed H1 S0 []) hm1 fun H2 m2 hle2 hm2 =>
            hQ false 0#64 ec H2 m2
              ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)) hm2
              fun hc => by cases hc
  have htOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ tyE ty' := by
    have habs := trExprS_abstract_fvars hndV htBvr htrT
    have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := tyE) (off := 0)
      (by simpa using htyBvr) (fun id hid => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrT p hp)
    have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
      simp [letBsV, letFvs, List.map_map, Function.comp_def]
    have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
  have hvOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ valE val' := by
    have habs := trExprS_abstract_fvars hndV hvBvr htrV
    have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := valE) (off := 0)
      (by simpa using hvalBvr) (fun id hid => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrV p hp)
    have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
      simp [letBsV, letFvs, List.map_map, Function.comp_def]
    have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
      simp [letFvs, List.map_map, Function.comp_def]
    rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
  ecallI hext hl.ctorGet_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k e
    (.letE nm tyE valE bodyE nd) 0#32 m6 _ _ hm6 hde6
    fun ln m7 hm7 _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
  ecallI hext hl.mkLdeclFresh_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k ln tyRaw valRaw
    nm tE vE ty' val' uTy e (.letE nm tyE valE bodyE nd) m7 _ _ hm7
    (hln rfl nm tyE valE bodyE nd rfl) hdT6 hdV6 htrT htrV htyT hvalT hde6
    fun fvRaw H8 m8 hle8 hfv0 hfvNe => ?_
  have hle08 : LkHeapLeOn S0 H0 H8 := hle06.trans hle8.to_on
  have hde8 := hl.denExpr_mono_on hle8.to_on (heapClosed_true H6) trivial hde6
  have hdT8 := hl.denExpr_mono_on hle8.to_on (heapClosed_true H6) trivial hdT6
  have hdV8 := hl.denExpr_mono_on hle8.to_on (heapClosed_true H6) trivial hdV6
  have hrel8 := listRel_denExpr_mono_on hl hle8.to_on (heapClosed_true H6)
    (fun _ _ => trivial) hrel6
  have hbind8 := liveLetBindersIn_mono_on hle8.to_on (heapClosed_true H6)
    (fun _ _ _ h => hl.denExpr_mono_on hle8.to_on (heapClosed_true H6) trivial h) trivial
    hbind6
  dsimp only [mAdoptExpr]
  by_cases h0 : fvRaw = 0#64
  · rw [ite_eq_left h0]
    refine framedFail hl hext (S := withRoots H8 S0 (valRaw :: tyRaw :: fvPtrs))
      (withRoots_closed H8 S0 _) (hfv0 h0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hle9 hm9 => ?_
    have hdV9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
      (withRoots_mem (by simp)) hdV8
    have hdT9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
      (withRoots_mem (by simp)) hdT8
    have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
      (fun _ hp => withRoots_mem (by simp [hp])) hrel8
    ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k valRaw m9
      (withRoots H9 S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed H9 S0 _) hm9
      (hl.denExpr_liveAny hdV9) fun _ H10 m10 hle10 hm10 => ?_
    have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
      (withRoots_mem List.mem_cons_self) hdT9
    have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
      (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel9
    ecallI hext hl.dec_ok H10 (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw m10
      (withRoots H10 S0 fvPtrs) _ _ (withRoots_closed H10 S0 _) hm10
      (hl.denExpr_liveAny hdT10) fun _ H11 m11 hle11 hm11 =>
        hCleanErr H11 head fd fs fc fvPtrs Δcur ec m11
          (((hle08.trans (leOn_of_withRoots hle9)).trans (leOn_of_withRoots hle10)).trans
            (leOn_of_withRoots hle11)) hnoneF
          (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle11
            (withRoots_closed H10 S0 _) (fun _ hp => withRoots_mem hp) hrel10))
          (sep_reassoc_l hm11)
  · rw [ite_eq_right h0]
    obtain ⟨fid, head', dp, idxp, fidp, unp, typ, valp, idx, hm8', hc8, hdc8, hi8, hf8, hu8,
      ht8', hv8', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
    let bs' : List LetB := bs ++ [(fid, nm, tE, vE, ty', val')]
    have hΔ' : Δcur.pushLet (some fid) ty' val' =
        ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ := by
      simp [Δcur, bs', letBsV, vLCtxOfBinders, VLCtx.pushLet, List.reverse_append]
    rw [hΔ'] at hm8'
    refine framedObjVecPush hl hext (S := withRoots H8 S0 (valRaw :: tyRaw :: fvPtrs))
      (withRoots_closed H8 S0 _) hnoneF (hl.denExpr_liveAny hdfv) (sep_reassoc_l hm8')
      (fun H9 m9 hle9 hm9 => ?_) (fun d' c' m9 hdn' hm9 => ?_)
    · have hdV9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
        (withRoots_mem (by simp)) hdV8
      have hdT9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
        (withRoots_mem (by simp)) hdT8
      have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
        (fun _ hp => withRoots_mem (by simp [hp])) hrel8
      ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head' _ lps k 1#64 m9
        (withRoots H9 S0 (valRaw :: tyRaw :: fvPtrs)) _ _ (withRoots_closed H9 S0 _)
        (sep_reassoc_r hm9) (liveAnyIn_one H9) fun _ H10 m10 hle10 hm10 => ?_
      have hdV10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
        (withRoots_mem (by simp)) hdV9
      have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
        (withRoots_mem (by simp)) hdT9
      have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
        (fun _ hp => withRoots_mem (by simp [hp])) hrel9
      refine framedFail hl hext (S := withRoots H10 S0 (valRaw :: tyRaw :: fvPtrs))
        (withRoots_closed H10 S0 _) hm10 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H11 m11 hle11 hm11 => ?_
      have hdV11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
        (withRoots_mem (by simp)) hdV10
      have hdT11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
        (withRoots_mem (by simp)) hdT10
      have hrel11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H10 S0 _)
        (fun _ hp => withRoots_mem (by simp [hp])) hrel10
      ecallI hext hl.dec_ok H11 (allocMapAdd ext0 fd fc) head' _ lps k valRaw m11
        (withRoots H11 S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed H11 S0 _) hm11
        (hl.denExpr_liveAny hdV11) fun _ H12 m12 hle12 hm12 => ?_
      have hdT12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
        (withRoots_mem List.mem_cons_self) hdT11
      have hrel12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H11 S0 _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel11
      ecallI hext hl.dec_ok H12 (allocMapAdd ext0 fd fc) head' _ lps k tyRaw m12
        (withRoots H12 S0 fvPtrs) _ _ (withRoots_closed H12 S0 _) hm12
        (hl.denExpr_liveAny hdT12) fun _ H13 m13 hle13 hm13 =>
          hCleanErr H13 head' fd fs fc fvPtrs _ ec m13
            (((((hle08.trans (leOn_of_withRoots hle9)).trans (leOn_of_withRoots hle10)).trans
              (leOn_of_withRoots hle11)).trans (leOn_of_withRoots hle12)).trans
              (leOn_of_withRoots hle13)) hnoneF
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle13
              (withRoots_closed H12 S0 _) (fun _ hp => withRoots_mem hp) hrel12))
            (sep_reassoc_l hm13)
    · have hrel8' : ListRel (den.expr H8) (fvPtrs ++ [fvRaw]) (letFvs bs') := by
        simp only [bs', letFvs, List.map_append, List.map_singleton]
        exact listRel_append hrel8 (.cons hdfv .nil)
      have hbind8' : LiveLetBindersIn den.expr H8 sh (letRec bs') head' := by
        have hrev : letRec bs' = (fid, nm, tE, vE) :: letRec bs := by
          simp [bs', letRec, List.reverse_append]
        rw [hrev]
        exact ⟨dp, head, idxp, fidp, unp, typ, valp, idx, hc8, hdc8, hi8, hf8, hu8, ht8',
          hv8', hbind8⟩
      let Rk1 := head' :: e :: valRaw :: tyRaw :: (fvPtrs ++ [fvRaw])
      ecallI hext hl.dec_ok H8 (allocMapAdd ext0 d' c') head' _ lps k 1#64 m9
        (withRoots H8 S0 Rk1) _ _ (withRoots_closed H8 S0 Rk1) (sep_reassoc_r hm9)
        (liveAnyIn_one H8) fun _ H10 m10 hle10 hm10 => ?_
      have hde10 := hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 Rk1)
        (withRoots_mem (by simp [Rk1])) hde8
      have hdV10 := hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 Rk1)
        (withRoots_mem (by simp [Rk1])) hdV8
      have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 Rk1)
        (withRoots_mem (by simp [Rk1])) hdT8
      have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H8 S0 Rk1)
        (fun _ hp => withRoots_mem (by simp [Rk1, hp])) hrel8'
      have hbind10 := liveLetBindersIn_mono_on hle10 (withRoots_closed H8 S0 Rk1)
        (fun _ _ hS h => hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 Rk1) hS h)
        (withRoots_mem (by simp [Rk1])) hbind8'
      ecallI hext hl.ctorGet_ok H10 (allocMapAdd ext0 d' c') head' _ lps k e
        (.letE nm tyE valE bodyE nd) 3#32 m10 _ _ hm10 hde10
        fun eb m11 hm11 _ _ _ _ _ _ _ _ _ _ _ _ heb _ _ _ => ?_
      have hdeb10 : den.expr H10 eb bodyE := heb rfl nm tyE valE bodyE nd rfl
      let Rk2 := head' :: eb :: tyRaw :: (fvPtrs ++ [fvRaw])
      ecallI hext hl.dec_ok H10 (allocMapAdd ext0 d' c') head' _ lps k valRaw m11
        (withRoots H10 S0 Rk2) _ _ (withRoots_closed H10 S0 Rk2) hm11
        (hl.denExpr_liveAny hdV10) fun _ H12 m12 hle12 hm12 => ?_
      have hdeb12 := hl.denExpr_mono_on hle12 (withRoots_closed H10 S0 Rk2)
        (withRoots_mem (by simp [Rk2])) hdeb10
      have hdT12 := hl.denExpr_mono_on hle12 (withRoots_closed H10 S0 Rk2)
        (withRoots_mem (by simp [Rk2])) hdT10
      have hrel12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H10 S0 Rk2)
        (fun _ hp => withRoots_mem (by simp [Rk2, hp])) hrel10
      have hbind12 := liveLetBindersIn_mono_on hle12 (withRoots_closed H10 S0 Rk2)
        (fun _ _ hS h => hl.denExpr_mono_on hle12 (withRoots_closed H10 S0 Rk2) hS h)
        (withRoots_mem (by simp [Rk2])) hbind10
      let Rk3 := head' :: eb :: (fvPtrs ++ [fvRaw])
      ecallI hext hl.dec_ok H12 (allocMapAdd ext0 d' c') head' _ lps k tyRaw m12
        (withRoots H12 S0 Rk3) _ _ (withRoots_closed H12 S0 Rk3) hm12
        (hl.denExpr_liveAny hdT12) fun _ H13 m13 hle13 hm13 => ?_
      have hdeb13 := hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 Rk3)
        (withRoots_mem (by simp [Rk3])) hdeb12
      have hrel13 := listRel_denExpr_mono_on hl hle13 (withRoots_closed H12 S0 Rk3)
        (fun _ hp => withRoots_mem (by simp [Rk3, hp])) hrel12
      have hbind13 := liveLetBindersIn_mono_on hle13 (withRoots_closed H12 S0 Rk3)
        (fun _ _ hS h => hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 Rk3) hS h)
        (withRoots_mem (by simp [Rk3])) hbind12
      have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
        hnotIn (some p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2) (List.mem_append_left _ <|
          List.mem_map.mpr ⟨(p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2), List.mem_reverse.mpr <|
            List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩) (congrArg some heq)
      have hdisj0' : ∀ p ∈ bs', ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1 := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hdisj0 p h1
        · rw [List.mem_singleton.mp h2]
          exact fun entry he => hnotIn entry (List.mem_append_right _ he)
      have hnd' : (bs'.map Prod.fst).Nodup := by
        simp only [bs', List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_singleton.mp hy] at hxy; exact hnotBs p hp hxy⟩
      have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hfrB p h1
        · rw [List.mem_singleton.mp h2]; exact hfrNew.2.2
      have hpeel' : LetPeel env lkenv lps Δ0 e0E bs' bodyE :=
        .snoc hpeel htBvr hvBvr htOrig hvOrig htrT htrV (hctxEq ▸ htyT) (hctxEq ▸ hvalT)
      have hpre' : io = true → ∃ e' T,
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
          env.HasType lps.length Δ0.toVCtx e' T := fun hio => by
        have hA' : vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries =
            (none, .vlet ty' val') :: (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) := by
          simp [bs', letBsV, vLCtxAnonOfBinders, List.reverse_append]
        rw [hA']; exact hbodyPre hio
      exact hNext H13 head' eb d' c' (fvPtrs ++ [fvRaw]) bs' m13
        (((hle08.trans (leOn_of_withRoots hle10)).trans (leOn_of_withRoots hle12)).trans
          (leOn_of_withRoots hle13)) hdn' (sep_reassoc_l hm13) hbind13 hdisj0' hdeb13
        (by simpa [bs'] using hbodyBvr) hnd' hfr' hrel13 hpeel' hpre'

private theorem inferLetCheckBranch_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 H5 ext0 sh head k Δ0 lps sn e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw fvPtrs bs m5}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    {afterChk : Mem 64 → Prop}
    (hcl0 : HeapClosed H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hle05 : LkHeapLeOn S0 H0 H5) (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm5 : (invH H5 (allocMapAdd ext0 fd fc) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k ⋆
      u64VecMem fd fs fc fvPtrs ⋆ F0) m5)
    (hbind5 : LiveLetBindersIn den.expr H5 sh (letRec bs) head)
    (hde5 : den.expr H5 e (.letE nm tyE valE bodyE nd))
    (hdT5 : den.expr H5 tyRaw (tyE.instantiatePure 0 (letFvs bs) true))
    (hdV5 : den.expr H5 valRaw (valE.instantiatePure 0 (letFvs bs) true))
    (hrel5 : ListRel (den.expr H5) fvPtrs (letFvs bs))
    (htBvr : (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hvBvr : (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hafterChk : ∀ H6 ty' val' uTy m6, LkHeapLeOn S0 H0 H6 →
      (invH H6 (allocMapAdd ext0 fd fc) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩ lps k ⋆
        (u64VecMem fd fs fc fvPtrs ⋆ F0)) m6 →
      LiveLetBindersIn den.expr H6 sh (letRec bs) head →
      den.expr H6 e (.letE nm tyE valE bodyE nd) →
      den.expr H6 tyRaw (tyE.instantiatePure 0 (letFvs bs) true) →
      den.expr H6 valRaw (valE.instantiatePure 0 (letFvs bs) true) →
      ListRel (den.expr H6) fvPtrs (letFvs bs) →
      TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (tyE.instantiatePure 0 (letFvs bs) true) ty' →
      TrExprS env lkenv lps ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        (valE.instantiatePure 0 (letFvs bs) true) val' →
      env.HasType lps.length (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx
        ty' (.sort uTy) →
      env.HasType lps.length (VLCtx.mk (vLCtxOfBinders (letBsV bs) ++ Δ0.entries)).toVCtx
        val' ty' →
      afterChk m6) :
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
  let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
  let tE := tyE.instantiatePure 0 (letFvs bs) true
  let vE := valE.instantiatePure 0 (letFvs bs) true
  have hCleanErr : ∀ H' head' d s c ps' Δ' ec m',
      LkHeapLeOn S0 H0 H' → (c ≠ 0#64 → ext0 d = none) → (∀ p ∈ ps', LiveAnyIn H' p) →
      (invH H' (allocMapAdd ext0 d c) head' Δ' lps k ⋆ u64VecMem d s c ps' ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' head' d s c ps' Δ' ec m' hle' hdn hlp hm' => by
      ecallI hext hl.objVecFree_ok H' ext0 head' Δ' lps k d s c ps' m' (withRoots H' S0 []) F0 _
        (withRoots_closed H' S0 []) hdn hlp hm' fun H1 m1 hle1 hm1 =>
        framedLctxRestore hl hext hrest hcl0 hSh0 (hle'.trans (leOn_of_withRoots hle1))
          (withRoots_closed H1 S0 []) hm1 fun H2 m2 hle2 hm2 =>
            hQ false 0#64 ec H2 m2
              ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)) hm2
              fun hc => by cases hc
  let R1 := head :: e :: tyRaw :: valRaw :: fvPtrs
  refine cCall_intro (hInferCore (S := withRoots H5 S0 R1) (withRoots_closed H5 S0 R1)
    (sep_reassoc_r hm5) hdT5 htBvr (fun hc => by cases hc)
    fun okTt tt errTt H6 m6 hle6 hm6 htt => ?_)
  have hle06 : LkHeapLeOn S0 H0 H6 := hle05.trans (leOn_of_withRoots hle6)
  have hde6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R1)
    (withRoots_mem (by simp [R1])) hde5
  have hdT6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R1)
    (withRoots_mem (by simp [R1])) hdT5
  have hdV6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R1)
    (withRoots_mem (by simp [R1])) hdV5
  have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 R1)
    (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel5
  have hbind6 := liveLetBindersIn_mono_on hle6 (withRoots_closed H5 S0 R1)
    (fun _ _ hS h => hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R1) hS h)
    (withRoots_mem (by simp [R1])) hbind5
  dsimp only
  by_cases hok : okTt = false
  · rw [ite_eq_left hok]
    ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k valRaw m6
      (withRoots H6 S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed H6 S0 _) hm6
      (hl.denExpr_liveAny hdV6) fun _ H7 m7 hle7 hm7 => ?_
    have hdT7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
      (withRoots_mem List.mem_cons_self) hdT6
    have hrel7 := listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 _)
      (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel6
    ecallI hext hl.dec_ok H7 (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw m7
      (withRoots H7 S0 fvPtrs) _ _ (withRoots_closed H7 S0 _) hm7 (hl.denExpr_liveAny hdT7)
      fun _ H8 m8 hle8 hm8 =>
        hCleanErr H8 head fd fs fc fvPtrs Δcur errTt m8
          ((hle06.trans (leOn_of_withRoots hle7)).trans (leOn_of_withRoots hle8)) hnoneF
          (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle8
            (withRoots_closed H7 S0 _) (fun _ hp => withRoots_mem hp) hrel7))
          (sep_reassoc_l hm8)
  · rw [ite_eq_right hok]
    obtain ⟨ttE, ty', tt', wT, hdtt, httBvr, _, htrT, htrTt, htyTt, httW⟩ :=
      htt (bool_ne_false hok)
    let R2 := head :: e :: tt :: tyRaw :: valRaw :: fvPtrs
    refine framedEnsureSort hl hext hEnsureSort (S := withRoots H6 S0 R2)
      (withRoots_closed H6 S0 R2) hm6 ⟨ttE, hdtt, httBvr, htrTt⟩ httW
      (fun ec H7 m7 hle7 hm7 => ?_) (fun ts uE uTy H7 m7 hle7 hm7 hdts _ hdeqT => ?_)
    · have hdtt7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdtt
      have hdV7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdV6
      have hdT7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdT6
      have hrel7 := listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel6
      ecallI hext hl.dec_ok H7 (allocMapAdd ext0 fd fc) head Δcur lps k tt m7
        (withRoots H7 S0 (valRaw :: tyRaw :: fvPtrs)) _ _ (withRoots_closed H7 S0 _) hm7
        (hl.denExpr_liveAny hdtt7) fun _ H8 m8 hle8 hm8 => ?_
      have hdV8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
        (withRoots_mem (by simp)) hdV7
      have hdT8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
        (withRoots_mem (by simp)) hdT7
      have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
        (fun _ hp => withRoots_mem (by simp [hp])) hrel7
      ecallI hext hl.dec_ok H8 (allocMapAdd ext0 fd fc) head Δcur lps k valRaw m8
        (withRoots H8 S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed H8 S0 _) hm8
        (hl.denExpr_liveAny hdV8) fun _ H9 m9 hle9 hm9 => ?_
      have hdT9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
        (withRoots_mem List.mem_cons_self) hdT8
      have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel8
      ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw m9
        (withRoots H9 S0 fvPtrs) _ _ (withRoots_closed H9 S0 _) hm9 (hl.denExpr_liveAny hdT9)
        fun _ H10 m10 hle10 hm10 =>
          hCleanErr H10 head fd fs fc fvPtrs Δcur ec m10
            ((((hle06.trans (leOn_of_withRoots hle7)).trans (leOn_of_withRoots hle8)).trans
              (leOn_of_withRoots hle9)).trans (leOn_of_withRoots hle10)) hnoneF
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle10
              (withRoots_closed H9 S0 _) (fun _ hp => withRoots_mem hp) hrel9))
            (sep_reassoc_l hm10)
    · have hle07 : LkHeapLeOn S0 H0 H7 := hle06.trans (leOn_of_withRoots hle7)
      have hde7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hde6
      have hdtt7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdtt
      have hdT7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdT6
      have hdV7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
        (withRoots_mem (by simp [R2])) hdV6
      have hrel7 := listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel6
      have hbind7 := liveLetBindersIn_mono_on hle7 (withRoots_closed H6 S0 R2)
        (fun _ _ hS h => hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2) hS h)
        (withRoots_mem (by simp [R2])) hbind6
      have htyU : env.HasType lps.length Δcur.toVCtx ty' (.sort uTy) :=
        VEnv.HasType.defeq hdeqT htyTt
      let R3 := head :: e :: ts :: tt :: tyRaw :: valRaw :: fvPtrs
      refine cCall_intro (hInferCore (S := withRoots H7 S0 R3) (withRoots_closed H7 S0 R3)
        hm7 hdV7 hvBvr (fun hc => by cases hc) fun okVt vt errVt H8 m8 hle8 hm8 hvt => ?_)
      have hle08 : LkHeapLeOn S0 H0 H8 := hle07.trans (leOn_of_withRoots hle8)
      have hde8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
        (withRoots_mem (by simp [R3])) hde7
      have hdts8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
        (withRoots_mem (by simp [R3])) hdts
      have hdtt8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
        (withRoots_mem (by simp [R3])) hdtt7
      have hdT8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
        (withRoots_mem (by simp [R3])) hdT7
      have hdV8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
        (withRoots_mem (by simp [R3])) hdV7
      have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 R3)
        (fun _ hp => withRoots_mem (by simp [R3, hp])) hrel7
      have hbind8 := liveLetBindersIn_mono_on hle8 (withRoots_closed H7 S0 R3)
        (fun _ _ hS h => hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3) hS h)
        (withRoots_mem (by simp [R3])) hbind7
      dsimp only
      by_cases hokV : okVt = false
      · rw [ite_eq_left hokV]
        ecallI hext hl.dec_ok H8 (allocMapAdd ext0 fd fc) head Δcur lps k ts m8
          (withRoots H8 S0 (tt :: valRaw :: tyRaw :: fvPtrs)) _ _ (withRoots_closed H8 S0 _)
          hm8 (hl.denExpr_liveAny hdts8) fun _ H9 m9 hle9 hm9 => ?_
        have hdtt9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
          (withRoots_mem (by simp)) hdtt8
        have hdV9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
          (withRoots_mem (by simp)) hdV8
        have hdT9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
          (withRoots_mem (by simp)) hdT8
        have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrel8
        ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k tt m9
          (withRoots H9 S0 (valRaw :: tyRaw :: fvPtrs)) _ _ (withRoots_closed H9 S0 _) hm9
          (hl.denExpr_liveAny hdtt9) fun _ H10 m10 hle10 hm10 => ?_
        have hdV10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
          (withRoots_mem (by simp)) hdV9
        have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
          (withRoots_mem (by simp)) hdT9
        have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrel9
        ecallI hext hl.dec_ok H10 (allocMapAdd ext0 fd fc) head Δcur lps k valRaw m10
          (withRoots H10 S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed H10 S0 _) hm10
          (hl.denExpr_liveAny hdV10) fun _ H11 m11 hle11 hm11 => ?_
        have hdT11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
          (withRoots_mem List.mem_cons_self) hdT10
        have hrel11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H10 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel10
        ecallI hext hl.dec_ok H11 (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw m11
          (withRoots H11 S0 fvPtrs) _ _ (withRoots_closed H11 S0 _) hm11
          (hl.denExpr_liveAny hdT11) fun _ H12 m12 hle12 hm12 =>
            hCleanErr H12 head fd fs fc fvPtrs Δcur errVt m12
              ((((hle08.trans (leOn_of_withRoots hle9)).trans (leOn_of_withRoots hle10)).trans
                (leOn_of_withRoots hle11)).trans (leOn_of_withRoots hle12)) hnoneF
              (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle12
                (withRoots_closed H11 S0 _) (fun _ hp => withRoots_mem hp) hrel11))
              (sep_reassoc_l hm12)
      · rw [ite_eq_right hokV]
        obtain ⟨vtE, val', vt', wV, hdvt, hvtBvr, _, htrV, htrVt, hvalVt, hvtW⟩ :=
          hvt (bool_ne_false hokV)
        let R4 := head :: e :: vt :: ts :: tt :: tyRaw :: valRaw :: fvPtrs
        have hDec5 : ∀ ec Hc mc, LkHeapLeOn S0 H0 Hc →
            den.expr Hc vt vtE → den.expr Hc ts (.sort uE) → den.expr Hc tt ttE →
            den.expr Hc valRaw vE → den.expr Hc tyRaw tE →
            ListRel (den.expr Hc) fvPtrs (letFvs bs) →
            (invH Hc (allocMapAdd ext0 fd fc) head Δcur lps k ⋆
              (u64VecMem fd fs fc fvPtrs ⋆ F0)) mc →
            cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))))) mc :=
          fun ec Hc mc hle0c hvtc htsc httc hvc htc hrc hmc => by
            ecallI hext hl.dec_ok Hc (allocMapAdd ext0 fd fc) head Δcur lps k vt mc
              (withRoots Hc S0 (ts :: tt :: valRaw :: tyRaw :: fvPtrs)) _ _
              (withRoots_closed Hc S0 _) hmc (hl.denExpr_liveAny hvtc)
              fun _ Hd md hled hmd => ?_
            have htsd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
              (withRoots_mem (by simp)) htsc
            have httd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
              (withRoots_mem (by simp)) httc
            have hvd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
              (withRoots_mem (by simp)) hvc
            have htd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
              (withRoots_mem (by simp)) htc
            have hrd := listRel_denExpr_mono_on hl hled (withRoots_closed Hc S0 _)
              (fun _ hp => withRoots_mem (by simp [hp])) hrc
            ecallI hext hl.dec_ok Hd (allocMapAdd ext0 fd fc) head Δcur lps k ts md
              (withRoots Hd S0 (tt :: valRaw :: tyRaw :: fvPtrs)) _ _
              (withRoots_closed Hd S0 _) hmd (hl.denExpr_liveAny htsd)
              fun _ He me hlee hme => ?_
            have htte := hl.denExpr_mono_on hlee (withRoots_closed Hd S0 _)
              (withRoots_mem (by simp)) httd
            have hve := hl.denExpr_mono_on hlee (withRoots_closed Hd S0 _)
              (withRoots_mem (by simp)) hvd
            have hte := hl.denExpr_mono_on hlee (withRoots_closed Hd S0 _)
              (withRoots_mem (by simp)) htd
            have hre := listRel_denExpr_mono_on hl hlee (withRoots_closed Hd S0 _)
              (fun _ hp => withRoots_mem (by simp [hp])) hrd
            ecallI hext hl.dec_ok He (allocMapAdd ext0 fd fc) head Δcur lps k tt me
              (withRoots He S0 (valRaw :: tyRaw :: fvPtrs)) _ _
              (withRoots_closed He S0 _) hme (hl.denExpr_liveAny htte)
              fun _ Hf mf hlef hmf => ?_
            have hvf := hl.denExpr_mono_on hlef (withRoots_closed He S0 _)
              (withRoots_mem (by simp)) hve
            have htf := hl.denExpr_mono_on hlef (withRoots_closed He S0 _)
              (withRoots_mem (by simp)) hte
            have hrf := listRel_denExpr_mono_on hl hlef (withRoots_closed He S0 _)
              (fun _ hp => withRoots_mem (by simp [hp])) hre
            ecallI hext hl.dec_ok Hf (allocMapAdd ext0 fd fc) head Δcur lps k valRaw mf
              (withRoots Hf S0 (tyRaw :: fvPtrs)) _ _ (withRoots_closed Hf S0 _) hmf
              (hl.denExpr_liveAny hvf) fun _ Hg mg hleg hmg => ?_
            have htg := hl.denExpr_mono_on hleg (withRoots_closed Hf S0 _)
              (withRoots_mem List.mem_cons_self) htf
            have hrg := listRel_denExpr_mono_on hl hleg (withRoots_closed Hf S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrf
            ecallI hext hl.dec_ok Hg (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw mg
              (withRoots Hg S0 fvPtrs) _ _ (withRoots_closed Hg S0 _) hmg
              (hl.denExpr_liveAny htg) fun _ Hh mh hleh hmh =>
                hCleanErr Hh head fd fs fc fvPtrs Δcur ec mh
                  (((((hle0c.trans (leOn_of_withRoots hled)).trans
                    (leOn_of_withRoots hlee)).trans (leOn_of_withRoots hlef)).trans
                    (leOn_of_withRoots hleg)).trans (leOn_of_withRoots hleh)) hnoneF
                  (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hleh
                    (withRoots_closed Hg S0 _) (fun _ hp => withRoots_mem hp) hrg))
                  (sep_reassoc_l hmh)
        refine framedIsDefEq hl hext hIsDefEq (S := withRoots H8 S0 R4)
          (withRoots_closed H8 S0 R4) hm8 ⟨vtE, hdvt, hvtBvr, htrVt⟩ ⟨tE, hdT8, htBvr, htrT⟩
          hvtW ⟨.sort uTy, htyU⟩ (fun ec H9 m9 hle9 hm9 =>
            hDec5 ec H9 m9 (hle08.trans (leOn_of_withRoots hle9))
              (hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
                (withRoots_mem (by simp [R4])) hdvt)
              (hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
                (withRoots_mem (by simp [R4])) hdts8)
              (hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
                (withRoots_mem (by simp [R4])) hdtt8)
              (hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
                (withRoots_mem (by simp [R4])) hdV8)
              (hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
                (withRoots_mem (by simp [R4])) hdT8)
              (listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 R4)
                (fun _ hp => withRoots_mem (by simp [R4, hp])) hrel8) hm9)
          fun eq H9 m9 hle9 hm9 heq => ?_
        have hle09 : LkHeapLeOn S0 H0 H9 := hle08.trans (leOn_of_withRoots hle9)
        have hde9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hde8
        have hdvt9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hdvt
        have hdts9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hdts8
        have hdtt9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hdtt8
        have hdV9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hdV8
        have hdT9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4)
          (withRoots_mem (by simp [R4])) hdT8
        have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 R4)
          (fun _ hp => withRoots_mem (by simp [R4, hp])) hrel8
        have hbind9 := liveLetBindersIn_mono_on hle9 (withRoots_closed H8 S0 R4)
          (fun _ _ hS h => hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R4) hS h)
          (withRoots_mem (by simp [R4])) hbind8
        by_cases heqF : eq = false
        · rw [ite_eq_left heqF]
          ecallI hext hl.ctorGet_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k e
            (.letE nm tyE valE bodyE nd) 0#32 m9 _ _ hm9 hde9
            fun ln m10 hm10 _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
          have hdLn : den.name H9 ln nm := hln rfl nm tyE valE bodyE nd rfl
          refine framedFail hl hext (S := withRoots H9 S0 R4) (withRoots_closed H9 S0 R4)
            hm10 (Or.inr (hl.denExpr_liveAny hdvt9)) (Or.inr (hl.denExpr_liveAny hdT9))
            (Or.inr (hl.denName_liveAny hdLn)) fun ec H10 m10' hle10 hm10' =>
              hDec5 ec H10 m10' (hle09.trans (leOn_of_withRoots hle10))
                (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R4)
                  (withRoots_mem (by simp [R4])) hdvt9)
                (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R4)
                  (withRoots_mem (by simp [R4])) hdts9)
                (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R4)
                  (withRoots_mem (by simp [R4])) hdtt9)
                (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R4)
                  (withRoots_mem (by simp [R4])) hdV9)
                (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R4)
                  (withRoots_mem (by simp [R4])) hdT9)
                (listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 R4)
                  (fun _ hp => withRoots_mem (by simp [R4, hp])) hrel9) hm10'
        · rw [ite_eq_right heqF]
          have hvalTy : env.HasType lps.length Δcur.toVCtx val' ty' :=
            VEnv.HasType.defeq (heq (bool_ne_false heqF)) hvalVt
          ecallI hext hl.dec_ok H9 (allocMapAdd ext0 fd fc) head Δcur lps k vt m9
            (withRoots H9 S0 R3) _ _ (withRoots_closed H9 S0 R3) hm9
            (hl.denExpr_liveAny hdvt9) fun _ H10 m10 hle10 hm10 => ?_
          have hde10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3)
            (withRoots_mem (by simp [R3])) hde9
          have hdts10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3)
            (withRoots_mem (by simp [R3])) hdts9
          have hdtt10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3)
            (withRoots_mem (by simp [R3])) hdtt9
          have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3)
            (withRoots_mem (by simp [R3])) hdT9
          have hdV10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3)
            (withRoots_mem (by simp [R3])) hdV9
          have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 R3)
            (fun _ hp => withRoots_mem (by simp [R3, hp])) hrel9
          have hbind10 := liveLetBindersIn_mono_on hle10 (withRoots_closed H9 S0 R3)
            (fun _ _ hS h => hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 R3) hS h)
            (withRoots_mem (by simp [R3])) hbind9
          ecallI hext hl.dec_ok H10 (allocMapAdd ext0 fd fc) head Δcur lps k ts m10
            (withRoots H10 S0 R2) _ _ (withRoots_closed H10 S0 R2) hm10
            (hl.denExpr_liveAny hdts10) fun _ H11 m11 hle11 hm11 => ?_
          have hde11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hde10
          have hdtt11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdtt10
          have hdT11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdT10
          have hdV11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdV10
          have hrel11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H10 S0 R2)
            (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel10
          have hbind11 := liveLetBindersIn_mono_on hle11 (withRoots_closed H10 S0 R2)
            (fun _ _ hS h => hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2) hS h)
            (withRoots_mem (by simp [R2])) hbind10
          ecallI hext hl.dec_ok H11 (allocMapAdd ext0 fd fc) head Δcur lps k tt m11
            (withRoots H11 S0 R1) _ _ (withRoots_closed H11 S0 R1) hm11
            (hl.denExpr_liveAny hdtt11) fun _ H12 m12 hle12 hm12 => ?_
          have hde12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R1)
            (withRoots_mem (by simp [R1])) hde11
          have hdT12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R1)
            (withRoots_mem (by simp [R1])) hdT11
          have hdV12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R1)
            (withRoots_mem (by simp [R1])) hdV11
          have hrel12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H11 S0 R1)
            (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel11
          have hbind12 := liveLetBindersIn_mono_on hle12 (withRoots_closed H11 S0 R1)
            (fun _ _ hS h => hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R1) hS h)
            (withRoots_mem (by simp [R1])) hbind11
          exact hafterChk H12 ty' val' uTy m12
            (((hle09.trans (leOn_of_withRoots hle10)).trans (leOn_of_withRoots hle11)).trans
              (leOn_of_withRoots hle12)) hm12 hbind12 hde12 hdT12 hdV12 hrel12 htrT htrV htyU hvalTy

private theorem inferLetLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 ext0 sh k Δ0 lps sn io e0E} {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hcl0 : HeapClosed H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Let : ∃ nm ty val b nd, e0E = .letE nm ty val b nd) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc : BitVec 64) (eE : LkExpr)
      (fvPtrs : List (BitVec 64)) (bs : List LetB) (m : Mem 64),
      letDepth eE < n → LkHeapLeOn S0 H0 H → (fc ≠ 0#64 → ext0 fd = none) →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      (invH H (allocMapAdd ext0 fd fc) head Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F0) m →
      LiveLetBindersIn den.expr H sh (letRec bs) head →
      (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      den.expr H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (den.expr H) fvPtrs (letFvs bs) → LetPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length Δ0.toVCtx e' T) →
      leanTcInferLetLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc eE fvPtrs bs m hlt hle0 hnoneF Δcur hm hbind hdisj0 hde hbvr hnd
      hfresh hrel hpeel hpre
    dsimp only [leanTcInferLetLoop]
    have hCleanErr : ∀ H' head' d s c ps' Δ' ec m',
        LkHeapLeOn S0 H0 H' → (c ≠ 0#64 → ext0 d = none) → (∀ p ∈ ps', LiveAnyIn H' p) →
        (invH H' (allocMapAdd ext0 d c) head' Δ' lps k ⋆ u64VecMem d s c ps' ⋆ F0) m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
      fun H' head' d s c ps' Δ' ec m' hle' hdn hlp hm' => by
        ecallI hext hl.objVecFree_ok H' ext0 head' Δ' lps k d s c ps' m' (withRoots H' S0 []) F0 _
          (withRoots_closed H' S0 []) hdn hlp hm' fun H1 m1 hle1 hm1 =>
          framedLctxRestore hl hext hrest hcl0 hSh0 (hle'.trans (leOn_of_withRoots hle1))
            (withRoots_closed H1 S0 []) hm1 fun H2 m2 hle2 hm2 =>
              hQ false 0#64 ec H2 m2
                ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)) hm2
                fun hc => by cases hc
    have hndV : ((letBsV bs).map Prod.fst).Nodup := by
      simpa [letBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
    ecallI hext hl.tag_ok H (allocMapAdd ext0 fd fc) head Δcur lps k e eE m _ _ (sep_reassoc_r hm)
      hde fun tag m1 hm1 _ _ hT8 _ _ _ hletT => ?_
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
      ecallI hext hl.ctorGet_ok H (allocMapAdd ext0 fd fc) head Δcur lps k e
        (.letE nm tyE valE bodyE nd) 1#32 m1 _ _ hm1 hde
        fun lTy m2 hm2 _ _ _ _ _ _ _ _ _ _ htyP _ _ _ _ _ => ?_
      have hdLTy : den.expr H lTy tyE := htyP rfl nm tyE valE bodyE nd rfl
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdLTy hrel hfsLen
        fun tyRaw H3 m3 hle3 hm3 htyRaw => ?_
      have hle03 : LkHeapLeOn S0 H0 H3 := hle0.trans hle3.to_on
      have hde3 := hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hde
      have hrel3 := listRel_denExpr_mono_on hl hle3.to_on (heapClosed_true H)
        (fun _ _ => trivial) hrel
      have hbind3 := liveLetBindersIn_mono_on hle3.to_on (heapClosed_true H)
        (fun _ _ _ h => hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial h) trivial hbind
      refine framedAdoptExpr hl hext (S := withRoots H3 S0 fvPtrs) (withRoots_closed H3 S0 _)
        (sep_reassoc_r hm3) (fun ec H4 m4 hle4 hm4 =>
          hCleanErr H4 head fd fs fc fvPtrs Δcur ec m4 (hle03.trans (leOn_of_withRoots hle4)) hnoneF
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle4
              (withRoots_closed H3 S0 _) (fun _ hp => withRoots_mem hp) hrel3))
            (sep_reassoc_l hm4)) fun htyRaw0 => ?_
      let tE := tyE.instantiatePure 0 (letFvs bs) true
      have hdT3 : den.expr H3 tyRaw tE := htyRaw htyRaw0
      have htBvr : tE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := tyE) (off := 0) (by simpa using htyBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      ecallI hext hl.ctorGet_ok H3 (allocMapAdd ext0 fd fc) head Δcur lps k e
        (.letE nm tyE valE bodyE nd) 2#32 m3 _ _ (sep_reassoc_r hm3) hde3
        fun lVal m4 hm4 _ _ _ _ _ _ _ _ _ _ _ hvalP _ _ _ _ => ?_
      have hdLVal : den.expr H3 lVal valE := hvalP rfl nm tyE valE bodyE nd rfl
      refine framedInstRev0 hl hext (sep_reassoc_l hm4) hdLVal hrel3 hfsLen
        fun valRaw H5 m5 hle5 hm5 hvalRaw => ?_
      have hle05 : LkHeapLeOn S0 H0 H5 := hle03.trans hle5.to_on
      have hde5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H3) trivial hde3
      have hdT5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H3) trivial hdT3
      have hrel5 := listRel_denExpr_mono_on hl hle5.to_on (heapClosed_true H3)
        (fun _ _ => trivial) hrel3
      have hbind5 := liveLetBindersIn_mono_on hle5.to_on (heapClosed_true H3)
        (fun _ _ _ h => hl.denExpr_mono_on hle5.to_on (heapClosed_true H3) trivial h) trivial
        hbind3
      refine framedAdoptExpr hl hext (S := withRoots H5 S0 (tyRaw :: fvPtrs))
        (withRoots_closed H5 S0 _) (sep_reassoc_r hm5) (fun ec H6 m6 hle6 hm6 => by
          have hdT6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
            (withRoots_mem List.mem_cons_self) hdT5
          have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel5
          ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k tyRaw m6
            (withRoots H6 S0 fvPtrs) _ _ (withRoots_closed H6 S0 _) hm6 (hl.denExpr_liveAny hdT6)
            fun _ H7 m7 hle7 hm7 =>
              hCleanErr H7 head fd fs fc fvPtrs Δcur ec m7
                ((hle05.trans (leOn_of_withRoots hle6)).trans (leOn_of_withRoots hle7)) hnoneF
                (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle7
                  (withRoots_closed H6 S0 _) (fun _ hp => withRoots_mem hp) hrel6))
                (sep_reassoc_l hm7)) fun hvalRaw0 => ?_
      let vE := valE.instantiatePure 0 (letFvs bs) true
      have hdV5 : den.expr H5 valRaw vE := hvalRaw hvalRaw0
      have hvBvr : vE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := valE) (off := 0) (by simpa using hvalBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      cases io
      · simp only [↓reduceIte]
        exact inferLetCheckBranch_framed hl hext hcl0 hSh0 hrest hInferCore hEnsureSort hIsDefEq
          hQ hle05 hnoneF hm5 hbind5 hde5 hdT5 hdV5 hrel5 htBvr hvBvr
          fun H6 ty' val' uTy m6 hle06 hm6 hbind6 hde6 hdT6 hdV6 hrel6 htrT htrV htyT hvalT =>
            inferLetPushBinder_framed hl hext hcl0 hSh0 hrest hQ hle06 hnoneF hm6 hbind6 hdisj0
              hde6 hdT6 hdV6 hrel6 htyBvr hvalBvr hbodyBvr htBvr hvBvr hnd hfrT hfrV hfrB hpeel
              htrT htrV htyT hvalT (fun hc => by cases hc)
              fun H' head' eb d' c' fvPtrs' bs' m' hle' hdn' hm' hbind' hdisj' hdeb' hbvr' hnd'
                hfr' hrel' hpeel' hpre' =>
                ih H' head' eb d' (fs + 1#64) c' bodyE fvPtrs' bs' m'
                  (by simp [letDepth] at hlt; omega) hle' hdn' hm' hbind' hdisj' hdeb' hbvr' hnd'
                  hfr' hrel' hpeel' hpre'
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨e', T, htrL, he'T⟩ := hpre rfl
        cases htrL with | letE htrTy htrVal htyT hvalT htrBody =>
        rename_i ty' val' uTy
        have htrT : TrExprS env lkenv lps Δcur tE ty' := by
          have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrT q hq)
            (by simpa [letBsV] using htyBvr) htrTy
          simpa [Δcur, tE, letBsV, letFvs, List.map_map, Function.comp_def] using h
        have htrV : TrExprS env lkenv lps Δcur vE val' := by
          have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrV q hq)
            (by simpa [letBsV] using hvalBvr) htrVal
          simpa [Δcur, vE, letBsV, letFvs, List.map_map, Function.comp_def] using h
        have htyTc : env.HasType lps.length Δcur.toVCtx ty' (.sort uTy) := by
          rw [hctxEq]; simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using htyT
        have hvalTc : env.HasType lps.length Δcur.toVCtx val' ty' := by
          rw [hctxEq]; simpa [VLCtx.toVCtx, letBsV_anon_toVCtx] using hvalT
        exact inferLetPushBinder_framed hl hext hcl0 hSh0 hrest hQ hle05 hnoneF
          (sep_reassoc_r hm5) hbind5 hdisj0 hde5 hdT5 hdV5 hrel5 htyBvr hvalBvr hbodyBvr
          htBvr hvBvr hnd hfrT hfrV hfrB hpeel htrT htrV htyTc hvalTc
          (fun _ => ⟨e', T, htrBody, he'T⟩)
          fun H' head' eb d' c' fvPtrs' bs' m' hle' hdn' hm' hbind' hdisj' hdeb' hbvr' hnd'
            hfr' hrel' hpeel' hpre' =>
            ih H' head' eb d' (fs + 1#64) c' bodyE fvPtrs' bs' m'
              (by simp [letDepth] at hlt; omega) hle' hdn' hm' hbind' hdisj' hdeb' hbvr' hnd'
              hfr' hrel' hpeel' hpre'
    · rw [ite_eq_right ht8]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := letPeel_nil_eq hpeel
        obtain ⟨nm, ty, v, b, nd, hlet⟩ := hE0Let; rw [hlet] at hEq; subst hEq
        exact ht8 (hletT nm ty v b nd rfl)
      exact inferLetExit_framed hl hext hcl0 hSh0 hrest hInferCore hQ hle0 hnoneF
        (sep_reassoc_l hm1) hbind hdisj0 hde hbvr hnd hfresh hrel hpeel hbsNe hpre

public section

/-- **Hardened Framed Proof (`infer_let_realizes`)**: walks `leanTcInferLetSpec` +
`leanTcInferLetLoop` end-to-end with concrete `LiveLetBindersIn`, live `avoidP`,
`MultiHeapInv` `allocMapAdd`, `LkHeapLeOn`, and `structLooseBVarRange = 0`! -/
theorem infer_let_framed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e0 io nm ty val body nd m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e0 (.letE nm ty val body nd))
    (hbvr : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.letE nm ty val body nd))
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLetSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sn H1 m1 hle1 _ hm1 hrest => ?_
  have hm1' : (invH H1 (allocMapAdd ext 0#64 0#64) head
      ⟨vLCtxOfBinders (letBsV []) ++ Δ.entries⟩ lps k ⋆ u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
    have t := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F, ← sep_assoc] at t
    simpa [allocMapAdd_zero, letBsV, vLCtxOfBinders] using t
  have hde1 := hl.denExpr_mono_on hle1.to_on (heapClosed_true H) trivial hde
  exact ⟨letDepth (.letE nm ty val body nd) + 1,
    inferLetLoop_framed hl hext (S0 := withRoots H1 S [head]) (withRoots_closed H1 S [head])
      (withRoots_mem List.mem_cons_self) hrest hInferCore hEnsureSort hIsDefEq
      (fun ok r err H' m' hle' hm' hok =>
        hQ ok r err H' m' (hle1.to_on.trans (leOn_of_withRoots hle')) hm' hok)
      ⟨nm, ty, val, body, nd, rfl⟩ (letDepth (.letE nm ty val body nd) + 1) H1 head e0 0#64 0#64
      0#64 (.letE nm ty val body nd) [] [] m1 (Nat.lt_succ_self _) (LkHeapLeOn.refl _ H1)
      (fun h => (h rfl).elim) hm1' rfl (fun _ h => by cases h) hde1 (by omega) .nil
      (fun _ h => by cases h) .nil .nil
      (fun hio => by simpa [letBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_let_framed_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpLet
