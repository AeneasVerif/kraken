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
exact `LkWorklistDropOomSafe` RC ownership (`OwnedStateRetH`/`LctxPushOwnedH`), byte-capacity
`capB`-tracked `u64VecMem`, `CtorGetValid`, and closed `structLooseBVarRange = 0` results.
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc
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

private theorem liveFootprintH_roots {H0 H : LkHeapMap} {S0 : BitVec 64 → Prop}
    {xs : List (BitVec 64)} (hlf0 : LiveFootprintH H0 S0) (hle : LkHeapLeOn S0 H0 H)
    (hnd : LkHeapNoDanglingH H) (hxs : ∀ x ∈ xs, LiveAnyIn H x) :
    LiveFootprintH H (withRoots H S0 xs) :=
  withRoots_live hnd (liveFootprintH_of_leOn hle (fun _ hp => hp) hlf0).2 hxs

private theorem framedInstRev0 {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H ext head Δ lps k eP eE data sz cap ptrs es m} {capB : Nat}
    {S : BitVec 64 → Prop} {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hlf : LiveFootprintH H S)
    (hm : (invH H ext head Δ lps k ⋆ u64VecMem data sz cap capB ptrs ⋆ F) m)
    (he : den.expr H eP eE) (hrel : ListRel (den.expr H) ptrs es) (hlen : ptrs.length = sz.toNat)
    (hk : ∀ r H' m', BorrowStepH invBase S H H' →
      (invH H' ext head Δ lps k ⋆ u64VecMem data sz cap capB ptrs ⋆ F) m' →
      (r ≠ 0#64 → FreshOwnedH invBase H H' S r ∧
        den.expr H' r (eE.instantiatePure 0 es true)) → cont r m') :
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, eP, sz, data, ()) cont m := by
  have h : Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, sz, data + 0#64 * 8#64, ()) m
      (fun r => cont r.1) (fun _ _ _ _ => False) :=
    hl.instRev_ok H ext head Δ lps k eP eE data sz cap capB ptrs es 0#64 sz m S F _ hlf hm he hrel
      (by simp [hlen]) fun r H' m' hb hm' hr => hk r H' m' hb hm' fun hr0 => by
        have htake : (es.drop (0#64 : BitVec 64).toNat).take sz.toNat = es := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [h0, List.drop_zero, ← hlen, listRel_length hrel]; exact List.take_length
        obtain ⟨hf, h1⟩ := hr hr0
        exact ⟨hf, by rwa [htake] at h1⟩
  have h0 : data + 0#64 * 8#64 = data := by simp
  rw [h0] at h
  exact cCall_extSub hext h (by decide)

private theorem listRel_denExpr_mono_on {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, (∀ p ∈ ps, S p) →
      ListRel (den.expr H) ps es → ListRel (den.expr H') ps es
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (hl.denExpr_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_denExpr_mono_on hl hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

private theorem listRel_denExpr_liveAny {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) {H : LkHeapMap} :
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

private theorem inferLetExit_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 H ext0 sh head k Δ0 lps sn io e0E e fd fs fc eE fvPtrs bs m} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH invBase den Γc k lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS : OwnedStateH invBase S0 H0 H (fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm : (invH H (allocMapAdd ext0 fd fc fCapB) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      lps k ⋆ u64VecMem fd fs fc fCapB fvPtrs ⋆ F0) m)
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
  let loc0 := fvPtrs ++ [head]
  have hndV : ((letBsV bs).map Prod.fst).Nodup := by
    simpa [letBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
  have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
  have hCleanErr : ∀ H' ec m', OwnedStateH invBase S0 H0 H' loc0 →
      (invH H' (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ⋆
        u64VecMem fd fs fc fCapB fvPtrs ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' ec m' hOS' hm' =>
      framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnoneF hm' hOS'
        fun H1 m1 _ hOS1 hm1 =>
          framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
            hQ false 0#64 ec H2 m2 (ownedStateH_to_borrow hOS2) hm2 fun hc => by cases hc
  have ⟨_, hndH, hheadL⟩ := invH_wf_sep hl (sep_reassoc_r hm)
  have hlfCur0 : LiveFootprintH H (withRoots H S0 loc0) :=
    liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact listRel_denExpr_liveAny hl hrel x h1
      · rw [List.mem_singleton.mp h2]; exact hheadL
  refine framedInstRev0 hl hext hlfCur0 hm hde hrel hfsLen fun bRaw H2 m2 hb2 hm2 hbRaw => ?_
  have hOS2b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
    (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb2
  have hrel2 := listRel_denExpr_mono_on hl hb2.1 (withRoots_closed H S0 loc0)
    (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrel
  have hbind2 := liveLetBindersIn_mono_on hb2.1 (withRoots_closed H S0 loc0)
    (fun _ _ hS h => hl.denExpr_mono_on hb2.1 (withRoots_closed H S0 loc0) hS h)
    (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hbind
  refine framedAdoptExpr hl hext (sep_reassoc_r hm2)
    (fun ec H3 m3 hext3 hm3 =>
      hCleanErr H3 ec m3 (ownedStateRetH_heapExt hOS2b hext3) (sep_reassoc_l hm3))
    fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (letFvs bs) true
  obtain ⟨hfB2, hdB2⟩ := hbRaw hbRaw0
  have hOS2 : OwnedStateH invBase S0 H0 H2 (bRaw :: loc0) :=
    ownedStateH_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRoots_left)
      (fun _ hx => withRoots_mem hx) hfB2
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
  let loc1 := bRaw :: loc0
  have ⟨_, hnd2, hheadL2⟩ := invH_wf_sep hl (sep_reassoc_r hm2)
  have hlfCur1 : LiveFootprintH H2 (withRoots H2 S0 loc1) :=
    liveFootprintH_roots hlf0 hOS2.1 hnd2 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.denExpr_liveAny hdB2
      · rcases List.mem_append.mp hx with h1 | h2
        · exact listRel_denExpr_liveAny hl hrel2 x h1
        · rw [List.mem_singleton.mp h2]; exact hheadL2
  refine cCall_intro (hInferCore (S := withRoots H2 S0 loc1) hlfCur1
    (sep_reassoc_r hm2) hdB2 hbBvr hpreB fun okR0 r0 errR0 H3 m3 hb3 hm3 hr0 => ?_)
  have hOS3b := ownedStateRetH_borrow hOS2 (fun _ => withRoots_left)
    (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb3
  have hdB3 := hl.denExpr_mono_on hb3.1 (withRoots_closed H2 S0 loc1)
    (withRoots_mem List.mem_cons_self) hdB2
  have hrel3 := listRel_denExpr_mono_on hl hb3.1 (withRoots_closed H2 S0 loc1)
    (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel2
  have hbind3 := liveLetBindersIn_mono_on hb3.1 (withRoots_closed H2 S0 loc1)
    (fun _ _ hS h => hl.denExpr_mono_on hb3.1 (withRoots_closed H2 S0 loc1) hS h)
    (withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hbind2
  dsimp only
  by_cases hok : okR0 = false
  · rw [ite_eq_left hok]
    exact framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
      hm3 hOS3b fun H4 m4 _ hOS4 hm4 => hCleanErr H4 errR0 m4 hOS4 (sep_reassoc_l hm4)
  · rw [ite_eq_right hok]
    obtain ⟨hfR0, r0E, e', r0', uR, hdr0, hr0Bvr, _, htrB, htrR0, he'R0, hr0U⟩ :=
      hr0 (bool_ne_false hok)
    have hOS3 : OwnedStateH invBase S0 H0 H3 (r0 :: loc1) :=
      ownedStateH_push_fresh (loc1 := []) (loc2 := loc1) hOS2 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) hfR0
    have hH3 : hl.invHeap H3 := by
      obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp hm3
      exact hl.invH_heap H3 _ head Δcur lps k m3a h3a
    let loc2 := r0 :: loc1
    have ⟨_, hnd3, hheadL3⟩ := invH_wf_sep hl hm3
    have hlfCur2 : LiveFootprintH H3 (withRoots H3 S0 loc2) :=
      liveFootprintH_roots hlf0 hOS3.1 hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hdr0
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdB3
          · rcases List.mem_append.mp hx with h1 | h2
            · exact listRel_denExpr_liveAny hl hrel3 x h1
            · rw [List.mem_singleton.mp h2]; exact hheadL3
    ecallI hext hl.cheapBeta_ok H3 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k r0 r0E r0' uR m3
      (withRoots H3 S0 loc2) _ _ hlfCur2 hm3 hdr0 hr0Bvr (hl.denExpr_appNumArgs_lt hH3 hdr0)
      htrR0 hr0U fun r1Raw H4 m4 hb4 hm4 hr1 => ?_
    have hOS4b := ownedStateRetH_borrow hOS3 (fun _ => withRoots_left)
      (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb4
    have hdB4 := hl.denExpr_mono_on hb4.1 (withRoots_closed H3 S0 loc2)
      (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdB3
    have hdr04 := hl.denExpr_mono_on hb4.1 (withRoots_closed H3 S0 loc2)
      (withRoots_mem List.mem_cons_self) hdr0
    have hrel4 := listRel_denExpr_mono_on hl hb4.1 (withRoots_closed H3 S0 loc2)
      (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hp)))) hrel3
    have hbind4 := liveLetBindersIn_mono_on hb4.1 (withRoots_closed H3 S0 loc2)
      (fun _ _ hS h => hl.denExpr_mono_on hb4.1 (withRoots_closed H3 S0 loc2) hS h)
      (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self)))) hbind3
    refine framedAdoptExpr hl hext hm4 (fun ec H5 m5 hext5 hm5 => ?_) fun hr10 => ?_
    · refine framedDecOwned hl hext hlf0
        (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
        hm5 (ownedStateRetH_heapExt hOS4b hext5) fun H6 m6 _ hOS6 hm6 =>
          framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
            hm6 hOS6 fun H7 m7 _ hOS7 hm7 => hCleanErr H7 ec m7 hOS7 (sep_reassoc_l hm7)
    · obtain ⟨hfR1, r1E, r1', hdr1, hr1Bvr, htrR1, hdeq⟩ := hr1 hr10
      have hOS4 : OwnedStateH invBase S0 H0 H4 (r1Raw :: loc2) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := loc2) hOS3 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfR1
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
      let loc3 := r1Raw :: loc2
      have ⟨_, hnd4, hheadL4⟩ := invH_wf_sep hl hm4
      have hlfCur3 : LiveFootprintH H4 (withRoots H4 S0 loc3) :=
        liveFootprintH_roots hlf0 hOS4.1 hnd4 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdr1
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdr04
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hl.denExpr_liveAny hdB4
              · rcases List.mem_append.mp hx with h1 | h2
                · exact listRel_denExpr_liveAny hl hrel4 x h1
                · rw [List.mem_singleton.mp h2]; exact hheadL4
      dsimp only [inferLctxMkPi]
      ecallI hext hl.mkPiLet_ok H4 (allocMapAdd ext0 fd fc fCapB) head sh Δ0 lps k fd fs fc fCapB
        fvPtrs r1Raw r1E bs m4 (withRoots H4 S0 loc3) F0 _ hlfCur3 (sep_reassoc_l hm4) hbind4 hnd
        hdisj0 hdr1 hrel4 fun res H5 m5 hb5 hm5 hres => ?_
      have hOS5b := ownedStateRetH_borrow hOS4 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb5
      have hdr15 := hl.denExpr_mono_on hb5.1 (withRoots_closed H4 S0 loc3)
        (withRoots_mem List.mem_cons_self) hdr1
      have hrel5 := listRel_denExpr_mono_on hl hb5.1 (withRoots_closed H4 S0 loc3)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel4
      dsimp only
      by_cases hres0 : res = 0#64
      · rw [ite_eq_left hres0]
        ecallI hext hl.validateFvars_ok H5 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k fd fs fc
          fCapB fvPtrs (letFvs bs) m5 F0 _ hm5 hrel5 fun okV m6 hm6 => ?_
        dsimp only
        have hErrClean : ∀ ec H7 m7, OwnedStateH invBase S0 H0 H7 loc3 →
            (invH H7 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ⋆
              (u64VecMem fd fs fc fCapB fvPtrs ⋆ F0)) m7 →
            cDec Γc rt r1Raw (cDec Γc rt r0 (cDec Γc rt bRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))) m7 :=
          fun ec H7 m7 hOS7 hm7 =>
            framedDecOwned hl hext hlf0
              (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self)))) hm7 hOS7 fun H8 m8 _ hOS8 hm8 =>
              framedDecOwned hl hext hlf0
                (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
                hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
                  framedDecOwned hl hext hlf0
                    (Or.inl (List.mem_append_right _ List.mem_cons_self)) hm9 hOS9
                    fun H10 m10 _ hOS10 hm10 => hCleanErr H10 ec m10 hOS10 (sep_reassoc_l hm10)
        by_cases hokV : okV = 0#32
        · rw [ite_eq_left hokV]
          exact framedFail hl hext (sep_reassoc_r hm6) (Or.inr (hl.denExpr_liveAny hdr15))
            (Or.inl rfl) (Or.inl rfl) fun ec H7 m7 hext7 hm7 =>
              hErrClean ec H7 m7 (ownedStateRetH_heapExt hOS5b hext7) hm7
        · rw [ite_eq_right hokV]
          exact framedFail hl hext (sep_reassoc_r hm6) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H7 m7 hext7 hm7 => hErrClean ec H7 m7 (ownedStateRetH_heapExt hOS5b hext7) hm7
      · rw [ite_eq_right hres0]
        obtain ⟨hfRes, hdRes5⟩ := hres hres0
        have hOS5 : OwnedStateRetH invBase S0 H0 H5 loc3 (some res) :=
          ownedStateH_to_ret hOS4 (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx) hfRes
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))
          (sep_reassoc_r hm5) hOS5 fun H6 m6 hle6 hOS6 hm6 => ?_
        have hdRes6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
          (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hdRes5
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
          hm6 hOS6 fun H7 m7 hle7 hOS7 hm7 => ?_
        have hdRes7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
          (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hdRes6
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_append_right _ List.mem_cons_self))
          hm7 hOS7 fun H8 m8 hle8 hOS8 hm8 => ?_
        have hdRes8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
          (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hdRes7
        refine framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnoneF
          (sep_reassoc_l hm8) hOS8 fun H9 m9 hle9 hOS9 hm9 => ?_
        have hdRes9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
          (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hdRes8
        refine framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm9 hOS9
          fun H10 m10 hle10 hOS10 hm10 => ?_
        have ⟨hwf10, hnd10, _⟩ := invH_wf_sep hl hm10
        have hfFin := ownedStateRetH_finish hlf0 hwf10 hnd10 hOS10
        refine hQ true res 0#32 H10 m10 hfFin.1 hm10 fun _ => ⟨hfFin, ?_⟩
        have hdRes10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
          (withRoots_mem List.mem_cons_self) hdRes9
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

private theorem inferLetPushBinder_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 H6 ext0 sh head k Δ0 lps sn io e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw ty' val' uTy fvPtrs bs m6 n} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hSh0 : S0 sh) (hSe : S0 e)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS6 : OwnedStateH invBase S0 H0 H6 (valRaw :: tyRaw :: fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm6 : (invH H6 (allocMapAdd ext0 fd fc fCapB) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      lps k ⋆ (u64VecMem fd fs fc fCapB fvPtrs ⋆ F0)) m6)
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
    (hNext : ∀ (H : LkHeapMap) (head' eb d' c' : BitVec 64) (fCapB' : Nat)
      (fvPtrs' : List (BitVec 64)) (bs' : List LetB) (m : Mem 64),
      OwnedStateH invBase S0 H0 H (fvPtrs' ++ [head']) → (c' ≠ 0#64 → ext0 d' = none) → S0 eb →
      (invH H (allocMapAdd ext0 d' c' fCapB') head' ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩
        lps k ⋆ u64VecMem d' (fs + 1#64) c' fCapB' fvPtrs' ⋆ F0) m →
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
  have hCleanErr : ∀ H' head' d s c cB ps' Δ' ec m',
      OwnedStateH invBase S0 H0 H' (ps' ++ [head']) → (c ≠ 0#64 → ext0 d = none) →
      (invH H' (allocMapAdd ext0 d c cB) head' Δ' lps k ⋆ u64VecMem d s c cB ps' ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' head' d s c cB ps' Δ' ec m' hOS' hdn hm' =>
      framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hdn hm' hOS'
        fun H1 m1 _ hOS1 hm1 =>
          framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
            hQ false 0#64 ec H2 m2 (ownedStateH_to_borrow hOS2) hm2 fun hc => by cases hc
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
  ecallI hext hl.ctorGet_ok H6 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k e
    (.letE nm tyE valE bodyE nd) 0#32 m6 _ _ hm6 hde6 (Or.inl rfl)
    fun ln m7 hm7 _ _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
  let loc6 := valRaw :: tyRaw :: fvPtrs ++ [head]
  have ⟨_, hnd6, hheadL6⟩ := invH_wf_sep hl hm7
  have hlfCur6 : LiveFootprintH H6 (withRoots H6 S0 loc6) :=
    liveFootprintH_roots hlf0 hOS6.1 hnd6 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.denExpr_liveAny hdV6
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hdT6
        · rcases List.mem_append.mp hx with h1 | h2
          · exact listRel_denExpr_liveAny hl hrel6 x h1
          · rw [List.mem_singleton.mp h2]; exact hheadL6
  ecallI hext hl.mkLdeclFresh_ok H6 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ln tyRaw valRaw
    nm tE vE ty' val' uTy e (.letE nm tyE valE bodyE nd) m7 (withRoots H6 S0 loc6) _ _ hlfCur6 hm7
    (hln rfl nm tyE valE bodyE nd rfl) hdT6 hdV6 htrT htrV htyT hvalT hde6
    fun fvRaw H8 m8 hfv0 hfvNe => ?_
  dsimp only [mAdoptExpr]
  by_cases h0 : fvRaw = 0#64
  · rw [ite_eq_left h0]
    obtain ⟨hb8, hm8⟩ := hfv0 h0
    have hOS8b := ownedStateRetH_borrow hOS6 (fun _ => withRoots_left)
      (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb8
    refine framedFail hl hext hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hext9 hm9 =>
        framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
          hm9 (ownedStateRetH_heapExt hOS8b hext9) fun H10 m10 _ hOS10 hm10 =>
            framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
              hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
                hCleanErr H11 head fd fs fc fCapB fvPtrs Δcur ec m11 hOS11 hnoneF
                  (sep_reassoc_l hm11)
  · rw [ite_eq_right h0]
    obtain ⟨fid, head', dp, idxp, fidp, unp, typ, valp, idx, hpPush, hm8', hc8, hdc8, hi8, hf8,
      hu8, ht8', hv8', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
    have hde8 := hl.denExpr_mono_on hpPush.1.1.to_on (heapClosed_true H6) trivial hde6
    have hrel8 := listRel_denExpr_mono_on hl hpPush.1.1.to_on (heapClosed_true H6)
      (fun _ _ => trivial) hrel6
    have hbind8 := liveLetBindersIn_mono_on hpPush.1.1.to_on (heapClosed_true H6)
      (fun _ _ _ h => hl.denExpr_mono_on hpPush.1.1.to_on (heapClosed_true H6) trivial h) trivial
      hbind6
    have hOS8_fail :
        OwnedStateH invBase S0 H0 H8 (fvRaw :: valRaw :: tyRaw :: fvPtrs ++ [head']) := by
      simpa [List.append_assoc] using
        ownedStateH_lctx_push (loc1 := []) (loc2 := valRaw :: tyRaw :: fvPtrs)
          (by simpa [List.append_assoc] using hOS6) (fun _ => withRoots_left)
          (fun x hx => by
            simp only [List.nil_append] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact withRoots_mem List.mem_cons_self
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ hx))))
          hpPush
    have hOS8_ok : OwnedStateH invBase S0 H0 H8
        (valRaw :: tyRaw :: (fvPtrs ++ [fvRaw]) ++ [head']) := by
      simpa [List.append_assoc] using
        ownedStateH_lctx_push (loc1 := valRaw :: tyRaw :: fvPtrs) (loc2 := [])
          (by simpa [List.append_assoc] using hOS6) (fun _ => withRoots_left)
          (fun x hx => by
            simp only [List.append_nil] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact withRoots_mem List.mem_cons_self
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ hx))))
          hpPush
    let bs' : List LetB := bs ++ [(fid, nm, tE, vE, ty', val')]
    have hΔ' : Δcur.pushLet (some fid) ty' val' =
        ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ := by
      simp [Δcur, bs', letBsV, vLCtxOfBinders, VLCtx.pushLet, List.reverse_append]
    rw [hΔ'] at hm8'
    let loc8 := valRaw :: tyRaw :: fvPtrs ++ [head']
    have hHead8 : head' ∈ loc8 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    have ⟨hwf8, hnd8, _⟩ := invH_wf_sep hl hm8'
    let S_push := fun p => S0 p ∨ p ∈ loc8
    have hEqPush : withInvRoots invBase H8 head' S_push =
        HeapReach H8 (fun p => S0 p ∨ invBase H8 p ∨ p ∈ loc8 ++ []) := by
      simpa [S_push] using withInvRoots_eq_list_of_mem (invBase := invBase) (H := H8)
        (S := S0) (xs := loc8) hHead8
    have hDropFv : LkDecDropSafe H8 (withInvRoots invBase H8 head' S_push) fvRaw := by
      rw [hEqPush]; exact ownedStateRetH_head_dropSafe hlf0 hwf8 hnd8 hOS8_fail
    refine framedObjVecPush hl hext (S := S_push) hnoneF hDropFv (sep_reassoc_l hm8')
      (fun H9 m9 hst9 hm9 => ?_) (fun d' c' cB' m9 hdn' hm9 => ?_)
    · have ⟨hwf9, hnd9, _⟩ := invH_wf_sep hl (sep_reassoc_r hm9)
      rw [hEqPush] at hst9
      have hOS9 := ownedStateRetH_pop_dec hwf8 hnd8 hwf9 hnd9 hOS8_fail hst9
      have hOS9s := ownedStateH_push_scalar (loc1 := []) (loc2 := loc8) (o := 1#64)
        (Or.inr (by decide)) hOS9
      refine framedDecOwned hl hext hlf0 (Or.inl hHead8) (sep_reassoc_r hm9) hOS9s
        fun H10 m10 _ hOS10 hm10 =>
          framedFail hl hext hm10 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H11 m11 hext11 hm11 =>
              framedDecOwned hl hext hlf0
                (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
                hm11 (ownedStateRetH_heapExt hOS10 hext11) fun H12 m12 _ hOS12 hm12 =>
                  framedDecOwned hl hext hlf0
                    (Or.inl (List.mem_append_right _ List.mem_cons_self)) hm12 hOS12
                    fun H13 m13 _ hOS13 hm13 =>
                      hCleanErr H13 head' fd fs fc fCapB fvPtrs _ ec m13 hOS13 hnoneF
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
      let loc8ok := valRaw :: tyRaw :: (fvPtrs ++ [fvRaw]) ++ [head']
      have hOS8s := ownedStateH_push_scalar (loc1 := []) (loc2 := loc8ok) (o := 1#64)
        (Or.inr (by decide)) hOS8_ok
      refine framedDecOwned hl hext hlf0
        (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ List.mem_cons_self))))
        (sep_reassoc_r hm9) hOS8s fun H10 m10 hle10 hOS10 hm10 => ?_
      have hde10 := hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 _) (withRoots_left hSe) hde8
      have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H8 S0 _)
        (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel8'
      have hbind10 := liveLetBindersIn_mono_on hle10 (withRoots_closed H8 S0 _)
        (fun _ _ hS h => hl.denExpr_mono_on hle10 (withRoots_closed H8 S0 _) hS h)
        (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) hbind8'
      ecallI hext hl.ctorGet_ok H10 (allocMapAdd ext0 d' c' cB') head' _ lps k e
        (.letE nm tyE valE bodyE nd) 3#32 m10 _ _ hm10 hde10 (Or.inr (Or.inr (Or.inr rfl)))
        fun eb m11 hm11 hclEb _ _ _ _ _ _ _ _ _ _ _ _ heb _ _ _ => ?_
      have hdeb10 : den.expr H10 eb bodyE := heb rfl nm tyE valE bodyE nd rfl
      have hSeb : S0 eb :=
        hclEb S0 (liveFootprintH_of_leOn hOS10.1 (fun _ hp => hp) hlf0).1 hSe
      refine framedDecOwned hl hext hlf0
        (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
        hm11 hOS10 fun H12 m12 hle12 hOS12 hm12 => ?_
      have hdeb12 := hl.denExpr_mono_on hle12 (withRoots_closed H10 S0 _)
        (withRoots_left hSeb) hdeb10
      have hrel12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H10 S0 _)
        (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_append_left _ hp)))) hrel10
      have hbind12 := liveLetBindersIn_mono_on hle12 (withRoots_closed H10 S0 _)
        (fun _ _ hS h => hl.denExpr_mono_on hle12 (withRoots_closed H10 S0 _) hS h)
        (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_append_right _ List.mem_cons_self)))) hbind10
      refine framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
        hm12 hOS12 fun H13 m13 hle13 hOS13 hm13 => ?_
      have hdeb13 := hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 _)
        (withRoots_left hSeb) hdeb12
      have hrel13 := listRel_denExpr_mono_on hl hle13 (withRoots_closed H12 S0 _)
        (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrel12
      have hbind13 := liveLetBindersIn_mono_on hle13 (withRoots_closed H12 S0 _)
        (fun _ _ hS h => hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 _) hS h)
        (withRoots_mem (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))) hbind12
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
      exact hNext H13 head' eb d' c' cB' (fvPtrs ++ [fvRaw]) bs' m13 hOS13 hdn' hSeb
        (sep_reassoc_l hm13) hbind13 hdisj0' hdeb13 (by simpa [bs'] using hbodyBvr) hnd' hfr'
        hrel13 hpeel' hpre'

private theorem inferLetCheckBranch_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 H5 ext0 sh head k Δ0 lps sn e0E e fd fs fc nm tyE valE bodyE nd
      tyRaw valRaw fvPtrs bs m5} {fCapB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    {afterChk : Mem 64 → Prop}
    (hlf0 : LiveFootprintH H0 S0) (hSh0 : S0 sh) (hSe : S0 e)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH invBase den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH invBase den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH invBase den Γc k lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS5 : OwnedStateH invBase S0 H0 H5 (valRaw :: tyRaw :: fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hm5 : (invH H5 (allocMapAdd ext0 fd fc fCapB) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      lps k ⋆ u64VecMem fd fs fc fCapB fvPtrs ⋆ F0) m5)
    (hbind5 : LiveLetBindersIn den.expr H5 sh (letRec bs) head)
    (hde5 : den.expr H5 e (.letE nm tyE valE bodyE nd))
    (hdT5 : den.expr H5 tyRaw (tyE.instantiatePure 0 (letFvs bs) true))
    (hdV5 : den.expr H5 valRaw (valE.instantiatePure 0 (letFvs bs) true))
    (hrel5 : ListRel (den.expr H5) fvPtrs (letFvs bs))
    (htBvr : (tyE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hvBvr : (valE.instantiatePure 0 (letFvs bs) true).structLooseBVarRange = 0)
    (hafterChk : ∀ H6 ty' val' uTy m6,
      OwnedStateH invBase S0 H0 H6 (valRaw :: tyRaw :: fvPtrs ++ [head]) →
      (invH H6 (allocMapAdd ext0 fd fc fCapB) head ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
        lps k ⋆ (u64VecMem fd fs fc fCapB fvPtrs ⋆ F0)) m6 →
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
  let loc0 := fvPtrs ++ [head]
  let loc1 := valRaw :: tyRaw :: loc0
  have hCleanErr : ∀ H' ec m', OwnedStateH invBase S0 H0 H' loc0 →
      (invH H' (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ⋆
        u64VecMem fd fs fc fCapB fvPtrs ⋆ F0) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
    fun H' ec m' hOS' hm' =>
      framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnoneF hm' hOS'
        fun H1 m1 _ hOS1 hm1 =>
          framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
            hQ false 0#64 ec H2 m2 (ownedStateH_to_borrow hOS2) hm2 fun hc => by cases hc
  have ⟨_, hnd5, hheadL5⟩ := invH_wf_sep hl (sep_reassoc_r hm5)
  have hlfCur1 : LiveFootprintH H5 (withRoots H5 S0 loc1) :=
    liveFootprintH_roots hlf0 hOS5.1 hnd5 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.denExpr_liveAny hdV5
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hdT5
        · rcases List.mem_append.mp hx with h1 | h2
          · exact listRel_denExpr_liveAny hl hrel5 x h1
          · rw [List.mem_singleton.mp h2]; exact hheadL5
  refine cCall_intro (hInferCore (S := withRoots H5 S0 loc1) hlfCur1
    (sep_reassoc_r hm5) hdT5 htBvr (fun hc => by cases hc)
    fun okTt tt errTt H6 m6 hb6 hm6 htt => ?_)
  have hOS6b := ownedStateRetH_borrow hOS5 (fun _ => withRoots_left)
    (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb6
  have hde6 := hl.denExpr_mono_on hb6.1 (withRoots_closed H5 S0 loc1) (withRoots_left hSe) hde5
  have hdT6 := hl.denExpr_mono_on hb6.1 (withRoots_closed H5 S0 loc1)
    (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdT5
  have hdV6 := hl.denExpr_mono_on hb6.1 (withRoots_closed H5 S0 loc1)
    (withRoots_mem List.mem_cons_self) hdV5
  have hrel6 := listRel_denExpr_mono_on hl hb6.1 (withRoots_closed H5 S0 loc1)
    (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hp)))) hrel5
  have hbind6 := liveLetBindersIn_mono_on hb6.1 (withRoots_closed H5 S0 loc1)
    (fun _ _ hS h => hl.denExpr_mono_on hb6.1 (withRoots_closed H5 S0 loc1) hS h)
    (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)))) hbind5
  dsimp only
  by_cases hok : okTt = false
  · rw [ite_eq_left hok]
    refine framedDecOwned hl hext hlf0
      (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
      hm6 hOS6b fun H7 m7 _ hOS7 hm7 =>
        framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
          hm7 hOS7 fun H8 m8 _ hOS8 hm8 => hCleanErr H8 errTt m8 hOS8 (sep_reassoc_l hm8)
  · rw [ite_eq_right hok]
    obtain ⟨hfTt, ttE, ty', tt', wT, hdtt, httBvr, _, htrT, htrTt, htyTt, httW⟩ :=
      htt (bool_ne_false hok)
    have hOS6 : OwnedStateH invBase S0 H0 H6 (tt :: loc1) :=
      ownedStateH_push_fresh (loc1 := []) (loc2 := loc1) hOS5 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) hfTt
    let loc2 := tt :: loc1
    have ⟨_, hnd6, hheadL6⟩ := invH_wf_sep hl hm6
    have hlfCur2 : LiveFootprintH H6 (withRoots H6 S0 loc2) :=
      liveFootprintH_roots hlf0 hOS6.1 hnd6 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hdtt
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdV6
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdT6
            · rcases List.mem_append.mp hx with h1 | h2
              · exact listRel_denExpr_liveAny hl hrel6 x h1
              · rw [List.mem_singleton.mp h2]; exact hheadL6
    have hHead2 : withRoots H6 S0 loc2 head :=
      withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
    refine framedEnsureSort hl hext hEnsureSort (S := withRoots H6 S0 loc2) hlfCur2 hHead2
      hm6 ⟨ttE, hdtt, httBvr, htrTt⟩ httW
      (fun ec H7 m7 hb7 hm7 => ?_) (fun ts uE uTy H7 m7 hfTs hm7 hdts _ hdeqT => ?_)
    · have hOS7 := ownedStateRetH_borrow hOS6 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb7
      refine framedDecOwned hl hext hlf0
        (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ List.mem_cons_self)))) hm7 hOS7 fun H8 m8 _ hOS8 hm8 =>
        framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
          hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
            framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
              hm9 hOS9 fun H10 m10 _ hOS10 hm10 => hCleanErr H10 ec m10 hOS10 (sep_reassoc_l hm10)
    · have hOS7 : OwnedStateH invBase S0 H0 H7 (ts :: loc2) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := loc2) hOS6 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfTs
      have hde7 := hl.denExpr_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (withRoots_left hSe) hde6
      have hdtt7 := hl.denExpr_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (withRoots_mem List.mem_cons_self) hdtt
      have hdV7 := hl.denExpr_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdV6
      have hdT7 := hl.denExpr_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdT6
      have hrel7 := listRel_denExpr_mono_on hl hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel6
      have hbind7 := liveLetBindersIn_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2)
        (fun _ _ hS h => hl.denExpr_mono_on hfTs.1.1 (withRoots_closed H6 S0 loc2) hS h)
        hHead2 hbind6
      have htyU : env.HasType lps.length Δcur.toVCtx ty' (.sort uTy) :=
        VEnv.HasType.defeq hdeqT htyTt
      let loc3 := ts :: loc2
      have ⟨_, hnd7, hheadL7⟩ := invH_wf_sep hl hm7
      have hlfCur3 : LiveFootprintH H7 (withRoots H7 S0 loc3) :=
        liveFootprintH_roots hlf0 hOS7.1 hnd7 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdts
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdtt7
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hl.denExpr_liveAny hdV7
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact hl.denExpr_liveAny hdT7
                · rcases List.mem_append.mp hx with h1 | h2
                  · exact listRel_denExpr_liveAny hl hrel7 x h1
                  · rw [List.mem_singleton.mp h2]; exact hheadL7
      refine cCall_intro (hInferCore (S := withRoots H7 S0 loc3) hlfCur3
        hm7 hdV7 hvBvr (fun hc => by cases hc) fun okVt vt errVt H8 m8 hb8 hm8 hvt => ?_)
      have hOS8b := ownedStateRetH_borrow hOS7 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb8
      have hde8 := hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3) (withRoots_left hSe) hde7
      have hdts8 := hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3)
        (withRoots_mem List.mem_cons_self) hdts
      have hdtt8 := hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3)
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdtt7
      have hdV8 := hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3)
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdV7
      have hdT8 := hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3)
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))) hdT7
      have hrel8 := listRel_denExpr_mono_on hl hb8.1 (withRoots_closed H7 S0 loc3)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))))) hrel7
      have hbind8 := liveLetBindersIn_mono_on hb8.1 (withRoots_closed H7 S0 loc3)
        (fun _ _ hS h => hl.denExpr_mono_on hb8.1 (withRoots_closed H7 S0 loc3) hS h)
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))))) hbind7
      dsimp only
      by_cases hokV : okVt = false
      · rw [ite_eq_left hokV]
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))) hm8 hOS8b fun H9 m9 _ hOS9 hm9 =>
          framedDecOwned hl hext hlf0
            (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self)))) hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
            framedDecOwned hl hext hlf0
              (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
              hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
                framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
                  hm11 hOS11 fun H12 m12 _ hOS12 hm12 =>
                    hCleanErr H12 errVt m12 hOS12 (sep_reassoc_l hm12)
      · rw [ite_eq_right hokV]
        obtain ⟨hfVt, vtE, val', vt', wV, hdvt, hvtBvr, _, htrV, htrVt, hvalVt, hvtW⟩ :=
          hvt (bool_ne_false hokV)
        have hOS8 : OwnedStateH invBase S0 H0 H8 (vt :: loc3) :=
          ownedStateH_push_fresh (loc1 := []) (loc2 := loc3) hOS7 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) hfVt
        let loc4 := vt :: loc3
        have hDec5 : ∀ ec Hc mc, OwnedStateH invBase S0 H0 Hc loc4 →
            (invH Hc (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ⋆
              (u64VecMem fd fs fc fCapB fvPtrs ⋆ F0)) mc →
            cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn
                  (fun m'' => Q (false, 0#64, ec, ()) m''))))))) mc :=
          fun ec Hc mc hOSc hmc =>
            framedDecOwned hl hext hlf0
              (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
              hmc hOSc fun Hd md _ hOSd hmd =>
              framedDecOwned hl hext hlf0
                (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ List.mem_cons_self))))) hmd hOSd fun He me _ hOSe hme =>
                framedDecOwned hl hext hlf0
                  (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ List.mem_cons_self)))) hme hOSe fun Hf mf _ hOSf hmf =>
                  framedDecOwned hl hext hlf0
                    (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
                    hmf hOSf fun Hg mg _ hOSg hmg =>
                    framedDecOwned hl hext hlf0
                      (Or.inl (List.mem_append_right _ List.mem_cons_self)) hmg hOSg
                      fun Hh mh _ hOSh hmh => hCleanErr Hh ec mh hOSh (sep_reassoc_l hmh)
        have ⟨_, hnd8, hheadL8⟩ := invH_wf_sep hl hm8
        have hlfCur4 : LiveFootprintH H8 (withRoots H8 S0 loc4) :=
          liveFootprintH_roots hlf0 hOS8.1 hnd8 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdvt
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hl.denExpr_liveAny hdts8
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact hl.denExpr_liveAny hdtt8
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact hl.denExpr_liveAny hdV8
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact hl.denExpr_liveAny hdT8
                    · rcases List.mem_append.mp hx with h1 | h2
                      · exact listRel_denExpr_liveAny hl hrel8 x h1
                      · rw [List.mem_singleton.mp h2]; exact hheadL8
        refine framedIsDefEq hl hext hIsDefEq (S := withRoots H8 S0 loc4) hlfCur4 hm8
          ⟨vtE, hdvt, hvtBvr, htrVt⟩ ⟨tE, hdT8, htBvr, htrT⟩ hvtW ⟨.sort uTy, htyU⟩
          (fun ec H9 m9 hb9 hm9 =>
            hDec5 ec H9 m9 (ownedStateRetH_borrow hOS8 (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb9) hm9)
          fun eq H9 m9 hb9 hm9 heq => ?_
        have hOS9 := ownedStateRetH_borrow hOS8 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb9
        have hde9 := hl.denExpr_mono_on hb9.1 (withRoots_closed H8 S0 loc4)
          (withRoots_left hSe) hde8
        have hdvt9 := hl.denExpr_mono_on hb9.1 (withRoots_closed H8 S0 loc4)
          (withRoots_mem List.mem_cons_self) hdvt
        have hdV9 := hl.denExpr_mono_on hb9.1 (withRoots_closed H8 S0 loc4)
          (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))) hdV8
        have hdT9 := hl.denExpr_mono_on hb9.1 (withRoots_closed H8 S0 loc4)
          (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) hdT8
        have hrel9 := listRel_denExpr_mono_on hl hb9.1 (withRoots_closed H8 S0 loc4)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ hp))))))) hrel8
        have hbind9 := liveLetBindersIn_mono_on hb9.1 (withRoots_closed H8 S0 loc4)
          (fun _ _ hS h => hl.denExpr_mono_on hb9.1 (withRoots_closed H8 S0 loc4) hS h)
          (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self))))))) hbind8
        by_cases heqF : eq = false
        · rw [ite_eq_left heqF]
          ecallI hext hl.ctorGet_ok H9 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k e
            (.letE nm tyE valE bodyE nd) 0#32 m9 _ _ hm9 hde9 (Or.inl rfl)
            fun ln m10 hm10 _ _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
          have hdLn : den.name H9 ln nm := hln rfl nm tyE valE bodyE nd rfl
          exact framedFail hl hext hm10 (Or.inr (hl.denExpr_liveAny hdvt9))
            (Or.inr (hl.denExpr_liveAny hdT9)) (Or.inr (hl.denName_liveAny hdLn))
            fun ec H10 m10' hext10 hm10' =>
              hDec5 ec H10 m10' (ownedStateRetH_heapExt hOS9 hext10) hm10'
        · rw [ite_eq_right heqF]
          have hvalTy : env.HasType lps.length Δcur.toVCtx val' ty' :=
            VEnv.HasType.defeq (heq (bool_ne_false heqF)) hvalVt
          refine framedDecOwned hl hext hlf0
            (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
            hm9 hOS9 fun H10 m10 hle10 hOS10 hm10 => ?_
          have hde10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
            (withRoots_left hSe) hde9
          have hdV10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hdV9
          have hdT10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))) hdT9
          have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hp))))))) hrel9
          have hbind10 := liveLetBindersIn_mono_on hle10 (withRoots_closed H9 S0 _)
            (fun _ _ hS h => hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _) hS h)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self))))))) hbind9
          refine framedDecOwned hl hext hlf0
            (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self))))) hm10 hOS10
            fun H11 m11 hle11 hOS11 hm11 => ?_
          have hde11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
            (withRoots_left hSe) hde10
          have hdV11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            hdV10
          have hdT11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hdT10
          have hrel11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H10 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))))
            hrel10
          have hbind11 := liveLetBindersIn_mono_on hle11 (withRoots_closed H10 S0 _)
            (fun _ _ hS h => hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _) hS h)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))))) hbind10
          refine framedDecOwned hl hext hlf0
            (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self)))) hm11 hOS11
            fun H12 m12 hle12 hOS12 hm12 => ?_
          have hde12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
            (withRoots_left hSe) hde11
          have hdV12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
            (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdV11
          have hdT12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            hdT11
          have hrel12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H11 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrel11
          have hbind12 := liveLetBindersIn_mono_on hle12 (withRoots_closed H11 S0 _)
            (fun _ _ hS h => hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _) hS h)
            (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) hbind11
          exact hafterChk H12 ty' val' uTy m12 hOS12 hm12 hbind12 hde12 hdT12 hdV12 hrel12
            htrT htrV htyU hvalTy

private theorem inferLetLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 ext0 sh k Δ0 lps sn io e0E} {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hSh0 : S0 sh)
    (hrest : ∀ H' ext' head' Δ' k' m' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      (invH H' ext' head' Δ' lps k' ⋆ F') m' →
      LiveAnyIn H' head' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (invH H' ext' sh Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH invBase den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH invBase den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH invBase den Γc k lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Let : ∃ nm ty val b nd, e0E = .letE nm ty val b nd) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc : BitVec 64) (fCapB : Nat) (eE : LkExpr)
      (fvPtrs : List (BitVec 64)) (bs : List LetB) (m : Mem 64),
      letDepth eE < n → OwnedStateH invBase S0 H0 H (fvPtrs ++ [head]) →
      (fc ≠ 0#64 → ext0 fd = none) → S0 e →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      (invH H (allocMapAdd ext0 fd fc fCapB) head Δcur lps k ⋆
        u64VecMem fd fs fc fCapB fvPtrs ⋆ F0) m →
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
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc fCapB eE fvPtrs bs m hlt hOS hnoneF hSe Δcur hm hbind hdisj0 hde hbvr
      hnd hfresh hrel hpeel hpre
    dsimp only [leanTcInferLetLoop]
    have hCleanErr : ∀ H' head' d s c cB ps' Δ' ec m',
        OwnedStateH invBase S0 H0 H' (ps' ++ [head']) → (c ≠ 0#64 → ext0 d = none) →
        (invH H' (allocMapAdd ext0 d c cB) head' Δ' lps k ⋆ u64VecMem d s c cB ps' ⋆ F0) m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
      fun H' head' d s c cB ps' Δ' ec m' hOS' hdn hm' =>
        framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hdn hm' hOS'
          fun H1 m1 _ hOS1 hm1 =>
            framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
              hQ false 0#64 ec H2 m2 (ownedStateH_to_borrow hOS2) hm2 fun hc => by cases hc
    have hndV : ((letBsV bs).map Prod.fst).Nodup := by
      simpa [letBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
    ecallI hext hl.tag_ok H (allocMapAdd ext0 fd fc fCapB) head Δcur lps k e eE m _ _
      (sep_reassoc_r hm) hde fun tag m1 hm1 _ _ hT8 _ _ _ hletT => ?_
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
      ecallI hext hl.ctorGet_ok H (allocMapAdd ext0 fd fc fCapB) head Δcur lps k e
        (.letE nm tyE valE bodyE nd) 1#32 m1 _ _ hm1 hde (Or.inr (Or.inl rfl))
        fun lTy m2 hm2 _ _ _ _ _ _ _ _ _ _ _ htyP _ _ _ _ _ => ?_
      have hdLTy : den.expr H lTy tyE := htyP rfl nm tyE valE bodyE nd rfl
      let loc0 := fvPtrs ++ [head]
      have ⟨_, hndH, hheadL⟩ := invH_wf_sep hl hm2
      have hlfCur0 : LiveFootprintH H (withRoots H S0 loc0) :=
        liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact listRel_denExpr_liveAny hl hrel x h1
          · rw [List.mem_singleton.mp h2]; exact hheadL
      refine framedInstRev0 hl hext hlfCur0 (sep_reassoc_l hm2) hdLTy hrel hfsLen
        fun tyRaw H3 m3 hb3 hm3 htyRaw => ?_
      have hOS3b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb3
      have hde3 := hl.denExpr_mono_on hb3.1 (withRoots_closed H S0 loc0) (withRoots_left hSe) hde
      have hrel3 := listRel_denExpr_mono_on hl hb3.1 (withRoots_closed H S0 loc0)
        (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrel
      have hbind3 := liveLetBindersIn_mono_on hb3.1 (withRoots_closed H S0 loc0)
        (fun _ _ hS h => hl.denExpr_mono_on hb3.1 (withRoots_closed H S0 loc0) hS h)
        (withRoots_mem (List.mem_append_right _ List.mem_cons_self)) hbind
      refine framedAdoptExpr hl hext (sep_reassoc_r hm3)
        (fun ec H4 m4 hext4 hm4 =>
          hCleanErr H4 head fd fs fc fCapB fvPtrs Δcur ec m4 (ownedStateRetH_heapExt hOS3b hext4)
            hnoneF (sep_reassoc_l hm4)) fun htyRaw0 => ?_
      let tE := tyE.instantiatePure 0 (letFvs bs) true
      obtain ⟨hfT3, hdT3⟩ := htyRaw htyRaw0
      have hOS3 : OwnedStateH invBase S0 H0 H3 (tyRaw :: loc0) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfT3
      have htBvr : tE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := tyE) (off := 0) (by simpa using htyBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      ecallI hext hl.ctorGet_ok H3 (allocMapAdd ext0 fd fc fCapB) head Δcur lps k e
        (.letE nm tyE valE bodyE nd) 2#32 m3 _ _ (sep_reassoc_r hm3) hde3
        (Or.inr (Or.inr (Or.inl rfl)))
        fun lVal m4 hm4 _ _ _ _ _ _ _ _ _ _ _ _ hvalP _ _ _ _ => ?_
      have hdLVal : den.expr H3 lVal valE := hvalP rfl nm tyE valE bodyE nd rfl
      let locT := tyRaw :: loc0
      have ⟨_, hnd3, hheadL3⟩ := invH_wf_sep hl hm4
      have hlfCurT : LiveFootprintH H3 (withRoots H3 S0 locT) :=
        liveFootprintH_roots hlf0 hOS3.1 hnd3 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdT3
          · rcases List.mem_append.mp hx with h1 | h2
            · exact listRel_denExpr_liveAny hl hrel3 x h1
            · rw [List.mem_singleton.mp h2]; exact hheadL3
      refine framedInstRev0 hl hext hlfCurT (sep_reassoc_l hm4) hdLVal hrel3 hfsLen
        fun valRaw H5 m5 hb5 hm5 hvalRaw => ?_
      have hOS5b := ownedStateRetH_borrow hOS3 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb5
      have hde5 := hl.denExpr_mono_on hb5.1 (withRoots_closed H3 S0 locT) (withRoots_left hSe) hde3
      have hdT5 := hl.denExpr_mono_on hb5.1 (withRoots_closed H3 S0 locT)
        (withRoots_mem List.mem_cons_self) hdT3
      have hrel5 := listRel_denExpr_mono_on hl hb5.1 (withRoots_closed H3 S0 locT)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrel3
      have hbind5 := liveLetBindersIn_mono_on hb5.1 (withRoots_closed H3 S0 locT)
        (fun _ _ hS h => hl.denExpr_mono_on hb5.1 (withRoots_closed H3 S0 locT) hS h)
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) hbind3
      refine framedAdoptExpr hl hext (sep_reassoc_r hm5)
        (fun ec H6 m6 hext6 hm6 =>
          framedDecOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
            hm6 (ownedStateRetH_heapExt hOS5b hext6) fun H7 m7 _ hOS7 hm7 =>
              hCleanErr H7 head fd fs fc fCapB fvPtrs Δcur ec m7 hOS7 hnoneF (sep_reassoc_l hm7))
        fun hvalRaw0 => ?_
      let vE := valE.instantiatePure 0 (letFvs bs) true
      obtain ⟨hfV5, hdV5⟩ := hvalRaw hvalRaw0
      have hOS5 : OwnedStateH invBase S0 H0 H5 (valRaw :: tyRaw :: loc0) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := locT) hOS3 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfV5
      have hvBvr : vE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := valE) (off := 0) (by simpa using hvalBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      cases io
      · simp only [↓reduceIte]
        exact inferLetCheckBranch_framed hl hext hlf0 hSh0 hSe hrest hInferCore hEnsureSort hIsDefEq
          hQ hOS5 hnoneF hm5 hbind5 hde5 hdT5 hdV5 hrel5 htBvr hvBvr
          fun H6 ty' val' uTy m6 hOS6 hm6 hbind6 hde6 hdT6 hdV6 hrel6 htrT htrV htyT hvalT =>
            inferLetPushBinder_framed hl hext hlf0 hSh0 hSe hrest hQ hOS6 hnoneF hm6 hbind6 hdisj0
              hde6 hdT6 hdV6 hrel6 htyBvr hvalBvr hbodyBvr htBvr hvBvr hnd hfrT hfrV hfrB hpeel
              htrT htrV htyT hvalT (fun hc => by cases hc)
              fun H' head' eb d' c' cB' fvPtrs' bs' m' hOS' hdn' hSeb' hm' hbind' hdisj' hdeb'
                hbvr' hnd' hfr' hrel' hpeel' hpre' =>
                ih H' head' eb d' (fs + 1#64) c' cB' bodyE fvPtrs' bs' m'
                  (by simp [letDepth] at hlt; omega) hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
                  hnd' hfr' hrel' hpeel' hpre'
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
        exact inferLetPushBinder_framed hl hext hlf0 hSh0 hSe hrest hQ hOS5 hnoneF
          (sep_reassoc_r hm5) hbind5 hdisj0 hde5 hdT5 hdV5 hrel5 htyBvr hvalBvr hbodyBvr
          htBvr hvBvr hnd hfrT hfrV hfrB hpeel htrT htrV htyTc hvalTc
          (fun _ => ⟨e', T, htrBody, he'T⟩)
          fun H' head' eb d' c' cB' fvPtrs' bs' m' hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
            hnd' hfr' hrel' hpeel' hpre' =>
            ih H' head' eb d' (fs + 1#64) c' cB' bodyE fvPtrs' bs' m'
              (by simp [letDepth] at hlt; omega) hOS' hdn' hSeb' hm' hbind' hdisj' hdeb' hbvr'
              hnd' hfr' hrel' hpeel' hpre'
    · rw [ite_eq_right ht8]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := letPeel_nil_eq hpeel
        obtain ⟨nm, ty, v, b, nd, hlet⟩ := hE0Let; rw [hlet] at hEq; subst hEq
        exact ht8 (hletT nm ty v b nd rfl)
      exact inferLetExit_framed hl hext hlf0 hSh0 hrest hInferCore hQ hOS hnoneF
        (sep_reassoc_l hm1) hbind hdisj0 hde hbvr hnd hfresh hrel hpeel hbsNe hpre

public section

/-- **Hardened Framed Proof (`infer_let_realizes`)**: walks `leanTcInferLetSpec` +
`leanTcInferLetLoop` end-to-end with exact `LkWorklistDropOomSafe` RC ownership, concrete
`LiveLetBindersIn`, live `avoidP`, byte-capacity `capB`-tracked `u64VecMem`, `CtorGetValid`,
and `structLooseBVarRange = 0`! -/
theorem infer_let_framed_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e0 io nm ty val body nd m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e0 (.letE nm ty val body nd))
    (hbvr : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.letE nm ty val body nd))
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH invBase den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH invBase den Γc k lps)
    (hIsDefEq : TcIsDefEqHypH env lkenv tc invH invBase den Γc k lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H H' S r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLetSpec]
  have ⟨_, hnd0, hheadL⟩ := invH_wf_sep hl hm
  let S0 := withRoots H S [head, e0]
  have hlf0 : LiveFootprintH H S0 := withRoots_live hnd0 hlf.2 (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hheadL
    · rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hde)
  have hSh0 : S0 head := withRoots_mem List.mem_cons_self
  have hSe0 : S0 e0 := withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sn H1 m1 hext1 hfr1 _ hm1 hrest => ?_
  have hm1' : (invH H1 (allocMapAdd ext 0#64 0#64 0) head
      ⟨vLCtxOfBinders (letBsV []) ++ Δ.entries⟩ lps k ⋆ u64VecMem 0#64 0#64 0#64 0 [] ⋆ F) m1 := by
    have t := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F, ← sep_assoc] at t
    simpa [allocMapAdd_zero, letBsV, vLCtxOfBinders] using t
  have hOS1 : OwnedStateH invBase S0 H H1 ([] ++ [head]) :=
    ownedStateH_push_fresh (loc1 := []) (loc2 := []) (ownedStateH_refl invBase S0 H)
      (fun _ hp => hp) (fun _ hx => by cases hx) (hfr1 S0)
  have hde1 := hl.denExpr_mono_on hext1.1.to_on (heapClosed_true H) trivial hde
  exact ⟨letDepth (.letE nm ty val body nd) + 1,
    inferLetLoop_framed hl hext hlf0 hSh0 hrest hInferCore hEnsureSort hIsDefEq
      (fun ok r err H' m' hb' hm' hok =>
        hQ ok r err H' m' (borrowStepH_anti (fun _ => withRoots_left) hb') hm' fun h =>
          let ⟨hf, hp⟩ := hok h; ⟨freshOwnedH_anti (fun _ => withRoots_left) hf, hp⟩)
      ⟨nm, ty, val, body, nd, rfl⟩ (letDepth (.letE nm ty val body nd) + 1) H1 head e0 0#64 0#64
      0#64 0 (.letE nm ty val body nd) [] [] m1 (Nat.lt_succ_self _) hOS1 (fun h => (h rfl).elim)
      hSe0 hm1' rfl (fun _ h => by cases h) hde1 (by omega) .nil (fun _ h => by cases h) .nil .nil
      (fun hio => by simpa [letBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_let_framed_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpLet
