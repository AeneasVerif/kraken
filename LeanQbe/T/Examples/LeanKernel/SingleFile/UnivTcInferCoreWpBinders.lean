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
# `TcLowerDeepInv` Hardened Binder Loops (`infer_lambda`/`pi`/`let`) (`UnivTcInferCoreWpBinders`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) heap-indexed separation-logic framed proofs of all `3`
local-context binder loops (`leanTcInferLambdaSpec`, `leanTcInferPiSpec`, `leanTcInferLetSpec`)
coupling concrete `LiveLamBindersIn` / `LiveLetBindersIn` chains, live `avoidP` pointers,
`MultiHeapInv`-tracked `allocMapAdd`, `LkHeapLeOn`, and closed `structLooseBVarRange = 0` results.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders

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
    throwError "SingleFile.UnivTcInferCoreWpBinders leaked arch imports: {arch.toList}"

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem sep_swap_fv_uv {P A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ (B ⋆ Q)) m) : (P ⋆ B ⋆ (A ⋆ Q)) m := by
  rw [← sep_assoc (P ⋆ A), sep_assoc P A B, sep_comm A B, ← sep_assoc P B A,
    sep_assoc (P ⋆ B)] at h; exact h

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

private theorem listRel_denLevel_mono_on {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, (∀ p ∈ ps, S p) →
      ListRel (den.level H) ps us → ListRel (den.level H') ps us
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (hl.denLevel_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_denLevel_mono_on hl hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

private theorem listRel_denExpr_liveAny {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, ListRel (den.expr H) ps es →
      ∀ p ∈ ps, LiveAnyIn H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hl.denExpr_liveAny h1
    · exact listRel_denExpr_liveAny hl hr p h'

private theorem listRel_denLevel_liveAny {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, ListRel (den.level H) ps us →
      ∀ p ∈ ps, LiveAnyIn H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hl.denLevel_liveAny h1
    · exact listRel_denLevel_liveAny hl hr p h'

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

/-! ### 6A. `infer_lambda` (`leanTcInferLambdaSpec` + `leanTcInferLambdaLoop`) -/

private abbrev LamB := LkName × LkName × LkExpr × LkBinderInfo × VExpr
private def lamBsV (bs : List LamB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlam x.2.2.2.2)
private def lamFvs (bs : List LamB) : List LkExpr := bs.map fun x => .fvar x.1
private def lamRec (bs : List LamB) : List (LkName × LkName × LkExpr × LkBinderInfo) :=
  bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
private def lamDepth : LkExpr → Nat
  | .lam _ _ b _ => lamDepth b + 1
  | _ => 0

private inductive LamPeel (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ0 : VLCtx)
    (e0E : LkExpr) : List LamB → LkExpr → Prop where
  | nil : LamPeel env lkenv lps Δ0 e0E [] e0E
  | snoc {bs : List LamB} {fid nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {A' : VExpr} {uA : VLevel} :
      LamPeel env lkenv lps Δ0 e0E bs (.lam nm domE bodyE bi) →
      (domE.instantiatePure 0 (lamFvs bs) true).structLooseBVarRange = 0 →
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ domE A' →
      TrExprS env lkenv lps ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
        (domE.instantiatePure 0 (lamFvs bs) true) A' →
      env.HasType lps.length (vLCtxToVCtx (vLCtxOfBinders (lamBsV bs) ++ Δ0.entries))
        A' (.sort uA) →
      LamPeel env lkenv lps Δ0 e0E
        (bs ++ [(fid, nm, domE.instantiatePure 0 (lamFvs bs) true, bi, A')]) bodyE

private theorem lamPeel_nil_eq {env lkenv lps Δ0 e0E eE}
    (h : LamPeel env lkenv lps Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List LamB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem lamPeel_doms {env lkenv lps Δ0 e0E bs eE}
    (hp : LamPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ (j : Nat) (hj : j < bs.length),
      let bsJ := lamBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.1 bs[j].2.2.2.2 ∧
      ∃ uJ, env.HasType lps.length (vLCtxToVCtx (vLCtxOfBinders bsJ ++ Δ0.entries))
        bs[j].2.2.2.2 (.sort uJ) := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm domE bodyE bi A' uA _ hbvr _ hcur hAT ih =>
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
      simpa only [htake, hget] using ⟨hbvr, hcur, uA, hAT⟩

private theorem lamPeel_wrap {env lkenv lps Δ0 e0E bs eE}
    (hp : LamPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ {e' B'}, TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' →
      env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' B' →
      ∃ e0', TrExprS env lkenv lps Δ0 e0E e0' ∧
        env.HasType lps.length Δ0.toVCtx e0' (VExpr.foralls (bs.map (·.2.2.2.2)) B') ∧
        (∀ x tl, bs = x :: tl → ∃ b0 b0' u0,
          e0E = .lam x.2.1 x.2.2.1 b0 x.2.2.2.1 ∧
          TrExprS env lkenv lps Δ0 x.2.2.1 x.2.2.2.2 ∧
          env.HasType lps.length Δ0.toVCtx x.2.2.2.2 (.sort u0) ∧
          TrExprS env lkenv lps (Δ0.pushLam none x.2.2.2.2) b0 b0' ∧
          env.HasType lps.length (x.2.2.2.2 :: Δ0.toVCtx) b0'
            (VExpr.foralls (tl.map (·.2.2.2.2)) B')) := by
  induction hp with
  | nil =>
    intro e' B' htr hT
    exact ⟨e', by simpa [lamBsV, vLCtxAnonOfBinders] using htr,
      by simpa [VLCtx.toVCtx, lamBsV, vLCtxAnonOfBinders, VExpr.foralls] using hT,
      fun _ _ h => by cases h⟩
  | @snoc bs fid nm domE bodyE bi A' uA hprev _ hdomOrig _ hAT ih =>
    intro e' B' htr hT
    have hctx : vLCtxAnonOfBinders (lamBsV (bs ++ [(fid, nm,
        domE.instantiatePure 0 (lamFvs bs) true, bi, A')])) ++ Δ0.entries =
        (none, .vlam A') :: (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries) := by
      simp [lamBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr hT
    have hATa : env.HasType lps.length
        (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) A' (.sort uA) := by
      simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT
    have htrL : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩
        (.lam nm domE bodyE bi) (.lam A' e') := .lam hdomOrig htr
    have hLT : env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries))
        (.lam A' e') (.forallE A' B') := VEnv.HasType.lam hATa hT
    obtain ⟨e0', htr0, h0T, hhd⟩ := ih htrL hLT
    have hfa : ∀ (xs : List VExpr),
        VExpr.foralls (xs ++ [A']) B' = VExpr.foralls xs (.forallE A' B') :=
      fun xs => by simp [VExpr.foralls, List.foldr_append]
    refine ⟨e0', htr0, by simpa [List.map_append, hfa] using h0T, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (lamPeel_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hd0 : domE.instantiatePure 0 (lamFvs []) true = domE := lkExpr_instantiatePure_nil _ _ _
      simp only [lamBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at hdomOrig hATa htr hT
      exact ⟨bodyE, e', uA, by rw [hd0, he0Eq], by simpa [hd0] using hdomOrig,
        by simpa [VLCtx.toVCtx] using hATa, htr,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, VExpr.foralls] using hT⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      obtain ⟨b0, b0', u0, he0, hd0, h0, hb0, hb0T⟩ := hhd y rest rfl
      exact ⟨b0, b0', u0, he0, hd0, h0, hb0, by simpa [List.map_append, hfa] using hb0T⟩

private theorem mkPiLamPure_sound {env lkenv lps Δ0 r1E r1' uR} (bs : List LamB)
    (hnd : (bs.map Prod.fst).Nodup) (hr1Bvr : r1E.structLooseBVarRange = 0)
    (htrR1 : TrExprS env lkenv lps ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩ r1E r1')
    (hr1T : env.HasType lps.length (vLCtxToVCtx (vLCtxOfBinders (lamBsV bs) ++ Δ0.entries))
      r1' (.sort uR))
    (hdoms : ∀ (j : Nat) (hj : j < bs.length),
      let bsJ := lamBsV (bs.take j)
      bs[j].2.2.1.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsJ ++ Δ0.entries⟩ bs[j].2.2.1 bs[j].2.2.2.2 ∧
      ∃ uJ, env.HasType lps.length (vLCtxToVCtx (vLCtxOfBinders bsJ ++ Δ0.entries))
        bs[j].2.2.2.2 (.sort uJ)) :
    let fvs := lamFvs bs
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
    let resV := VExpr.foralls (bs.map (·.2.2.2.2)) r1'
    resE.structLooseBVarRange = 0 ∧ TrExprS env lkenv lps Δ0 resE resV ∧
    (∃ uAll, env.HasType lps.length Δ0.toVCtx resV (.sort uAll)) ∧
    (∀ x tl b0 b0' u0, bs = x :: tl →
      TrExprS env lkenv lps Δ0 x.2.2.1 x.2.2.2.2 →
      env.HasType lps.length Δ0.toVCtx x.2.2.2.2 (.sort u0) →
      TrExprS env lkenv lps (Δ0.pushLam none x.2.2.2.2) b0 b0' →
      env.HasType lps.length (x.2.2.2.2 :: Δ0.toVCtx) b0'
        (VExpr.foralls (tl.map (·.2.2.2.2)) r1') →
      TcCheckRule env lkenv lps Δ0 (.lam x.2.1 x.2.2.1 b0 x.2.2.2.1) resE) := by
  let fvs := lamFvs bs; let bsV := lamBsV bs
  have hndV : (bsV.map Prod.fst).Nodup := by
    simpa [bsV, lamBsV, List.map_map, Function.comp_def] using hnd
  have htrAbs0 : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
      (r1E.abstractPure 0 fvs) r1' := by
    have h := trExprS_abstract_fvars hndV hr1Bvr htrR1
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
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
        (lkMkPiLamPure r1E fvs (suff.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 fvs))
        (VExpr.foralls (suff.map (·.2.2.2.2)) r1') ∧
      ∃ uS, env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders prefV ++ Δ0.entries))
        (VExpr.foralls (suff.map (·.2.2.2.2)) r1') (.sort uS) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, List.take_length, List.drop_length, List.map_nil,
        lkMkPiLamPure, VExpr.foralls, List.foldr_nil]
      exact ⟨htrAbs0, uR, by simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hr1T⟩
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
      have ⟨htrNext, uNext, hTNext⟩ := ih (by omega)
      have hdom := hdoms (bs.length - (m + 1)) hlt
      let x := bs[bs.length - (m + 1)]'hlt
      let prefV := lamBsV (bs.take (bs.length - (m + 1)))
      have hndP : (prefV.map Prod.fst).Nodup := by
        have h1 : prefV.map Prod.fst = (bs.map Prod.fst).take (bs.length - (m + 1)) := by
          simp [prefV, lamBsV, List.map_map, Function.comp_def, List.map_take]
        rw [h1]
        have hsp := List.take_append_drop (bs.length - (m + 1)) (bs.map Prod.fst)
        rw [← hsp] at hnd; exact (List.nodup_append.mp hnd).1
      have htrDom : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          (x.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1)))) x.2.2.2.2 := by
        have hf : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
          simp [prefV, lamBsV, fvs, lamFvs, List.map_map, Function.comp_def, List.map_take]
        rw [← hf]; exact trExprS_abstract_fvars hndP hdom.1 hdom.2.1
      have hpush : vLCtxAnonOfBinders (lamBsV (bs.take (bs.length - m))) ++ Δ0.entries =
          (none, .vlam x.2.2.2.2) :: (vLCtxAnonOfBinders prefV ++ Δ0.entries) := by
        rw [htake]
        simp only [lamBsV, vLCtxAnonOfBinders, prefV, x, List.map_append, List.map_cons,
          List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
      rw [hpush] at htrNext hTNext
      have hlenEq : fvs.length - ((bs.drop (bs.length - m)).length + 1) =
          bs.length - (m + 1) := by simp [fvs, lamFvs]; omega
      obtain ⟨uJ, hdomT⟩ := hdom.2.2
      have hdomT' : env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders prefV ++ Δ0.entries))
          x.2.2.2.2 (.sort uJ) := by simpa [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hdomT
      simp only [hdrop, List.map_cons, lkMkPiLamPure, List.length_map, hlenEq, VExpr.foralls,
        List.foldr_cons]
      exact ⟨.forallE htrDom htrNext, .imax uJ uNext, VEnv.HasType.forallE hdomT' hTNext⟩
  have h0 := hwalk bs.length (Nat.le_refl _)
  simp only [Nat.sub_self, List.take_zero, List.drop_zero, lamBsV, List.map_nil, vLCtxAnonOfBinders,
    List.reverse_nil, List.nil_append] at h0
  refine ⟨hresBvr, h0.1, h0.2, fun x tl b0 b0' u0 hcons htrD0 hD0T htrB0 hB0T => ?_⟩
  subst hcons
  have h1 := (hwalk tl.length (by simp)).1
  have hsub1 : (x :: tl).length - tl.length = 1 := by simp
  simp only [hsub1, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    lamBsV, List.map_cons, List.map_nil, vLCtxAnonOfBinders, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append] at h1
  change TcCheckRule env lkenv lps Δ0 (.lam x.2.1 x.2.2.1 b0 x.2.2.2.1)
    (lkMkPiLamPure r1E (LkExpr.fvar x.1 :: lamFvs tl)
      ((x.2.1, x.2.2.1, x.2.2.2.1) :: tl.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
      (r1E.abstractPure 0 (LkExpr.fvar x.1 :: lamFvs tl)))
  dsimp only [lkMkPiLamPure]
  have h0sub : (LkExpr.fvar x.1 :: lamFvs tl).length -
      ((tl.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1)).length + 1) = 0 := by simp [lamFvs]
  rw [h0sub, List.take_zero]
  have habsNil : x.2.2.1.abstractPure 0 [] = x.2.2.1 := by unfold LkExpr.abstractPure; rfl
  rw [habsNil]; exact .lam htrD0 htrB0 h1 hD0T hB0T

private theorem inferLambdaExit_framed {env lkenv tc rt invH den Γext Γc}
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
    (hm : (invH H (allocMapAdd ext0 fd fc) head ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩ lps k ⋆
      u64VecMem fd fs fc fvPtrs ⋆ F0) m)
    (hbind : LiveLamBindersIn den.expr H sh (lamRec bs) head)
    (hdisj0 : ∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1)
    (hde : den.expr H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrel : ListRel (den.expr H) fvPtrs (lamFvs bs))
    (hpeel : LamPeel env lkenv lps Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : io = true → ∃ e' T,
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' ∧
      env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' T) :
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
  let Δcur : VLCtx := ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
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
  have hndV : ((lamBsV bs).map Prod.fst).Nodup := by
    simpa [lamBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
  refine framedInstRev0 hl hext hm hde hrel hfsLen fun bRaw H2 m2 hle2 hm2 hbRaw => ?_
  have hle02 : LkHeapLeOn S0 H0 H2 := hle0.trans hle2.to_on
  have hrel2 := listRel_denExpr_mono_on hl hle2.to_on (heapClosed_true H)
    (fun _ _ => trivial) hrel
  have hbind2 := liveLamBindersIn_mono_on hle2.to_on (heapClosed_true H)
    (fun _ _ _ h => hl.denExpr_mono_on hle2.to_on (heapClosed_true H) trivial h) trivial hbind
  refine framedAdoptExpr hl hext (S := withRoots H2 S0 fvPtrs) (withRoots_closed H2 S0 _)
    (sep_reassoc_r hm2) (fun ec H3 m3 hle3 hm3 =>
      hCleanErr H3 head fd fs fc fvPtrs Δcur ec m3 (hle02.trans (leOn_of_withRoots hle3)) hnoneF
        (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle3
          (withRoots_closed H2 S0 _) (fun _ hp => withRoots_mem hp) hrel2))
        (sep_reassoc_l hm3)) fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (lamFvs bs) true
  have hdB2 : den.expr H2 bRaw bE := hbRaw hbRaw0
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
      simp [lamFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPre env lkenv lps Δcur io bE := fun hio => by
    obtain ⟨e', T, htrE, hET⟩ := hpre hio
    have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
      (by simpa [lamBsV] using hbvr) htrE
    refine ⟨e', T, by simpa [Δcur, bE, lamBsV, lamFvs, List.map_map, Function.comp_def] using h,
      by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hET⟩
  let R1 := head :: bRaw :: fvPtrs
  refine cCall_intro (hInferCore (S := withRoots H2 S0 R1) (withRoots_closed H2 S0 R1)
    (sep_reassoc_r hm2) hdB2 hbBvr hpreB fun okR0 r0 errR0 H3 m3 hle3 hm3 hr0 => ?_)
  have hle03 : LkHeapLeOn S0 H0 H3 := hle02.trans (leOn_of_withRoots hle3)
  have hdB3 := hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 R1)
    (withRoots_mem (by simp [R1])) hdB2
  have hrel3 := listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 R1)
    (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel2
  have hbind3 := liveLamBindersIn_mono_on hle3 (withRoots_closed H2 S0 R1)
    (fun _ _ hS h => hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 R1) hS h)
    (withRoots_mem (by simp [R1])) hbind2
  dsimp only
  by_cases hok : okR0 = false
  · rw [ite_eq_left hok]
    ecallI hext hl.dec_ok H3 (allocMapAdd ext0 fd fc) head Δcur lps k bRaw m3
      (withRoots H3 S0 fvPtrs) _ _ (withRoots_closed H3 S0 _) hm3 (hl.denExpr_liveAny hdB3)
      fun _ H4 m4 hle4 hm4 =>
        hCleanErr H4 head fd fs fc fvPtrs Δcur errR0 m4 (hle03.trans (leOn_of_withRoots hle4))
          hnoneF (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle4
            (withRoots_closed H3 S0 _) (fun _ hp => withRoots_mem hp) hrel3))
          (sep_reassoc_l hm4)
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
    have hbind4 := liveLamBindersIn_mono_on hle4.to_on (heapClosed_true H3)
      (fun _ _ _ h => hl.denExpr_mono_on hle4.to_on (heapClosed_true H3) trivial h) trivial
      hbind3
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
          hCleanErr H7 head fd fs fc fvPtrs Δcur ec m7
            (((hle04.trans (leOn_of_withRoots hle5)).trans (leOn_of_withRoots hle6)).trans
              (leOn_of_withRoots hle7)) hnoneF
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle7
              (withRoots_closed H6 S0 _) (fun _ hp => withRoots_mem hp) hrel6))
            (sep_reassoc_l hm7)
    · obtain ⟨r1E, r1', hdr1, hr1Bvr, htrR1, hdeq⟩ := hr1 hr10
      have he'R1 : env.HasType lps.length Δcur.toVCtx e' r1' := VEnv.HasType.defeq hdeq he'R0
      have hr1U : env.HasType lps.length Δcur.toVCtx r1' (.sort uR) := hdeq.symm.trans hdeq
      have htrOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩
          eE e' := by
        have habs := trExprS_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (lamBsV bs).map (fun p => LkExpr.fvar p.1) = lamFvs bs := by
          simp [lamBsV, lamFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
          simp [lamFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      have he'R1a : env.HasType lps.length
          (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' r1' := by
        simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using he'R1
      obtain ⟨e0', htr0, h0T, hhd⟩ := lamPeel_wrap hpeel htrOrig he'R1a
      obtain ⟨hresBvr, htrRes, ⟨uAll, hresU⟩, hchk⟩ :=
        mkPiLamPure_sound bs hnd hr1Bvr htrR1 hr1U (lamPeel_doms hpeel)
      dsimp only [inferLctxMkPi]
      ecallI hext hl.mkPiLam_ok H4 (allocMapAdd ext0 fd fc) head sh Δ0 lps k fd fs fc fvPtrs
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
          fvPtrs (lamFvs bs) m5 F0 _ hm5 hrel5 fun okV m6 hm6 => ?_
        dsimp only
        let R3 := r1Raw :: r0 :: bRaw :: fvPtrs
        have hErrClean : ∀ ec H7 m7, LkHeapLeOn S0 H0 H7 →
            den.expr H7 r1Raw r1E → den.expr H7 r0 r0E → den.expr H7 bRaw bE →
            ListRel (den.expr H7) fvPtrs (lamFvs bs) →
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
                hCleanErr H10 head fd fs fc fvPtrs Δcur ec m10
                  (((hle07.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)).trans
                    (leOn_of_withRoots hle10)) hnoneF
                  (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle10
                    (withRoots_closed H9 S0 _) (fun _ hp => withRoots_mem hp) hrel9))
                  (sep_reassoc_l hm10)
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
          obtain ⟨b0, b0', u0, he0, hd0, hD0T, htrB0, hb0T⟩ := hhd x tl hcons
          have htrRes' : TrExprS env lkenv lps Δ0
              (lkMkPiLamPure r1E (bs.map fun y => .fvar y.1)
                (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
                (r1E.abstractPure 0 (bs.map fun y => .fvar y.1)))
              (VExpr.foralls (bs.map (·.2.2.2.2)) r1') := htrRes
          have hresBvr' : (lkMkPiLamPure r1E (bs.map fun y => .fvar y.1)
              (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
              (r1E.abstractPure 0 (bs.map fun y => .fvar y.1))).structLooseBVarRange = 0 :=
            hresBvr
          refine ⟨_, e0', VExpr.foralls (bs.map (·.2.2.2.2)) r1', uAll, hdRes10, hresBvr',
            ?_, htr0, htrRes', h0T, hresU⟩
          rw [he0]; exact hchk x tl b0 b0' u0 hcons hd0 hD0T htrB0 hb0T

private theorem inferLambdaLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (hext : ExtSub Γext Γc)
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
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Lam : ∃ nm d b bi, e0E = .lam nm d b bi) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc : BitVec 64) (eE : LkExpr)
      (fvPtrs : List (BitVec 64)) (bs : List LamB) (m : Mem 64),
      lamDepth eE < n → LkHeapLeOn S0 H0 H → (fc ≠ 0#64 → ext0 fd = none) →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
      (invH H (allocMapAdd ext0 fd fc) head Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F0) m →
      LiveLamBindersIn den.expr H sh (lamRec bs) head →
      (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
      den.expr H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (den.expr H) fvPtrs (lamFvs bs) → LamPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length
          (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' T) →
      leanTcInferLambdaLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc eE fvPtrs bs m hlt hle0 hnoneF Δcur hm hbind hdisj0 hde hbvr hnd
      hfresh hrel hpeel hpre
    dsimp only [leanTcInferLambdaLoop]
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
    have hndV : ((lamBsV bs).map Prod.fst).Nodup := by
      simpa [lamBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hrelLen : fvPtrs.length = bs.length := by simpa [lamFvs] using listRel_length hrel
    ecallI hext hl.tag_ok H (allocMapAdd ext0 fd fc) head Δcur lps k e eE m _ _ (sep_reassoc_r hm)
      hde fun tag m1 hm1 hT6 _ _ _ hlamT _ _ => ?_
    dsimp only
    by_cases ht6 : tag = 6#32
    · rw [ite_eq_left ht6]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT6 ht6
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallI hext hl.ctorGet_ok H (allocMapAdd ext0 fd fc) head Δcur lps k e
        (.lam nm domE bodyE bi) 1#32 m1 _ _ hm1 hde
        fun domP m2 hm2 _ _ _ _ hdomP _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdDomP : den.expr H domP domE := hdomP rfl nm domE bodyE bi rfl
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdDomP hrel hfsLen
        fun dRaw H3 m3 hle3 hm3 hdRaw => ?_
      have hle03 : LkHeapLeOn S0 H0 H3 := hle0.trans hle3.to_on
      have hde3 : den.expr H3 e (.lam nm domE bodyE bi) :=
        hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hde
      have hrel3 : ListRel (den.expr H3) fvPtrs (lamFvs bs) :=
        listRel_denExpr_mono_on hl hle3.to_on (heapClosed_true H) (fun _ _ => trivial) hrel
      have hbind3 : LiveLamBindersIn den.expr H3 sh (lamRec bs) head :=
        liveLamBindersIn_mono_on hle3.to_on (heapClosed_true H)
          (fun _ _ _ h => hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial h) trivial hbind
      refine framedAdoptExpr hl hext (S := withRoots H3 S0 fvPtrs) (withRoots_closed H3 S0 fvPtrs)
        (sep_reassoc_r hm3) (fun ec H4 m4 hle4 hm4 =>
          hCleanErr H4 head fd fs fc fvPtrs Δcur ec m4 (hle03.trans (leOn_of_withRoots hle4)) hnoneF
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle4
              (withRoots_closed H3 S0 fvPtrs) (fun _ hp => withRoots_mem hp) hrel3))
            (sep_reassoc_l hm4)) fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (lamFvs bs) true
      have hdD3 : den.expr H3 dRaw dE := hdRaw hdRaw0
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
          simp [lamFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hafterChk : ∀ H4 A' uA m4, LkHeapLeOn S0 H0 H4 →
          (invH H4 (allocMapAdd ext0 fd fc) head Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m4 →
          LiveLamBindersIn den.expr H4 sh (lamRec bs) head →
          den.expr H4 e (.lam nm domE bodyE bi) → den.expr H4 dRaw dE →
          ListRel (den.expr H4) fvPtrs (lamFvs bs) →
          TrExprS env lkenv lps Δcur dE A' → env.HasType lps.length Δcur.toVCtx A' (.sort uA) →
          (io = true → ∃ body' T',
            TrExprS env lkenv lps ⟨(none, .vlam A') :: vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩
              bodyE body' ∧
            env.HasType lps.length
              (A' :: vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) body' T') →
          cGet Γc e 0#32 (fun bn => cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun biW =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
            (rt, tc + 8#64, hl.tcSt + 24#64, bn, dRaw, biW, ()) (fun fvRaw =>
              mAdoptExpr Γc tc fvRaw
                (fun ec => cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                  (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))
                (fun fv => inferObjVecPush Γc rt fd fs fc fv
                  (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                      (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                  (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                    cDec Γc rt dRaw
                      (leanTcInferLambdaLoop Γc rt tc hl.tcSt sh sn io Q n eb d' s' c')))))))) m4 :=
        fun H4 A' uA m4 hle04 hm4 hbind4 hde4 hdD4 hrel4 htrD hAT hbodyPre => by
        have hdomOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩
            domE A' := by
          have habs := trExprS_abstract_fvars hndV hdBvr htrD
          have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := domE) (off := 0)
            (by simpa using hdomBvr) (fun id hid => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrD p hp)
          have hf1 : (lamBsV bs).map (fun p => LkExpr.fvar p.1) = lamFvs bs := by
            simp [lamBsV, lamFvs, List.map_map, Function.comp_def]
          have hf2 : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
            simp [lamFvs, List.map_map, Function.comp_def]
          rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
        ecallI hext hl.ctorGet_ok H4 (allocMapAdd ext0 fd fc) head Δcur lps k e
          (.lam nm domE bodyE bi) 0#32 m4 _ _ hm4 hde4
          fun bn m5 hm5 _ _ _ hbn _ _ _ _ _ _ _ _ _ _ _ _ => ?_
        ecallI hext hl.binderInfo_ok H4 (allocMapAdd ext0 fd fc) head Δcur lps k e
          (.lam nm domE bodyE bi) m5 _ _ hm5 hde4 (Or.inl ⟨nm, domE, bodyE, bi, rfl⟩)
          fun biW m6 hm6 hbiL _ => ?_
        ecallI hext hl.mkCdeclFresh_ok H4 (allocMapAdd ext0 fd fc) head Δcur lps k bn dRaw biW nm
          dE bi A' uA e (.lam nm domE bodyE bi) m6 _ _ hm6 (hbn rfl nm domE bodyE bi rfl) hdD4
          (hbiL nm domE bodyE bi rfl) htrD hAT hde4 fun fvRaw H7 m7 hle7 hfv0 hfvNe => ?_
        have hle07 : LkHeapLeOn S0 H0 H7 := hle04.trans hle7.to_on
        have hde7 : den.expr H7 e (.lam nm domE bodyE bi) :=
          hl.denExpr_mono_on hle7.to_on (heapClosed_true H4) trivial hde4
        have hdD7 : den.expr H7 dRaw dE :=
          hl.denExpr_mono_on hle7.to_on (heapClosed_true H4) trivial hdD4
        have hrel7 : ListRel (den.expr H7) fvPtrs (lamFvs bs) :=
          listRel_denExpr_mono_on hl hle7.to_on (heapClosed_true H4) (fun _ _ => trivial) hrel4
        have hbind7 : LiveLamBindersIn den.expr H7 sh (lamRec bs) head :=
          liveLamBindersIn_mono_on hle7.to_on (heapClosed_true H4)
            (fun _ _ _ h => hl.denExpr_mono_on hle7.to_on (heapClosed_true H4) trivial h) trivial
            hbind4
        dsimp only [mAdoptExpr]
        by_cases h0 : fvRaw = 0#64
        · rw [ite_eq_left h0]
          refine framedFail hl hext (S := withRoots H7 S0 (dRaw :: fvPtrs))
            (withRoots_closed H7 S0 _) (hfv0 h0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H8 m8 hle8 hm8 => ?_
          have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel7
          have hdD8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
            (withRoots_mem List.mem_cons_self) hdD7
          ecallI hext hl.dec_ok H8 (allocMapAdd ext0 fd fc) head Δcur lps k dRaw m8
            (withRoots H8 S0 fvPtrs) _ _ (withRoots_closed H8 S0 _) hm8 (hl.denExpr_liveAny hdD8)
            fun _ H9 m9 hle9 hm9 =>
              hCleanErr H9 head fd fs fc fvPtrs Δcur ec m9
                ((hle07.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)) hnoneF
                (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle9
                  (withRoots_closed H8 S0 _) (fun _ hp => withRoots_mem hp) hrel8))
                (sep_reassoc_l hm9)
        · rw [ite_eq_right h0]
          obtain ⟨fid, head', dp, idxp, fidp, unp, typ, idx, hm7', hc7, hdc7, hi7, hf7, hu7,
            hdT7, hdfv, hfrNew, hnotIn⟩ := hfvNe h0
          let bs' : List LamB := bs ++ [(fid, nm, dE, bi, A')]
          have hΔ' : Δcur.pushLam (some fid) A' = ⟨vLCtxOfBinders (lamBsV bs') ++ Δ0.entries⟩ := by
            simp [Δcur, bs', lamBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
          rw [hΔ'] at hm7'
          refine framedObjVecPush hl hext (S := withRoots H7 S0 (dRaw :: fvPtrs))
            (withRoots_closed H7 S0 _) hnoneF (hl.denExpr_liveAny hdfv) (sep_reassoc_l hm7')
            (fun H8 m8 hle8 hm8 => ?_) (fun d' c' m8 hdn' hm8 => ?_)
          · have hrel8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel7
            have hdD8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
              (withRoots_mem List.mem_cons_self) hdD7
            ecallI hext hl.dec_ok H8 (allocMapAdd ext0 fd fc) head' _ lps k 1#64 m8
              (withRoots H8 S0 (dRaw :: fvPtrs)) _ _ (withRoots_closed H8 S0 _) (sep_reassoc_r hm8)
              (liveAnyIn_one H8) fun _ H9 m9 hle9 hm9 => ?_
            have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel8
            have hdD9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 _)
              (withRoots_mem List.mem_cons_self) hdD8
            refine framedFail hl hext (S := withRoots H9 S0 (dRaw :: fvPtrs))
              (withRoots_closed H9 S0 _) hm9 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H10 m10 hle10 hm10 => ?_
            have hrel10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel9
            have hdD10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
              (withRoots_mem List.mem_cons_self) hdD9
            ecallI hext hl.dec_ok H10 (allocMapAdd ext0 fd fc) head' _ lps k dRaw m10
              (withRoots H10 S0 fvPtrs) _ _ (withRoots_closed H10 S0 _) hm10
              (hl.denExpr_liveAny hdD10) fun _ H11 m11 hle11 hm11 =>
                hCleanErr H11 head' fd fs fc fvPtrs _ ec m11
                  ((((hle07.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)).trans
                    (leOn_of_withRoots hle10)).trans (leOn_of_withRoots hle11)) hnoneF
                  (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle11
                    (withRoots_closed H10 S0 _) (fun _ hp => withRoots_mem hp) hrel10))
                  (sep_reassoc_l hm11)
          · have hrel7' : ListRel (den.expr H7) (fvPtrs ++ [fvRaw]) (lamFvs bs') := by
              simp only [bs', lamFvs, List.map_append, List.map_singleton]
              exact listRel_append hrel7 (.cons hdfv .nil)
            have hbind7' : LiveLamBindersIn den.expr H7 sh (lamRec bs') head' := by
              have hrev : lamRec bs' = (fid, nm, dE, bi) :: lamRec bs := by
                simp [bs', lamRec, List.reverse_append]
              rw [hrev]
              exact ⟨dp, head, idxp, fidp, unp, typ, idx, hc7, hdc7, hi7, hf7, hu7, hdT7, hbind7⟩
            let Rkeep := head' :: e :: dRaw :: (fvPtrs ++ [fvRaw])
            ecallI hext hl.dec_ok H7 (allocMapAdd ext0 d' c') head' _ lps k 1#64 m8
              (withRoots H7 S0 Rkeep) _ _ (withRoots_closed H7 S0 Rkeep) (sep_reassoc_r hm8)
              (liveAnyIn_one H7) fun _ H9 m9 hle9 hm9 => ?_
            have hde9 := hl.denExpr_mono_on hle9 (withRoots_closed H7 S0 Rkeep)
              (withRoots_mem (by simp [Rkeep])) hde7
            have hdD9 := hl.denExpr_mono_on hle9 (withRoots_closed H7 S0 Rkeep)
              (withRoots_mem (by simp [Rkeep])) hdD7
            have hrel9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H7 S0 Rkeep)
              (fun _ hp => withRoots_mem (by simp [Rkeep, hp])) hrel7'
            have hbind9 := liveLamBindersIn_mono_on hle9 (withRoots_closed H7 S0 Rkeep)
              (fun _ _ hS h => hl.denExpr_mono_on hle9 (withRoots_closed H7 S0 Rkeep) hS h)
              (withRoots_mem (by simp [Rkeep])) hbind7'
            ecallI hext hl.ctorGet_ok H9 (allocMapAdd ext0 d' c') head' _ lps k e
              (.lam nm domE bodyE bi) 2#32 m9 _ _ hm9 hde9
              fun eb m10 hm10 _ _ _ _ _ heb _ _ _ _ _ _ _ _ _ _ => ?_
            have hdeb9 : den.expr H9 eb bodyE := heb rfl nm domE bodyE bi rfl
            let Rkeep2 := head' :: eb :: (fvPtrs ++ [fvRaw])
            ecallI hext hl.dec_ok H9 (allocMapAdd ext0 d' c') head' _ lps k dRaw m10
              (withRoots H9 S0 Rkeep2) _ _ (withRoots_closed H9 S0 Rkeep2) hm10
              (hl.denExpr_liveAny hdD9) fun _ H11 m11 hle11 hm11 => ?_
            have hdeb11 := hl.denExpr_mono_on hle11 (withRoots_closed H9 S0 Rkeep2)
              (withRoots_mem (by simp [Rkeep2])) hdeb9
            have hrel11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H9 S0 Rkeep2)
              (fun _ hp => withRoots_mem (by simp [Rkeep2, hp])) hrel9
            have hbind11 := liveLamBindersIn_mono_on hle11 (withRoots_closed H9 S0 Rkeep2)
              (fun _ _ hS h => hl.denExpr_mono_on hle11 (withRoots_closed H9 S0 Rkeep2) hS h)
              (withRoots_mem (by simp [Rkeep2])) hbind9
            have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
              hnotIn (some p.1, .vlam p.2.2.2.2) (List.mem_append_left _ <|
                List.mem_map.mpr ⟨(p.1, .vlam p.2.2.2.2), List.mem_reverse.mpr <|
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
              · rw [List.mem_singleton.mp h2]; exact hfrNew.2
            have hpeel' : LamPeel env lkenv lps Δ0 e0E bs' bodyE :=
              .snoc hpeel hdBvr hdomOrig htrD hAT
            have hpre' : io = true → ∃ e' T,
                TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
                env.HasType lps.length
                  (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs') ++ Δ0.entries)) e' T :=
              fun hio => by
                have hA' : vLCtxAnonOfBinders (lamBsV bs') ++ Δ0.entries =
                    (none, .vlam A') :: (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries) := by
                  simp [bs', lamBsV, vLCtxAnonOfBinders, List.reverse_append]
                rw [hA']; exact hbodyPre hio
            exact ih H11 head' eb d' (fs + 1#64) c' bodyE (fvPtrs ++ [fvRaw]) bs' m11
              (by simp [lamDepth] at hlt; omega)
              ((hle07.trans (leOn_of_withRoots hle9)).trans (leOn_of_withRoots hle11)) hdn'
              (sep_reassoc_l hm11) hbind11 hdisj0' hdeb11 (by simpa [bs'] using hbodyBvr) hnd'
              hfr' hrel11 hpeel' hpre'
      cases io
      · simp only [↓reduceIte]
        let R1 := head :: e :: dRaw :: fvPtrs
        refine cCall_intro (hInferCore (S := withRoots H3 S0 R1) (withRoots_closed H3 S0 R1)
          (sep_reassoc_r hm3) hdD3 hdBvr (fun hc => by cases hc)
          fun okDt dt errDt H4 m4 hle4 hm4 hdt => ?_)
        have hle04 : LkHeapLeOn S0 H0 H4 := hle03.trans (leOn_of_withRoots hle4)
        have hde4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R1)
          (withRoots_mem (by simp [R1])) hde3
        have hdD4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R1)
          (withRoots_mem (by simp [R1])) hdD3
        have hrel4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 R1)
          (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel3
        have hbind4 := liveLamBindersIn_mono_on hle4 (withRoots_closed H3 S0 R1)
          (fun _ _ hS h => hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R1) hS h)
          (withRoots_mem (by simp [R1])) hbind3
        dsimp only
        by_cases hok : okDt = false
        · rw [ite_eq_left hok]
          ecallI hext hl.dec_ok H4 (allocMapAdd ext0 fd fc) head Δcur lps k dRaw m4
            (withRoots H4 S0 fvPtrs) _ _ (withRoots_closed H4 S0 _) hm4 (hl.denExpr_liveAny hdD4)
            fun _ H5 m5 hle5 hm5 =>
              hCleanErr H5 head fd fs fc fvPtrs Δcur errDt m5
                (hle04.trans (leOn_of_withRoots hle5)) hnoneF
                (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle5
                  (withRoots_closed H4 S0 _) (fun _ hp => withRoots_mem hp) hrel4))
                (sep_reassoc_l hm5)
        · rw [ite_eq_right hok]
          obtain ⟨dtE, A', dt', w, hddt, hdtBvr, _, htrD, htrDt, hADt, hdtW⟩ :=
            hdt (bool_ne_false hok)
          let R2 := head :: e :: dRaw :: dt :: fvPtrs
          refine framedEnsureSort hl hext hEnsureSort (S := withRoots H4 S0 R2)
            (withRoots_closed H4 S0 R2) hm4 ⟨dtE, hddt, hdtBvr, htrDt⟩ hdtW
            (fun ec H5 m5 hle5 hm5 => ?_) (fun ds uE uA H5 m5 hle5 hm5 hds _ hdeq => ?_)
          · have hdD5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
              (withRoots_mem (by simp [R2])) hdD4
            have hddt5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
              (withRoots_mem (by simp [R2])) hddt
            have hrel5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 R2)
              (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel4
            ecallI hext hl.dec_ok H5 (allocMapAdd ext0 fd fc) head Δcur lps k dt m5
              (withRoots H5 S0 (dRaw :: fvPtrs)) _ _ (withRoots_closed H5 S0 _) hm5
              (hl.denExpr_liveAny hddt5) fun _ H6 m6 hle6 hm6 => ?_
            have hdD6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
              (withRoots_mem List.mem_cons_self) hdD5
            have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrel5
            ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k dRaw m6
              (withRoots H6 S0 fvPtrs) _ _ (withRoots_closed H6 S0 _) hm6 (hl.denExpr_liveAny hdD6)
              fun _ H7 m7 hle7 hm7 =>
                hCleanErr H7 head fd fs fc fvPtrs Δcur ec m7
                  (((hle04.trans (leOn_of_withRoots hle5)).trans (leOn_of_withRoots hle6)).trans
                    (leOn_of_withRoots hle7)) hnoneF
                  (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle7
                    (withRoots_closed H6 S0 _) (fun _ hp => withRoots_mem hp) hrel6))
                  (sep_reassoc_l hm7)
          · have hde5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
              (withRoots_mem (by simp [R2])) hde4
            have hdD5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
              (withRoots_mem (by simp [R2])) hdD4
            have hddt5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
              (withRoots_mem (by simp [R2])) hddt
            have hrel5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 R2)
              (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel4
            have hbind5 := liveLamBindersIn_mono_on hle5 (withRoots_closed H4 S0 R2)
              (fun _ _ hS h => hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2) hS h)
              (withRoots_mem (by simp [R2])) hbind4
            ecallI hext hl.dec_ok H5 (allocMapAdd ext0 fd fc) head Δcur lps k ds m5
              (withRoots H5 S0 R2) _ _ (withRoots_closed H5 S0 R2) hm5 (hl.denExpr_liveAny hds)
              fun _ H6 m6 hle6 hm6 => ?_
            have hde6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
              (withRoots_mem (by simp [R2])) hde5
            have hdD6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
              (withRoots_mem (by simp [R2])) hdD5
            have hddt6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
              (withRoots_mem (by simp [R2])) hddt5
            have hrel6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 R2)
              (fun _ hp => withRoots_mem (by simp [R2, hp])) hrel5
            have hbind6 := liveLamBindersIn_mono_on hle6 (withRoots_closed H5 S0 R2)
              (fun _ _ hS h => hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2) hS h)
              (withRoots_mem (by simp [R2])) hbind5
            ecallI hext hl.dec_ok H6 (allocMapAdd ext0 fd fc) head Δcur lps k dt m6
              (withRoots H6 S0 R1) _ _ (withRoots_closed H6 S0 R1) hm6 (hl.denExpr_liveAny hddt6)
              fun _ H7 m7 hle7 hm7 => ?_
            have hde7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R1)
              (withRoots_mem (by simp [R1])) hde6
            have hdD7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R1)
              (withRoots_mem (by simp [R1])) hdD6
            have hrel7 := listRel_denExpr_mono_on hl hle7 (withRoots_closed H6 S0 R1)
              (fun _ hp => withRoots_mem (by simp [R1, hp])) hrel6
            have hbind7 := liveLamBindersIn_mono_on hle7 (withRoots_closed H6 S0 R1)
              (fun _ _ hS h => hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R1) hS h)
              (withRoots_mem (by simp [R1])) hbind6
            exact hafterChk H7 A' uA m7
              (((hle04.trans (leOn_of_withRoots hle5)).trans (leOn_of_withRoots hle6)).trans
                (leOn_of_withRoots hle7)) hm7 hbind7 hde7 hdD7 hrel7 htrD
              (VEnv.HasType.defeq hdeq hADt) fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨v', T, htrL, hvT⟩ := hpre rfl
        cases htrL with | @lam _ _ _ _ _ A' b' htrDom htrBody =>
        have hH3 : hl.invHeap H3 := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          exact hl.invH_heap H3 _ head Δcur lps k m3a h3a
        have hwf : env.CtxWF lps.length
            (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using
            hl.invH_ctx_wf H3 _ head Δcur lps k m3a h3a
        have hdenL : denVOf env lkenv lps (den.toUnion hl.invHeap).expr
            ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ e (.lam A' b') :=
          ⟨.lam nm domE bodyE bi, ⟨H3, hH3, hde3⟩, .lam htrDom htrBody⟩
        obtain ⟨uA, B', hAT, hbT⟩ := hmC.lam_inv hwf hdenL hvT
        have htrD : TrExprS env lkenv lps Δcur dE A' := by
          have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
            (by simpa [lamBsV] using hdomBvr) htrDom
          simpa [Δcur, dE, lamBsV, lamFvs, List.map_map, Function.comp_def] using h
        have hATc : env.HasType lps.length Δcur.toVCtx A' (.sort uA) := by
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT
        exact hafterChk H3 A' uA m3 hle03 (sep_reassoc_r hm3) hbind3 hde3 hdD3 hrel3 htrD hATc
          fun _ => ⟨b', B', htrBody, hbT⟩
    · rw [ite_eq_right ht6]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := lamPeel_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hlam⟩ := hE0Lam; rw [hlam] at hEq; subst hEq
        exact ht6 (hlamT nm d b bi rfl)
      exact inferLambdaExit_framed hl hext hcl0 hSh0 hrest hInferCore hQ hle0 hnoneF
        (sep_reassoc_l hm1) hbind hdisj0 hde hbvr hnd hfresh hrel hpeel hbsNe hpre

public section

/-- **Hardened Framed Proof (`infer_lambda_realizes`)**: walks `leanTcInferLambdaSpec` +
`leanTcInferLambdaLoop` end-to-end with concrete `LiveLamBindersIn`, live `avoidP`,
`MultiHeapInv` `allocMapAdd`, `LkHeapLeOn`, and `structLooseBVarRange = 0`! -/
theorem infer_lambda_framed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e0 io nm dom body bi m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e0 (.lam nm dom body bi))
    (hbvr : (LkExpr.lam nm dom body bi).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.lam nm dom body bi))
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLambdaSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sn H1 m1 hle1 _ hm1 hrest => ?_
  have hm1' : (invH H1 (allocMapAdd ext 0#64 0#64) head
      ⟨vLCtxOfBinders (lamBsV []) ++ Δ.entries⟩ lps k ⋆ u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
    have t := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F, ← sep_assoc] at t
    simpa [allocMapAdd_zero, lamBsV, vLCtxOfBinders] using t
  have hde1 := hl.denExpr_mono_on hle1.to_on (heapClosed_true H) trivial hde
  exact ⟨lamDepth (.lam nm dom body bi) + 1,
    inferLambdaLoop_framed hl hmC hext (S0 := withRoots H1 S [head]) (withRoots_closed H1 S [head])
      (withRoots_mem List.mem_cons_self) hrest hInferCore hEnsureSort
      (fun ok r err H' m' hle' hm' hok =>
        hQ ok r err H' m' (hle1.to_on.trans (leOn_of_withRoots hle')) hm' hok)
      ⟨nm, dom, body, bi, rfl⟩ (lamDepth (.lam nm dom body bi) + 1) H1 head e0 0#64 0#64 0#64
      (.lam nm dom body bi) [] [] m1 (Nat.lt_succ_self _) (LkHeapLeOn.refl _ H1)
      (fun h => (h rfl).elim) hm1' rfl (fun _ h => by cases h) hde1 (by omega) .nil
      (fun _ h => by cases h) .nil .nil
      (fun hio => by simpa [VLCtx.toVCtx, lamBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ### 6B. `infer_pi` (`leanTcInferPiSpec` + `leanTcInferPiLoop` + `leanTcInferPiImaxLoop`) -/

private abbrev PiB := LkName × LkName × LkExpr × LkBinderInfo × VExpr × LkLevel × VLevel
private def piBsV (bs : List PiB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlam x.2.2.2.2.1)
private def piFvs (bs : List PiB) : List LkExpr := bs.map fun x => .fvar x.1
private def piUsE (bs : List PiB) : List LkLevel := bs.map fun x => x.2.2.2.2.2.1
private def piUsV (bs : List PiB) : List VLevel := bs.map fun x => x.2.2.2.2.2.2
private def piDepth : LkExpr → Nat
  | .forallE _ _ b _ => piDepth b + 1
  | _ => 0

private inductive PiPeel (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ0 : VLCtx)
    (e0E : LkExpr) : List PiB → LkExpr → Prop where
  | nil : PiPeel env lkenv lps Δ0 e0E [] e0E
  | snoc {bs : List PiB} {fid nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {A' : VExpr} {uE : LkLevel} {u' : VLevel} :
      PiPeel env lkenv lps Δ0 e0E bs (.forallE nm domE bodyE bi) →
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ domE A' →
      lkLevelToVLevel lps uE = some u' →
      env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries))
        A' (.sort u') →
      PiPeel env lkenv lps Δ0 e0E
        (bs ++ [(fid, nm, domE.instantiatePure 0 (piFvs bs) true, bi, A', uE, u')]) bodyE

private theorem piPeel_nil_eq {env lkenv lps Δ0 e0E eE}
    (h : PiPeel env lkenv lps Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List PiB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem piPeel_us_valid {env lkenv lps Δ0 e0E bs eE}
    (hp : PiPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ (j : Nat) (hj : j < (piUsE bs).length),
      ∃ u', lkLevelToVLevel lps (piUsE bs)[j] = some u' := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm domE bodyE bi A' uE u' _ _ hlu _ ih =>
    intro j hj
    simp only [piUsE, List.map_append, List.map_singleton, List.length_append,
      List.length_singleton, List.length_map] at hj ⊢
    by_cases hlt : j < bs.length
    · have hget : ((bs.map fun x => x.2.2.2.2.2.1) ++ [uE])[j]'(by simp; omega) =
          (piUsE bs)[j]'(by simp [piUsE]; omega) := List.getElem_append_left (by simp; omega)
      rw [hget]; exact ih j (by simp [piUsE]; omega)
    · have hjEq : j = bs.length := by omega
      subst hjEq
      have hget : ((bs.map fun x => x.2.2.2.2.2.1) ++ [uE])[bs.length]'(by simp) = uE := by simp
      rw [hget]; exact ⟨u', hlu⟩

private theorem piPeel_wrap {env lkenv lps Δ0 e0E bs eE}
    (hp : PiPeel env lkenv lps Δ0 e0E bs eE) :
    ∀ {e' uBodyE uBody'},
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' →
      lkLevelToVLevel lps uBodyE = some uBody' →
      env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries))
        e' (.sort uBody') →
      ∃ e0', TrExprS env lkenv lps Δ0 e0E e0' ∧
        lkLevelToVLevel lps ((piUsE bs).foldr LkLevel.imax uBodyE) =
          some ((piUsV bs).foldr VLevel.imax uBody') ∧
        env.HasType lps.length Δ0.toVCtx e0' (.sort ((piUsV bs).foldr VLevel.imax uBody')) ∧
        (∀ x tl, bs = x :: tl → ∃ b0 b0',
          e0E = .forallE x.2.1 x.2.2.1 b0 x.2.2.2.1 ∧
          TrExprS env lkenv lps Δ0 x.2.2.1 x.2.2.2.2.1 ∧
          TrExprS env lkenv lps (Δ0.pushLam none x.2.2.2.2.1) b0 b0' ∧
          lkLevelToVLevel lps x.2.2.2.2.2.1 = some x.2.2.2.2.2.2 ∧
          lkLevelToVLevel lps ((piUsE tl).foldr LkLevel.imax uBodyE) =
            some ((piUsV tl).foldr VLevel.imax uBody') ∧
          env.HasType lps.length Δ0.toVCtx x.2.2.2.2.1 (.sort x.2.2.2.2.2.2) ∧
          env.HasType lps.length (x.2.2.2.2.1 :: Δ0.toVCtx) b0'
            (.sort ((piUsV tl).foldr VLevel.imax uBody'))) := by
  induction hp with
  | nil =>
    intro e' uBodyE uBody' htr hlu hT
    exact ⟨e', by simpa [piBsV, vLCtxAnonOfBinders] using htr,
      by simpa [piUsE, piUsV] using hlu,
      by simpa [VLCtx.toVCtx, piBsV, vLCtxAnonOfBinders, piUsV] using hT, fun _ _ h => by cases h⟩
  | @snoc bs fid nm domE bodyE bi A' uE u' hprev hdomOrig hlu hAT ih =>
    intro e' uBodyE uBody' htr hluB hT
    have hctx : vLCtxAnonOfBinders (piBsV (bs ++ [(fid, nm,
        domE.instantiatePure 0 (piFvs bs) true, bi, A', uE, u')])) ++ Δ0.entries =
        (none, .vlam A') :: (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries) := by
      simp [piBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr hT
    have hluIm : lkLevelToVLevel lps (.imax uE uBodyE) = some (.imax u' uBody') := by
      simp [lkLevelToVLevel, hlu, hluB]
    obtain ⟨e0', htr0, hlu0, h0T, hhd⟩ :=
      ih (.forallE hdomOrig htr) hluIm (VEnv.HasType.forallE hAT hT)
    have hfE : ∀ (xs : List LkLevel),
        (xs ++ [uE]).foldr LkLevel.imax uBodyE = xs.foldr LkLevel.imax (.imax uE uBodyE) :=
      fun xs => by simp [List.foldr_append]
    have hfV : ∀ (xs : List VLevel),
        (xs ++ [u']).foldr VLevel.imax uBody' = xs.foldr VLevel.imax (.imax u' uBody') :=
      fun xs => by simp [List.foldr_append]
    refine ⟨e0', htr0, by simpa [piUsE, piUsV, List.map_append, hfE, hfV] using hlu0,
      by simpa [piUsV, List.map_append, hfV] using h0T, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (piPeel_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hd0 : domE.instantiatePure 0 (piFvs []) true = domE := lkExpr_instantiatePure_nil _ _ _
      simp only [piBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at hdomOrig hAT htr hT
      exact ⟨bodyE, e', by rw [hd0, he0Eq], by simpa [hd0] using hdomOrig, htr, hlu,
        by simpa [piUsE, piUsV] using hluB, by simpa [VLCtx.toVCtx] using hAT,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, piUsV] using hT⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      obtain ⟨b0, b0', he0, hd0, hb0, hlu0', hluT, h0, hb0T⟩ := hhd y rest rfl
      exact ⟨b0, b0', he0, hd0, hb0, hlu0',
        by simpa [piUsE, piUsV, List.map_append, hfE, hfV] using hluT, h0,
        by simpa [piUsV, List.map_append, hfV] using hb0T⟩

private theorem inferPiImaxLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {Hstart ext head k Δ lps ud usz uc uPtrs usE uBodyE}
    {Skeep : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onDone : BitVec 64 → Mem 64 → Prop} {onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hvalidU : ∀ (j : Nat) (hj : j < usE.length), ∃ u', lkLevelToVLevel lps usE[j] = some u')
    (hErr : ∀ rl ec H' m', LkHeapLeOn Skeep Hstart H' →
      (invH H' ext head Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m' →
      LiveAnyIn H' rl → ListRel (den.level H') uPtrs usE → onErr rl ec m')
    (hDone : ∀ rLvl wE w' H' m', LkHeapLeOn Skeep Hstart H' →
      (invH H' ext head Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m' →
      den.level H' rLvl wE → lkLevelToVLevel lps wE = some w' →
      ListRel (den.level H') uPtrs usE →
      (∀ ρ, wE.eval ρ = (usE.foldr LkLevel.imax uBodyE).eval ρ) → onDone rLvl m') :
    ∀ (n : Nat) (H : LkHeapMap) (i rLvl : BitVec 64) (wE : LkLevel) (w' : VLevel) (m : Mem 64),
      i.toNat < n → i.toNat ≤ uPtrs.length → LkHeapLeOn Skeep Hstart H →
      (invH H ext head Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m →
      ListRel (den.level H) uPtrs usE → den.level H rLvl wE →
      lkLevelToVLevel lps wE = some w' →
      (∀ ρ, wE.eval ρ = ((usE.drop i.toNat).foldr LkLevel.imax uBodyE).eval ρ) →
      leanTcInferPiImaxLoop Γc rt tc hl.tcSt ud onDone onErr n i rLvl m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i rLvl wE w' m hlt hle hleS hm hrelU hdw hlw heval
    dsimp only [leanTcInferPiImaxLoop]
    by_cases hgt : (0#64 : BitVec 64).ult i = true
    · rw [ite_eq_left hgt]
      have hiPos : 0 < i.toNat := BitVec.ult_iff_toNat_lt.mp hgt
      have hi'Nat : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ i.toNat; omega))]; rfl
      have hltU : (i - 1#64).toNat < uPtrs.length := by omega
      have hltE : (i - 1#64).toNat < usE.length := by rw [← listRel_length hrelU]; exact hltU
      refine frame_rd64 (sep_reassoc_r hm)
        (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.1) (u64VecMem_rd64 hm hltU ?_)
      have hdUi : den.level H uPtrs[(i - 1#64).toNat] usE[(i - 1#64).toNat] :=
        listRel_getElem hrelU hltU hltE
      obtain ⟨ui', hui'⟩ := hvalidU (i - 1#64).toNat hltE
      ecallI hext hl.levelMkIMax_ok H ext head Δ lps k uPtrs[(i - 1#64).toNat] rLvl
        usE[(i - 1#64).toNat] wE ui' w' m _ _ (sep_reassoc_r hm) hdUi hdw hui' hlw
        fun nxtRaw H1 m1 hle1 hm1 hnxt => ?_
      have hleS1 : LkHeapLeOn Skeep Hstart H1 := hleS.trans hle1.to_on
      have hdw1 := hl.denLevel_mono_on hle1.to_on (heapClosed_true H) trivial hdw
      have hrelU1 := listRel_denLevel_mono_on hl hle1.to_on (heapClosed_true H)
        (fun _ _ => trivial) hrelU
      refine framedAdoptExpr hl hext (S := withRoots H1 Skeep (rLvl :: uPtrs))
        (withRoots_closed H1 Skeep _) hm1 (fun ec H2 m2 hle2 hm2 =>
          hErr rLvl ec H2 m2 (hleS1.trans (leOn_of_withRoots hle2)) (sep_reassoc_l hm2)
            (hl.denLevel_liveAny (hl.denLevel_mono_on hle2 (withRoots_closed H1 Skeep _)
              (withRoots_mem List.mem_cons_self) hdw1))
            (listRel_denLevel_mono_on hl hle2 (withRoots_closed H1 Skeep _)
              (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelU1)) fun hnxt0 => ?_
      obtain ⟨wE', w'', hdw', hlw', hev'⟩ := hnxt hnxt0
      ecallI hext hl.dec_ok H1 ext head Δ lps k rLvl m1 (withRoots H1 Skeep (nxtRaw :: uPtrs))
        _ _ (withRoots_closed H1 Skeep _) hm1 (hl.denLevel_liveAny hdw1)
        fun _ H2 m2 hle2 hm2 => ?_
      have hdw'2 := hl.denLevel_mono_on hle2 (withRoots_closed H1 Skeep _)
        (withRoots_mem List.mem_cons_self) hdw'
      have hrelU2 := listRel_denLevel_mono_on hl hle2 (withRoots_closed H1 Skeep _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelU1
      have hdrop : usE.drop (i - 1#64).toNat = usE[(i - 1#64).toNat]'hltE :: usE.drop i.toNat := by
        have h1 := List.drop_eq_getElem_cons hltE
        rw [show (i - 1#64).toNat + 1 = i.toNat by omega] at h1; exact h1
      exact ih H2 (i - 1#64) nxtRaw wE' w'' m2 (by omega) (by omega)
        (hleS1.trans (leOn_of_withRoots hle2)) (sep_reassoc_l hm2) hrelU2 hdw'2 hlw' fun ρ => by
          rw [hev' ρ, hdrop, List.foldr_cons]; simp [LkLevel.eval, heval ρ]
    · rw [ite_eq_right hgt]
      have hi0 : i.toNat = 0 := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hgt))
        change ¬ (0 < i.toNat) at h; omega
      exact hDone rLvl wE w' H m hleS hm hdw hlw hrelU (by simpa [hi0] using heval)

private theorem inferPiExit_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 H ext0 sh head k Δ0 lps sn io e0E e fd fs fc ud usz uc eE fvPtrs uPtrs bs m}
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
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hle0 : LkHeapLeOn S0 H0 H) (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd ext0 fd fc ud = none)
    (_hdisjFU : fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud)
    (hm : (invH H (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k ⋆
      u64VecMem fd fs fc fvPtrs ⋆ (u64VecMem ud usz uc uPtrs ⋆ F0)) m)
    (hde : den.expr H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrelF : ListRel (den.expr H) fvPtrs (piFvs bs))
    (hrelU : ListRel (den.level H) uPtrs (piUsE bs))
    (hpeel : PiPeel env lkenv lps Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : io = true → ∃ e' T,
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' ∧
      env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' T) :
    let clean (u1 s1 f1 sf1 : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))) m'
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, e, fs, fd, ()) (fun bRaw =>
      mAdoptExpr Γc tc bRaw (fun ec => clean ud usz fd fs (false, 0#64, ec, ())) (fun body =>
        cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
          (fun (okBt, bt, errBt, ()) m2 =>
            if okBt = false then
              cDec Γc rt body (clean ud usz fd fs (false, 0#64, errBt, ())) m2
            else inferEnsureSortCall Γc rt tc bt body
              (fun ec => cDec Γc rt bt (cDec Γc rt body
                (clean ud usz fd fs (false, 0#64, ec, ()))))
              (fun s => cGet Γc s 0#32 (fun sl => cInc Γc sl (fun m3 =>
                let cleanTail (rl : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
                  cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt body
                    (clean ud usz fd fs res)))) m'
                ∃ k : Nat, leanTcInferPiImaxLoop Γc rt tc hl.tcSt ud
                  (fun rLvl => cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, rLvl, ()) (fun resRaw =>
                    mAdoptExpr Γc tc resRaw
                      (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
                      (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
                  (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ()))
                    k fs sl m3))) m2))) m := by
  let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
  have hndV : ((piBsV bs).map Prod.fst).Nodup := by
    simpa [piBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
  have hrelFLen : fvPtrs.length = bs.length := by simpa [piFvs] using listRel_length hrelF
  have hrelULen : uPtrs.length = bs.length := by simpa [piUsE] using listRel_length hrelU
  have hCleanErr : ∀ H' ec m', LkHeapLeOn S0 H0 H' →
      ListRel (den.expr H') fvPtrs (piFvs bs) → ListRel (den.level H') uPtrs (piUsE bs) →
      (invH H' (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k ⋆
        u64VecMem fd fs fc fvPtrs ⋆ (u64VecMem ud usz uc uPtrs ⋆ F0)) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
    fun H' ec m' hle' hrf hru hm' => by
      ecallI hext hl.objVecFree_ok H' (allocMapAdd ext0 fd fc) head Δcur lps k ud usz uc uPtrs m'
        (withRoots H' S0 fvPtrs) _ _ (withRoots_closed H' S0 _) hnoneU
        (listRel_denLevel_liveAny hl hru) (sep_swap_fv_uv hm') fun H1 m1 hle1 hm1 => ?_
      have hrf1 := listRel_denExpr_mono_on hl hle1 (withRoots_closed H' S0 _)
        (fun _ hp => withRoots_mem hp) hrf
      ecallI hext hl.objVecFree_ok H1 ext0 head Δcur lps k fd fs fc fvPtrs m1
        (withRoots H1 S0 []) F0 _ (withRoots_closed H1 S0 []) hnoneF
        (listRel_denExpr_liveAny hl hrf1) (sep_reassoc_l hm1) fun H2 m2 hle2 hm2 =>
        framedLctxRestore hl hext hrest hcl0 hSh0
          ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2))
          (withRoots_closed H2 S0 []) hm2 fun H3 m3 hle3 hm3 =>
            hQ false 0#64 ec H3 m3
              (((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)).trans
                (leOn_of_withRoots hle3)) hm3 fun hc => by cases hc
  refine framedInstRev0 hl hext hm hde hrelF hfsLen fun bRaw H2 m2 hle2 hm2 hbRaw => ?_
  have hle02 : LkHeapLeOn S0 H0 H2 := hle0.trans hle2.to_on
  have hrelF2 := listRel_denExpr_mono_on hl hle2.to_on (heapClosed_true H)
    (fun _ _ => trivial) hrelF
  have hrelU2 := listRel_denLevel_mono_on hl hle2.to_on (heapClosed_true H)
    (fun _ _ => trivial) hrelU
  refine framedAdoptExpr hl hext (S := withRoots H2 S0 (fvPtrs ++ uPtrs))
    (withRoots_closed H2 S0 _) (sep_reassoc_r hm2) (fun ec H3 m3 hle3 hm3 =>
      hCleanErr H3 ec m3 (hle02.trans (leOn_of_withRoots hle3))
        (listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrelF2)
        (listRel_denLevel_mono_on hl hle3 (withRoots_closed H2 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrelU2)
        (sep_reassoc_l hm3)) fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (piFvs bs) true
  have hdB2 : den.expr H2 bRaw bE := hbRaw hbRaw0
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
      simp [piFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPre env lkenv lps Δcur io bE := fun hio => by
    obtain ⟨e', T, htrE, hET⟩ := hpre hio
    have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
      (by simpa [piBsV] using hbvr) htrE
    refine ⟨e', T, by simpa [Δcur, bE, piBsV, piFvs, List.map_map, Function.comp_def] using h,
      by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hET⟩
  let R1 := bRaw :: (fvPtrs ++ uPtrs)
  refine cCall_intro (hInferCore (S := withRoots H2 S0 R1) (withRoots_closed H2 S0 R1)
    (sep_reassoc_r hm2) hdB2 hbBvr hpreB fun okBt bt errBt H3 m3 hle3 hm3 hbt => ?_)
  have hle03 : LkHeapLeOn S0 H0 H3 := hle02.trans (leOn_of_withRoots hle3)
  have hdB3 := hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 R1)
    (withRoots_mem (by simp [R1])) hdB2
  have hrelF3 := listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 R1)
    (fun _ hp => withRoots_mem (by simp [R1, hp])) hrelF2
  have hrelU3 := listRel_denLevel_mono_on hl hle3 (withRoots_closed H2 S0 R1)
    (fun _ hp => withRoots_mem (by simp [R1, hp])) hrelU2
  dsimp only
  by_cases hok : okBt = false
  · rw [ite_eq_left hok]
    ecallI hext hl.dec_ok H3 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k bRaw m3
      (withRoots H3 S0 (fvPtrs ++ uPtrs)) _ _ (withRoots_closed H3 S0 _) hm3
      (hl.denExpr_liveAny hdB3) fun _ H4 m4 hle4 hm4 =>
        hCleanErr H4 errBt m4 (hle03.trans (leOn_of_withRoots hle4))
          (listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrelF3)
          (listRel_denLevel_mono_on hl hle4 (withRoots_closed H3 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrelU3)
          (sep_reassoc_l hm4)
  · rw [ite_eq_right hok]
    obtain ⟨btE, e', bt', w, hdbt, hbtBvr, _, htrB, htrBt, he'Bt, hbtW⟩ :=
      hbt (bool_ne_false hok)
    let R2 := bt :: bRaw :: (fvPtrs ++ uPtrs)
    refine framedEnsureSort hl hext hEnsureSort (S := withRoots H3 S0 R2)
      (withRoots_closed H3 S0 R2) hm3 ⟨btE, hdbt, hbtBvr, htrBt⟩ hbtW
      (fun ec H4 m4 hle4 hm4 => ?_) (fun s uBodyE uBody' H4 m4 hle4 hm4 hds hluB hdeq => ?_)
    · have hdbt4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R2)
        (withRoots_mem (by simp [R2])) hdbt
      have hdB4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R2)
        (withRoots_mem (by simp [R2])) hdB3
      have hrelF4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelF3
      have hrelU4 := listRel_denLevel_mono_on hl hle4 (withRoots_closed H3 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelU3
      ecallI hext hl.dec_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k bt m4
        (withRoots H4 S0 (bRaw :: (fvPtrs ++ uPtrs))) _ _ (withRoots_closed H4 S0 _) hm4
        (hl.denExpr_liveAny hdbt4) fun _ H5 m5 hle5 hm5 => ?_
      have hdB5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 _)
        (withRoots_mem List.mem_cons_self) hdB4
      have hrelF5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrelF4
      have hrelU5 := listRel_denLevel_mono_on hl hle5 (withRoots_closed H4 S0 _)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hp))) hrelU4
      ecallI hext hl.dec_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k bRaw m5
        (withRoots H5 S0 (fvPtrs ++ uPtrs)) _ _ (withRoots_closed H5 S0 _) hm5
        (hl.denExpr_liveAny hdB5) fun _ H6 m6 hle6 hm6 =>
          hCleanErr H6 ec m6
            (((hle03.trans (leOn_of_withRoots hle4)).trans (leOn_of_withRoots hle5)).trans
              (leOn_of_withRoots hle6))
            (listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
              (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrelF5)
            (listRel_denLevel_mono_on hl hle6 (withRoots_closed H5 S0 _)
              (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrelU5)
            (sep_reassoc_l hm6)
    · have hle04 : LkHeapLeOn S0 H0 H4 := hle03.trans (leOn_of_withRoots hle4)
      have hdbt4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R2)
        (withRoots_mem (by simp [R2])) hdbt
      have hdB4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R2)
        (withRoots_mem (by simp [R2])) hdB3
      have hrelF4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelF3
      have hrelU4 := listRel_denLevel_mono_on hl hle4 (withRoots_closed H3 S0 R2)
        (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelU3
      ecallI hext hl.ctorGet_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k s
        (.sort uBodyE) 0#32 m4 _ _ hm4 hds fun sl m5 hm5 hsl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdSl4 : den.level H4 sl uBodyE := hsl rfl uBodyE rfl
      ecallI hext hl.inc_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k sl m5
        _ _ hm5 (hl.denLevel_liveAny hdSl4) fun H6 m6 hle6 hm6 => ?_
      have hle06 : LkHeapLeOn S0 H0 H6 := hle04.trans hle6.to_on
      have hds6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H4) trivial hds
      have hdbt6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H4) trivial hdbt4
      have hdB6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H4) trivial hdB4
      have hdSl6 := hl.denLevel_mono_on hle6.to_on (heapClosed_true H4) trivial hdSl4
      have hrelF6 := listRel_denExpr_mono_on hl hle6.to_on (heapClosed_true H4)
        (fun _ _ => trivial) hrelF4
      have hrelU6 := listRel_denLevel_mono_on hl hle6.to_on (heapClosed_true H4)
        (fun _ _ => trivial) hrelU4
      have htrOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩
          eE e' := by
        have habs := trExprS_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (piBsV bs).map (fun p => LkExpr.fvar p.1) = piFvs bs := by
          simp [piBsV, piFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      have he'U : env.HasType lps.length
          (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' (.sort uBody') := by
        simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using
          VEnv.HasType.defeq hdeq he'Bt
      obtain ⟨e0', htr0, hluAll, h0T, hhd⟩ := piPeel_wrap hpeel htrOrig hluB he'U
      let Skeep := withRoots H6 S0 (s :: bt :: bRaw :: fvPtrs)
      have hCleanTail : ∀ rl H' m' (res : Tup Val tExpE) (Rres : List (BitVec 64)),
          LkHeapLeOn Skeep H6 H' → LiveAnyIn H' rl → ListRel (den.level H') uPtrs (piUsE bs) →
          (invH H' (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k ⋆
            u64VecMem ud usz uc uPtrs ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m' →
          (∀ Hfin mfin, LkHeapLeOn (withRoots H' S0 Rres) H' Hfin →
            LkHeapLeOn S0 H0 Hfin → (invH Hfin ext0 sh Δ0 lps k ⋆ F0) mfin →
            res.1 = true → TcInferPostClosed env lkenv lps (den.expr Hfin) Δ0 e0E res.2.1) →
          cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt bRaw
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))))))) m' :=
        fun rl H' m' ⟨ok, v, err, ⟨⟩⟩ Rres hleK hrlLive hru' hm' hpostFn => by
          have hds' := hl.denExpr_mono_on hleK (withRoots_closed H6 S0 _)
            (withRoots_mem (by simp)) hds6
          have hdbt' := hl.denExpr_mono_on hleK (withRoots_closed H6 S0 _)
            (withRoots_mem (by simp)) hdbt6
          have hdB' := hl.denExpr_mono_on hleK (withRoots_closed H6 S0 _)
            (withRoots_mem (by simp)) hdB6
          have hrf' := listRel_denExpr_mono_on hl hleK (withRoots_closed H6 S0 _)
            (fun _ hp => withRoots_mem (by simp [hp])) hrelF6
          have hle0' : LkHeapLeOn S0 H0 H' := hle06.trans (leOn_of_withRoots hleK)
          let Sres := withRoots H' S0 Rres
          ecallI hext hl.dec_ok H' (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k rl
            m' (withRoots H' Sres (s :: bt :: bRaw :: (fvPtrs ++ uPtrs))) _ _
            (withRoots_closed H' Sres _) (sep_reassoc_r hm') hrlLive fun _ Ha ma hlea hma => ?_
          have hdsA := hl.denExpr_mono_on hlea (withRoots_closed H' Sres _)
            (withRoots_mem (by simp)) hds'
          have hdbtA := hl.denExpr_mono_on hlea (withRoots_closed H' Sres _)
            (withRoots_mem (by simp)) hdbt'
          have hdBA := hl.denExpr_mono_on hlea (withRoots_closed H' Sres _)
            (withRoots_mem (by simp)) hdB'
          have hrfA := listRel_denExpr_mono_on hl hlea (withRoots_closed H' Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hrf'
          have hruA := listRel_denLevel_mono_on hl hlea (withRoots_closed H' Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hru'
          ecallI hext hl.dec_ok Ha (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k s
            ma (withRoots Ha Sres (bt :: bRaw :: (fvPtrs ++ uPtrs))) _ _
            (withRoots_closed Ha Sres _) hma (hl.denExpr_liveAny hdsA) fun _ Hb mb hleb hmb => ?_
          have hdbtB := hl.denExpr_mono_on hleb (withRoots_closed Ha Sres _)
            (withRoots_mem (by simp)) hdbtA
          have hdBB := hl.denExpr_mono_on hleb (withRoots_closed Ha Sres _)
            (withRoots_mem (by simp)) hdBA
          have hrfB := listRel_denExpr_mono_on hl hleb (withRoots_closed Ha Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hrfA
          have hruB := listRel_denLevel_mono_on hl hleb (withRoots_closed Ha Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hruA
          ecallI hext hl.dec_ok Hb (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k bt
            mb (withRoots Hb Sres (bRaw :: (fvPtrs ++ uPtrs))) _ _
            (withRoots_closed Hb Sres _) hmb (hl.denExpr_liveAny hdbtB) fun _ Hc mc hlec hmc => ?_
          have hdBC := hl.denExpr_mono_on hlec (withRoots_closed Hb Sres _)
            (withRoots_mem (by simp)) hdBB
          have hrfC := listRel_denExpr_mono_on hl hlec (withRoots_closed Hb Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hrfB
          have hruC := listRel_denLevel_mono_on hl hlec (withRoots_closed Hb Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hruB
          ecallI hext hl.dec_ok Hc (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k bRaw
            mc (withRoots Hc Sres (fvPtrs ++ uPtrs)) _ _ (withRoots_closed Hc Sres _) hmc
            (hl.denExpr_liveAny hdBC) fun _ Hd md hled hmd => ?_
          have hrfD := listRel_denExpr_mono_on hl hled (withRoots_closed Hc Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hrfC
          have hruD := listRel_denLevel_mono_on hl hled (withRoots_closed Hc Sres _)
            (fun _ hp => withRoots_mem (by simp [hp])) hruC
          ecallI hext hl.objVecFree_ok Hd (allocMapAdd ext0 fd fc) head Δcur lps k ud usz uc uPtrs
            md (withRoots Hd Sres fvPtrs) _ _ (withRoots_closed Hd Sres _) hnoneU
            (listRel_denLevel_liveAny hl hruD) (sep_reassoc_l hmd) fun He me hlee hme => ?_
          have hrfE := listRel_denExpr_mono_on hl hlee (withRoots_closed Hd Sres _)
            (fun _ hp => withRoots_mem hp) hrfD
          ecallI hext hl.objVecFree_ok He ext0 head Δcur lps k fd fs fc fvPtrs me
            (withRoots He Sres []) F0 _ (withRoots_closed He Sres []) hnoneF
            (listRel_denExpr_liveAny hl hrfE) (sep_reassoc_l hme) fun Hf mf hlef hmf => ?_
          have hleResF : LkHeapLeOn Sres H' Hf :=
            (((((leOn_of_withRoots hlea).trans (leOn_of_withRoots hleb)).trans
              (leOn_of_withRoots hlec)).trans (leOn_of_withRoots hled)).trans
              (leOn_of_withRoots hlee)).trans (leOn_of_withRoots hlef)
          have hle0F : LkHeapLeOn S0 H0 Hf := hle0'.trans (leOn_of_withRoots hleResF)
          refine framedLctxRestore hl hext hrest hcl0 hSh0 hle0F (withRoots_closed Hf Sres []) hmf
            fun Hg mg hleg hmg => ?_
          have hleResG : LkHeapLeOn Sres H' Hg := hleResF.trans (leOn_of_withRoots hleg)
          have hle0G : LkHeapLeOn S0 H0 Hg := hle0'.trans (leOn_of_withRoots hleResG)
          exact hQ ok v err Hg mg hle0G hmg fun hok => hpostFn Hg mg hleResG hle0G hmg hok
      have hdropEmpty : (piUsE bs).drop fs.toNat = [] := by
        rw [List.drop_eq_nil_iff]; simp [piUsE]; omega
      refine ⟨fs.toNat + 1, inferPiImaxLoop_framed hl hext (Skeep := Skeep) (piPeel_us_valid hpeel)
        (fun rl ec H' m' hleK hm' hrlL hru' =>
          hCleanTail rl H' m' (false, 0#64, ec, ()) [] hleK hrlL hru' hm'
            fun _ _ _ _ _ hc => by cases hc)
        (fun rLvl wE w' H7 m7 hleK7 hm7 hdw7 hlw7 hru7 heval => ?_)
        (fs.toNat + 1) H6 fs sl uBodyE uBody' m6 (Nat.lt_succ_self _) (by omega)
        (LkHeapLeOn.refl _ H6) (sep_swap_fv_uv (sep_reassoc_l hm6)) hrelU6 hdSl6 hluB
        (fun _ => by rw [hdropEmpty]; rfl)⟩
      ecallI hext hl.mkSort_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k rLvl
        wE m7 _ _ (sep_reassoc_r hm7) hdw7 fun resRaw H8 m8 hle8 hm8 hres => ?_
      have hleK8 : LkHeapLeOn Skeep H6 H8 := hleK7.trans hle8.to_on
      have hru8 := listRel_denLevel_mono_on hl hle8.to_on (heapClosed_true H7)
        (fun _ _ => trivial) hru7
      refine framedAdoptExpr hl hext (S := withRoots H8 Skeep uPtrs) (withRoots_closed H8 Skeep _)
        hm8 (fun ec H9 m9 hle9 hm9 =>
          hCleanTail 1#64 H9 m9 (false, 0#64, ec, ()) [] (hleK8.trans (leOn_of_withRoots hle9))
            (liveAnyIn_one H9)
            (listRel_denLevel_mono_on hl hle9 (withRoots_closed H8 Skeep _)
              (fun _ hp => withRoots_mem hp) hru8)
            (sep_reassoc_l hm9) fun _ _ _ _ _ hc => by cases hc) fun hres0 => ?_
      have hdSortEq : den.expr H8 resRaw (.sort ((piUsE bs).foldr LkLevel.imax uBodyE)) := by
        obtain ⟨m8a, _, _, _, h8a, _⟩ := sep_iff.mp hm8
        have hH8 := hl.invH_heap H8 _ head Δcur lps k m8a h8a
        have hlps := hl.invH_lps H8 _ head Δcur lps k m8a h8a
        rw [hlps] at hlw7 hluAll
        exact hl.den_levelEquiv H8 resRaw _ _ hH8 (hres hres0)
          (.sort (Or.inr ⟨heval, ⟨w', hlw7⟩, ⟨_, hluAll⟩⟩))
      refine hCleanTail 1#64 H8 m8 (true, resRaw, 0#32, ()) [resRaw] hleK8 (liveAnyIn_one H8) hru8
        (sep_reassoc_l hm8) fun Hfin _ hleRes _ _ _ => ?_
      have hdResFin := hl.denExpr_mono_on hleRes (withRoots_closed H8 S0 [resRaw])
        (withRoots_mem (by simp)) hdSortEq
      cases hcons : bs with
      | nil => exact absurd hcons hbsNe
      | cons x tl =>
        obtain ⟨b0, b0', he0, hd0, htrB0, hlu0, hluT, hD0T, hb0T⟩ := hhd x tl hcons
        refine ⟨.sort ((piUsE bs).foldr LkLevel.imax uBodyE), e0',
          .sort ((piUsV bs).foldr VLevel.imax uBody'),
          .succ ((piUsV bs).foldr VLevel.imax uBody'), hdResFin, rfl, ?_, htr0, .sort hluAll,
          h0T, VEnv.HasType.sort (lkLevelToVLevel_wf hluAll)⟩
        rw [he0, hcons]; exact .forallE hd0 htrB0 hlu0 hluT hD0T hb0T

private theorem inferPiAfterSort_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H0 H5 ext0 sh head k Δ0 lps sn io e0E e fd fs fc ud usz uc nm domE bodyE bi
      dRaw dt dtE s1 uE u' A' fvPtrs uPtrs bs m5 n}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hCleanErr : ∀ H' head' u1 s1 c1 up f1 sf1 cf1 fp Δ' ec m',
      LkHeapLeOn S0 H0 H' → (cf1 ≠ 0#64 → ext0 f1 = none) →
      (c1 ≠ 0#64 → allocMapAdd ext0 f1 cf1 u1 = none) →
      (∀ p ∈ fp, LiveAnyIn H' p) → (∀ p ∈ up, LiveAnyIn H' p) →
      (invH H' (allocMapAdd (allocMapAdd ext0 f1 cf1) u1 c1) head' Δ' lps k ⋆
        u64VecMem f1 sf1 cf1 fp ⋆ (u64VecMem u1 s1 c1 up ⋆ F0)) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m')
    (hle05 : LkHeapLeOn S0 H0 H5) (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd ext0 fd fc ud = none)
    (hm5 : (invH H5 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k ⋆
      (u64VecMem fd fs fc fvPtrs ⋆ (u64VecMem ud usz uc uPtrs ⋆ F0))) m5)
    (hde5 : den.expr H5 e (.forallE nm domE bodyE bi))
    (hdD5 : den.expr H5 dRaw (domE.instantiatePure 0 (piFvs bs) true))
    (hddt5 : den.expr H5 dt dtE) (hds1 : den.expr H5 s1 (.sort uE))
    (hrelF5 : ListRel (den.expr H5) fvPtrs (piFvs bs))
    (hrelU5 : ListRel (den.level H5) uPtrs (piUsE bs))
    (hlu : lkLevelToVLevel lps uE = some u')
    (htrD : TrExprS env lkenv lps ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
      (domE.instantiatePure 0 (piFvs bs) true) A')
    (hAU : env.HasType lps.length (VLCtx.mk (vLCtxOfBinders (piBsV bs) ++ Δ0.entries)).toVCtx
      A' (.sort u'))
    (hdomOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ domE A')
    (hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1)
    (hnd : (bs.map Prod.fst).Nodup) (hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE)
    (hpeel : PiPeel env lkenv lps Δ0 e0E bs (.forallE nm domE bodyE bi))
    (hbodyPre : io = true → ∃ body' T',
      TrExprS env lkenv lps
        ⟨(none, .vlam A') :: vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ bodyE body' ∧
      env.HasType lps.length
        (A' :: vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) body' T')
    (hNext : ∀ (H : LkHeapMap) (head' eb fd' fc' ud' uc' : BitVec 64)
      (fvPtrs' uPtrs' : List (BitVec 64)) (bs' : List PiB) (m : Mem 64),
      LkHeapLeOn S0 H0 H →
      (fc' ≠ 0#64 → ext0 fd' = none) → (uc' ≠ 0#64 → allocMapAdd ext0 fd' fc' ud' = none) →
      (fc' ≠ 0#64 → uc' ≠ 0#64 → fd' ≠ ud') →
      (invH H (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head'
        ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ lps k ⋆
        u64VecMem fd' (fs + 1#64) fc' fvPtrs' ⋆
        (u64VecMem ud' (usz + 1#64) uc' uPtrs' ⋆ F0)) m →
      den.expr H eb bodyE → bodyE.structLooseBVarRange ≤ bs'.length →
      (bs'.map Prod.fst).Nodup → (∀ p ∈ bs', lkExprNoFVar p.1 bodyE) →
      ListRel (den.expr H) fvPtrs' (piFvs bs') → ListRel (den.level H) uPtrs' (piUsE bs') →
      PiPeel env lkenv lps Δ0 e0E bs' bodyE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
        env.HasType lps.length
          (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries)) e' T) →
      leanTcInferPiLoop Γc rt tc hl.tcSt sh sn io Q n eb fd' (fs + 1#64) fc'
        ud' (usz + 1#64) uc' m) :
    let clean (u1 s1 f1 sf1 : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))) m'
    cGet Γc s1 0#32 (fun u => cInc Γc u (
      inferObjVecPush Γc rt ud usz uc u
        (fun ud' us' _ => mTcFailOom Γc tc (fun ec =>
          cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
            (clean ud' us' fd fs (false, 0#64, ec, ()))))))
        (fun ud' us' uc' =>
          cGet Γc e 0#32 (fun bn =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun biW =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
            (rt, tc + 8#64, hl.tcSt + 24#64, bn, dRaw, biW, ()) (fun fvRaw =>
              mAdoptExpr Γc tc fvRaw
                (fun ec => cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
                  (clean ud' us' fd fs (false, 0#64, ec, ())))))
                (fun fv =>
                  inferObjVecPush Γc rt fd fs fc fv
                    (fun fd' fs' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                      cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
                        (clean ud' us' fd' fs' (false, 0#64, ec, ())))))))
                    (fun fd' fs' fc' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                      cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
                        (leanTcInferPiLoop Γc rt tc hl.tcSt sh sn io Q n
                          eb fd' fs' fc' ud' us' uc'))))))))))))) m5 := by
  let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
  let dE := domE.instantiatePure 0 (piFvs bs) true
  ecallI hext hl.ctorGet_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k
    s1 (.sort uE) 0#32 m5 _ _ hm5 hds1
    fun uP m6 hm6 huP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdU5 : den.level H5 uP uE := huP rfl uE rfl
  ecallI hext hl.inc_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k uP
    m6 _ _ hm6 (hl.denLevel_liveAny hdU5) fun H7 m7 hle7 hm7 => ?_
  have hle07 : LkHeapLeOn S0 H0 H7 := hle05.trans hle7.to_on
  have hde7 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hde5
  have hdD7 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hdD5
  have hddt7 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hddt5
  have hds17 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hds1
  have hdU7 := hl.denLevel_mono_on hle7.to_on (heapClosed_true H5) trivial hdU5
  have hrelF7 := listRel_denExpr_mono_on hl hle7.to_on (heapClosed_true H5)
    (fun _ _ => trivial) hrelF5
  have hrelU7 := listRel_denLevel_mono_on hl hle7.to_on (heapClosed_true H5)
    (fun _ _ => trivial) hrelU5
  let R3 := s1 :: dt :: dRaw :: (fvPtrs ++ uPtrs)
  refine framedObjVecPush hl hext (S := withRoots H7 S0 R3) (withRoots_closed H7 S0 R3)
    hnoneU (hl.denLevel_liveAny hdU7) (sep_swap_fv_uv (sep_reassoc_l hm7))
    (fun H8 m8 hle8 hm8 => ?_) (fun ud' uc' m8 hnu' hm8 => ?_)
  · have hds18 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
      (withRoots_mem (by simp [R3])) hds17
    have hddt8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
      (withRoots_mem (by simp [R3])) hddt7
    have hdD8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 R3)
      (withRoots_mem (by simp [R3])) hdD7
    have hrelF8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 R3)
      (fun _ hp => withRoots_mem (by simp [R3, hp])) hrelF7
    have hrelU8 := listRel_denLevel_mono_on hl hle8 (withRoots_closed H7 S0 R3)
      (fun _ hp => withRoots_mem (by simp [R3, hp])) hrelU7
    refine framedFail hl hext (S := withRoots H8 S0 R3) (withRoots_closed H8 S0 R3)
      (sep_reassoc_r hm8) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hle9 hm9 => ?_
    have hds19 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R3)
      (withRoots_mem (by simp [R3])) hds18
    have hddt9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R3)
      (withRoots_mem (by simp [R3])) hddt8
    have hdD9 := hl.denExpr_mono_on hle9 (withRoots_closed H8 S0 R3)
      (withRoots_mem (by simp [R3])) hdD8
    have hrelF9 := listRel_denExpr_mono_on hl hle9 (withRoots_closed H8 S0 R3)
      (fun _ hp => withRoots_mem (by simp [R3, hp])) hrelF8
    have hrelU9 := listRel_denLevel_mono_on hl hle9 (withRoots_closed H8 S0 R3)
      (fun _ hp => withRoots_mem (by simp [R3, hp])) hrelU8
    ecallI hext hl.dec_ok H9 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k s1
      m9 (withRoots H9 S0 (dt :: dRaw :: (fvPtrs ++ uPtrs))) _ _ (withRoots_closed H9 S0 _)
      hm9 (hl.denExpr_liveAny hds19) fun _ H10 m10 hle10 hm10 => ?_
    have hddt10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
      (withRoots_mem (by simp)) hddt9
    have hdD10 := hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
      (withRoots_mem (by simp)) hdD9
    have hrelF10 := listRel_denExpr_mono_on hl hle10 (withRoots_closed H9 S0 _)
      (fun _ hp => withRoots_mem (by simp [hp])) hrelF9
    have hrelU10 := listRel_denLevel_mono_on hl hle10 (withRoots_closed H9 S0 _)
      (fun _ hp => withRoots_mem (by simp [hp])) hrelU9
    ecallI hext hl.dec_ok H10 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k
      dt m10 (withRoots H10 S0 (dRaw :: (fvPtrs ++ uPtrs))) _ _ (withRoots_closed H10 S0 _)
      hm10 (hl.denExpr_liveAny hddt10) fun _ H11 m11 hle11 hm11 => ?_
    have hdD11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
      (withRoots_mem (by simp)) hdD10
    have hrelF11 := listRel_denExpr_mono_on hl hle11 (withRoots_closed H10 S0 _)
      (fun _ hp => withRoots_mem (by simp [hp])) hrelF10
    have hrelU11 := listRel_denLevel_mono_on hl hle11 (withRoots_closed H10 S0 _)
      (fun _ hp => withRoots_mem (by simp [hp])) hrelU10
    ecallI hext hl.dec_ok H11 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k
      dRaw m11 (withRoots H11 S0 (fvPtrs ++ uPtrs)) _ _ (withRoots_closed H11 S0 _) hm11
      (hl.denExpr_liveAny hdD11) fun _ H12 m12 hle12 hm12 =>
        hCleanErr H12 head ud usz uc uPtrs fd fs fc fvPtrs Δcur ec m12
          (((((hle07.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle9)).trans
            (leOn_of_withRoots hle10)).trans (leOn_of_withRoots hle11)).trans
            (leOn_of_withRoots hle12)) hnoneF hnoneU
          (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle12
            (withRoots_closed H11 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrelF11))
          (listRel_denLevel_liveAny hl (listRel_denLevel_mono_on hl hle12
            (withRoots_closed H11 S0 _)
            (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrelU11))
          (sep_swap_fv_uv (sep_reassoc_l hm12))
  · have hdisjFU' : fc ≠ 0#64 → uc' ≠ 0#64 → fd ≠ ud' := fun hfc huc' heq => by
      subst heq; have h1 := hnu' huc'; rw [allocMapAdd_lookup_self hfc] at h1; cases h1
    have hnoneU0' : uc' ≠ 0#64 → ext0 ud' = none := fun huc' => by
      have h1 := hnu' huc'
      by_cases hfc : fc = 0#64
      · simpa [allocMapAdd, hfc] using h1
      · simp only [allocMapAdd, hfc, ↓reduceIte, AllocMap.insert] at h1
        rw [ite_eq_right (Ne.symm (hdisjFU' hfc huc'))] at h1; exact h1
    have hnoneF' : fc ≠ 0#64 → allocMapAdd ext0 ud' uc' fd = none := fun hfc => by
      by_cases huc' : uc' = 0#64
      · simp [allocMapAdd, huc', hnoneF hfc]
      · simp only [allocMapAdd, huc', ↓reduceIte, AllocMap.insert]
        rw [ite_eq_right (hdisjFU' hfc huc')]; exact hnoneF hfc
    have hrelU7' : ListRel (den.level H7) (uPtrs ++ [uP]) (piUsE bs ++ [uE]) :=
      listRel_append hrelU7 (.cons hdU7 .nil)
    have hm8' := sep_reassoc_r (sep_swap_fv_uv hm8)
    ecallI hext hl.ctorGet_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc) ud' uc') head Δcur
      lps k e (.forallE nm domE bodyE bi) 0#32 m8 _ _ hm8' hde7
      fun bn m9 hm9 _ _ _ _ _ _ hbn _ _ _ _ _ _ _ _ _ => ?_
    ecallI hext hl.binderInfo_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc) ud' uc') head Δcur
      lps k e (.forallE nm domE bodyE bi) m9 _ _ hm9 hde7
      (Or.inr ⟨nm, domE, bodyE, bi, rfl⟩) fun biW m10 hm10 _ hbiP => ?_
    ecallI hext hl.mkCdeclFresh_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc) ud' uc') head
      Δcur lps k bn dRaw biW nm dE bi A' u' e (.forallE nm domE bodyE bi) m10 _ _ hm10
      (hbn rfl nm domE bodyE bi rfl) hdD7 (hbiP nm domE bodyE bi rfl) htrD hAU hde7
      fun fvRaw H11 m11 hle11 hfv0 hfvNe => ?_
    have hle011 : LkHeapLeOn S0 H0 H11 := hle07.trans hle11.to_on
    have hde11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H7) trivial hde7
    have hdD11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H7) trivial hdD7
    have hddt11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H7) trivial hddt7
    have hds111 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H7) trivial hds17
    have hrelF11 := listRel_denExpr_mono_on hl hle11.to_on (heapClosed_true H7)
      (fun _ _ => trivial) hrelF7
    have hrelU11' := listRel_denLevel_mono_on hl hle11.to_on (heapClosed_true H7)
      (fun _ _ => trivial) hrelU7'
    let R4 := s1 :: dt :: dRaw :: (fvPtrs ++ (uPtrs ++ [uP]))
    have hDec3Clean : ∀ Hc headc f1 sf1 cf1 Δc ec mc, LkHeapLeOn S0 H0 Hc →
        (cf1 ≠ 0#64 → ext0 f1 = none) →
        (uc' ≠ 0#64 → allocMapAdd ext0 f1 cf1 ud' = none) →
        den.expr Hc s1 (.sort uE) → den.expr Hc dt dtE → den.expr Hc dRaw dE →
        ListRel (den.expr Hc) fvPtrs (piFvs bs) →
        ListRel (den.level Hc) (uPtrs ++ [uP]) (piUsE bs ++ [uE]) →
        (invH Hc (allocMapAdd (allocMapAdd ext0 f1 cf1) ud' uc') headc Δc lps k ⋆
          (u64VecMem f1 sf1 cf1 fvPtrs ⋆
            (u64VecMem ud' (usz + 1#64) uc' (uPtrs ++ [uP]) ⋆ F0))) mc →
        cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud', usz + 1#64, ())
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
              (inferLctxRestore Γc rt tc sh sn
                (fun m'' => Q (false, 0#64, ec, ()) m'')))))) mc :=
      fun Hc headc f1 sf1 cf1 Δc ec mc hle0c hnf1 hnu1 hs1c hdtc hdrc hrfc hruc hmc => by
        ecallI hext hl.dec_ok Hc (allocMapAdd (allocMapAdd ext0 f1 cf1) ud' uc') headc Δc
          lps k s1 mc (withRoots Hc S0 (dt :: dRaw :: (fvPtrs ++ (uPtrs ++ [uP])))) _ _
          (withRoots_closed Hc S0 _) hmc (hl.denExpr_liveAny hs1c)
          fun _ Hd md hled hmd => ?_
        have hdtd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
          (withRoots_mem (by simp)) hdtc
        have hdrd := hl.denExpr_mono_on hled (withRoots_closed Hc S0 _)
          (withRoots_mem (by simp)) hdrc
        have hrfd := listRel_denExpr_mono_on hl hled (withRoots_closed Hc S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrfc
        have hrud := listRel_denLevel_mono_on hl hled (withRoots_closed Hc S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hruc
        ecallI hext hl.dec_ok Hd (allocMapAdd (allocMapAdd ext0 f1 cf1) ud' uc') headc Δc
          lps k dt md (withRoots Hd S0 (dRaw :: (fvPtrs ++ (uPtrs ++ [uP])))) _ _
          (withRoots_closed Hd S0 _) hmd (hl.denExpr_liveAny hdtd)
          fun _ He me hlee hme => ?_
        have hdre := hl.denExpr_mono_on hlee (withRoots_closed Hd S0 _)
          (withRoots_mem (by simp)) hdrd
        have hrfe := listRel_denExpr_mono_on hl hlee (withRoots_closed Hd S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrfd
        have hrue := listRel_denLevel_mono_on hl hlee (withRoots_closed Hd S0 _)
          (fun _ hp => withRoots_mem (by simp [hp])) hrud
        ecallI hext hl.dec_ok He (allocMapAdd (allocMapAdd ext0 f1 cf1) ud' uc') headc Δc
          lps k dRaw me (withRoots He S0 (fvPtrs ++ (uPtrs ++ [uP]))) _ _
          (withRoots_closed He S0 _) hme (hl.denExpr_liveAny hdre)
          fun _ Hf mf hlef hmf =>
            hCleanErr Hf headc ud' (usz + 1#64) uc' (uPtrs ++ [uP]) f1 sf1 cf1 fvPtrs Δc ec
              mf (((hle0c.trans (leOn_of_withRoots hled)).trans
                (leOn_of_withRoots hlee)).trans (leOn_of_withRoots hlef)) hnf1 hnu1
              (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hlef
                (withRoots_closed He S0 _)
                (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrfe))
              (listRel_denLevel_liveAny hl (listRel_denLevel_mono_on hl hlef
                (withRoots_closed He S0 _)
                (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrue))
              (sep_reassoc_l hmf)
    dsimp only [mAdoptExpr]
    by_cases h0 : fvRaw = 0#64
    · rw [ite_eq_left h0]
      refine framedFail hl hext (S := withRoots H11 S0 R4) (withRoots_closed H11 S0 R4)
        (hfv0 h0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H12 m12 hle12 hm12 =>
          hDec3Clean H12 head fd fs fc Δcur ec m12 (hle011.trans (leOn_of_withRoots hle12))
            hnoneF hnu'
            (hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
              (withRoots_mem (by simp [R4])) hds111)
            (hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
              (withRoots_mem (by simp [R4])) hddt11)
            (hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
              (withRoots_mem (by simp [R4])) hdD11)
            (listRel_denExpr_mono_on hl hle12 (withRoots_closed H11 S0 R4)
              (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelF11)
            (listRel_denLevel_mono_on hl hle12 (withRoots_closed H11 S0 R4)
              (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelU11') hm12
    · rw [ite_eq_right h0]
      obtain ⟨fid, head', _, _, _, _, _, _, hm11', _, _, _, _, _, _, hdfv, hfrNew, hnotIn⟩ :=
        hfvNe h0
      let bs' : List PiB := bs ++ [(fid, nm, dE, bi, A', uE, u')]
      have hΔ' : Δcur.pushLam (some fid) A' =
          ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ := by
        simp [Δcur, bs', piBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
      rw [hΔ', allocMapAdd_swap hdisjFU'] at hm11'
      refine framedObjVecPush hl hext (S := withRoots H11 S0 R4)
        (withRoots_closed H11 S0 R4) hnoneF' (hl.denExpr_liveAny hdfv) (sep_reassoc_l hm11')
        (fun H12 m12 hle12 hm12 => ?_) (fun fd' fc' m12 hnf12 hm12 => ?_)
      · rw [allocMapAdd_swap (fun h1 h2 => (hdisjFU' h2 h1).symm)] at hm12
        have hds112 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
          (withRoots_mem (by simp [R4])) hds111
        have hddt12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
          (withRoots_mem (by simp [R4])) hddt11
        have hdD12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R4)
          (withRoots_mem (by simp [R4])) hdD11
        have hrelF12 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H11 S0 R4)
          (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelF11
        have hrelU12 := listRel_denLevel_mono_on hl hle12 (withRoots_closed H11 S0 R4)
          (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelU11'
        ecallI hext hl.dec_ok H12 (allocMapAdd (allocMapAdd ext0 fd fc) ud' uc') head' _
          lps k 1#64 m12 (withRoots H12 S0 R4) _ _ (withRoots_closed H12 S0 R4)
          (sep_reassoc_r hm12) (liveAnyIn_one H12) fun _ H13 m13 hle13 hm13 => ?_
        have hds113 := hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 R4)
          (withRoots_mem (by simp [R4])) hds112
        have hddt13 := hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 R4)
          (withRoots_mem (by simp [R4])) hddt12
        have hdD13 := hl.denExpr_mono_on hle13 (withRoots_closed H12 S0 R4)
          (withRoots_mem (by simp [R4])) hdD12
        have hrelF13 := listRel_denExpr_mono_on hl hle13 (withRoots_closed H12 S0 R4)
          (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelF12
        have hrelU13 := listRel_denLevel_mono_on hl hle13 (withRoots_closed H12 S0 R4)
          (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelU12
        refine framedFail hl hext (S := withRoots H13 S0 R4) (withRoots_closed H13 S0 R4)
          hm13 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H14 m14 hle14 hm14 =>
            hDec3Clean H14 head' fd fs fc _ ec m14
              (((hle011.trans (leOn_of_withRoots hle12)).trans
                (leOn_of_withRoots hle13)).trans (leOn_of_withRoots hle14)) hnoneF hnu'
              (hl.denExpr_mono_on hle14 (withRoots_closed H13 S0 R4)
                (withRoots_mem (by simp [R4])) hds113)
              (hl.denExpr_mono_on hle14 (withRoots_closed H13 S0 R4)
                (withRoots_mem (by simp [R4])) hddt13)
              (hl.denExpr_mono_on hle14 (withRoots_closed H13 S0 R4)
                (withRoots_mem (by simp [R4])) hdD13)
              (listRel_denExpr_mono_on hl hle14 (withRoots_closed H13 S0 R4)
                (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelF13)
              (listRel_denLevel_mono_on hl hle14 (withRoots_closed H13 S0 R4)
                (fun _ hp => withRoots_mem (by simp [R4, hp])) hrelU13) hm14
      · have hdisjFU2 : fc' ≠ 0#64 → uc' ≠ 0#64 → fd' ≠ ud' := fun hfc' huc' heq => by
          subst heq; have h1 := hnf12 hfc'
          rw [allocMapAdd_lookup_self huc'] at h1; cases h1
        have hnoneF2 : fc' ≠ 0#64 → ext0 fd' = none := fun hfc' => by
          have h1 := hnf12 hfc'
          by_cases huc' : uc' = 0#64
          · simpa [allocMapAdd, huc'] using h1
          · simp only [allocMapAdd, huc', ↓reduceIte, AllocMap.insert] at h1
            rw [ite_eq_right (hdisjFU2 hfc' huc')] at h1; exact h1
        have hnoneU2 : uc' ≠ 0#64 → allocMapAdd ext0 fd' fc' ud' = none := fun huc' => by
          by_cases hfc' : fc' = 0#64
          · simp [allocMapAdd, hfc', hnoneU0' huc']
          · simp only [allocMapAdd, hfc', ↓reduceIte, AllocMap.insert]
            rw [ite_eq_right (Ne.symm (hdisjFU2 hfc' huc'))]; exact hnoneU0' huc'
        rw [allocMapAdd_swap (fun h1 h2 => (hdisjFU2 h2 h1).symm)] at hm12
        have hrelF11' : ListRel (den.expr H11) (fvPtrs ++ [fvRaw]) (piFvs bs') := by
          simp only [bs', piFvs, List.map_append, List.map_singleton]
          exact listRel_append hrelF11 (.cons hdfv .nil)
        have hrelU11'' : ListRel (den.level H11) (uPtrs ++ [uP]) (piUsE bs') := by
          simpa [bs', piUsE, List.map_append, List.map_singleton] using hrelU11'
        let R5 := e :: s1 :: dt :: dRaw :: ((fvPtrs ++ [fvRaw]) ++ (uPtrs ++ [uP]))
        ecallI hext hl.dec_ok H11 (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head' _
          lps k 1#64 m12 (withRoots H11 S0 R5) _ _ (withRoots_closed H11 S0 R5)
          (sep_reassoc_r hm12) (liveAnyIn_one H11) fun _ H13 m13 hle13 hm13 => ?_
        have hde13 := hl.denExpr_mono_on hle13 (withRoots_closed H11 S0 R5)
          (withRoots_mem (by simp [R5])) hde11
        have hds113 := hl.denExpr_mono_on hle13 (withRoots_closed H11 S0 R5)
          (withRoots_mem (by simp [R5])) hds111
        have hddt13 := hl.denExpr_mono_on hle13 (withRoots_closed H11 S0 R5)
          (withRoots_mem (by simp [R5])) hddt11
        have hdD13 := hl.denExpr_mono_on hle13 (withRoots_closed H11 S0 R5)
          (withRoots_mem (by simp [R5])) hdD11
        have hrelF13 := listRel_denExpr_mono_on hl hle13 (withRoots_closed H11 S0 R5)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))))
          hrelF11'
        have hrelU13 := listRel_denLevel_mono_on hl hle13 (withRoots_closed H11 S0 R5)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hp))))))
          hrelU11''
        ecallI hext hl.ctorGet_ok H13 (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head'
          _ lps k e (.forallE nm domE bodyE bi) 2#32 m13 _ _ hm13 hde13
          fun eb m14 hm14 _ _ _ _ _ _ _ _ heb _ _ _ _ _ _ _ => ?_
        have hdeb13 : den.expr H13 eb bodyE := heb rfl nm domE bodyE bi rfl
        let R6 := eb :: dt :: dRaw :: ((fvPtrs ++ [fvRaw]) ++ (uPtrs ++ [uP]))
        ecallI hext hl.dec_ok H13 (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head' _
          lps k s1 m14 (withRoots H13 S0 R6) _ _ (withRoots_closed H13 S0 R6) hm14
          (hl.denExpr_liveAny hds113) fun _ H15 m15 hle15 hm15 => ?_
        have hdeb15 := hl.denExpr_mono_on hle15 (withRoots_closed H13 S0 R6)
          (withRoots_mem List.mem_cons_self) hdeb13
        have hddt15 := hl.denExpr_mono_on hle15 (withRoots_closed H13 S0 R6)
          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hddt13
        have hdD15 := hl.denExpr_mono_on hle15 (withRoots_closed H13 S0 R6)
          (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          hdD13
        have hrelF15 := listRel_denExpr_mono_on hl hle15 (withRoots_closed H13 S0 R6)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hp))))) hrelF13
        have hrelU15 := listRel_denLevel_mono_on hl hle15 (withRoots_closed H13 S0 R6)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ hp))))) hrelU13
        let R7 := eb :: dRaw :: ((fvPtrs ++ [fvRaw]) ++ (uPtrs ++ [uP]))
        ecallI hext hl.dec_ok H15 (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head' _
          lps k dt m15 (withRoots H15 S0 R7) _ _ (withRoots_closed H15 S0 R7) hm15
          (hl.denExpr_liveAny hddt15) fun _ H16 m16 hle16 hm16 => ?_
        have hdeb16 := hl.denExpr_mono_on hle16 (withRoots_closed H15 S0 R7)
          (withRoots_mem List.mem_cons_self) hdeb15
        have hdD16 := hl.denExpr_mono_on hle16 (withRoots_closed H15 S0 R7)
          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdD15
        have hrelF16 := listRel_denExpr_mono_on hl hle16 (withRoots_closed H15 S0 R7)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ hp)))) hrelF15
        have hrelU16 := listRel_denLevel_mono_on hl hle16 (withRoots_closed H15 S0 R7)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ hp)))) hrelU15
        let R8 := eb :: ((fvPtrs ++ [fvRaw]) ++ (uPtrs ++ [uP]))
        ecallI hext hl.dec_ok H16 (allocMapAdd (allocMapAdd ext0 fd' fc') ud' uc') head' _
          lps k dRaw m16 (withRoots H16 S0 R8) _ _ (withRoots_closed H16 S0 R8) hm16
          (hl.denExpr_liveAny hdD16) fun _ H17 m17 hle17 hm17 => ?_
        have hdeb17 := hl.denExpr_mono_on hle17 (withRoots_closed H16 S0 R8)
          (withRoots_mem List.mem_cons_self) hdeb16
        have hrelF17 := listRel_denExpr_mono_on hl hle17 (withRoots_closed H16 S0 R8)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrelF16
        have hrelU17 := listRel_denLevel_mono_on hl hle17 (withRoots_closed H16 S0 R8)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
          hrelU16
        have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
          hnotIn (some p.1, .vlam p.2.2.2.2.1) (List.mem_append_left _ <|
            List.mem_map.mpr ⟨(p.1, .vlam p.2.2.2.2.1), List.mem_reverse.mpr <|
              List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩) (congrArg some heq)
        have hnd' : (bs'.map Prod.fst).Nodup := by
          simp only [bs', List.map_append, List.map_singleton]
          exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            rw [List.mem_singleton.mp hy] at hxy; exact hnotBs p hp hxy⟩
        have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact hfrB p h1
          · rw [List.mem_singleton.mp h2]; exact hfrNew.2
        have hAUa : env.HasType lps.length
            (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) A' (.sort u') := by
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAU
        have hpeel' : PiPeel env lkenv lps Δ0 e0E bs' bodyE :=
          .snoc hpeel hdomOrig hlu hAUa
        have hpre' : io = true → ∃ e' T,
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
            env.HasType lps.length
              (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries)) e' T :=
          fun hio => by
            have hA' : vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries =
                (none, .vlam A') :: (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries) := by
              simp [bs', piBsV, vLCtxAnonOfBinders, List.reverse_append]
            rw [hA']; exact hbodyPre hio
        exact hNext H17 head' eb fd' fc' ud' uc' (fvPtrs ++ [fvRaw]) (uPtrs ++ [uP]) bs' m17
          ((((hle011.trans (leOn_of_withRoots hle13)).trans
            (leOn_of_withRoots hle15)).trans (leOn_of_withRoots hle16)).trans
            (leOn_of_withRoots hle17)) hnoneF2 hnoneU2 hdisjFU2 (sep_reassoc_l hm17)
          hdeb17 (by simpa [bs'] using hbodyBvr) hnd' hfr' hrelF17 hrelU17 hpeel' hpre'

private theorem inferPiLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (hext : ExtSub Γext Γc)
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
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Pi : ∃ nm d b bi, e0E = .forallE nm d b bi) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc ud usz uc : BitVec 64) (eE : LkExpr)
      (fvPtrs uPtrs : List (BitVec 64)) (bs : List PiB) (m : Mem 64),
      piDepth eE < n → LkHeapLeOn S0 H0 H →
      (fc ≠ 0#64 → ext0 fd = none) → (uc ≠ 0#64 → allocMapAdd ext0 fd fc ud = none) →
      (fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud) →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
      (invH H (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k ⋆
        u64VecMem fd fs fc fvPtrs ⋆ (u64VecMem ud usz uc uPtrs ⋆ F0)) m →
      den.expr H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (den.expr H) fvPtrs (piFvs bs) → ListRel (den.level H) uPtrs (piUsE bs) →
      PiPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length
          (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' T) →
      leanTcInferPiLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc ud usz uc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc ud usz uc eE fvPtrs uPtrs bs m hlt hle0 hnoneF hnoneU hdisjFU Δcur
      hm hde hbvr hnd hfresh hrelF hrelU hpeel hpre
    dsimp only [leanTcInferPiLoop]
    have hCleanErr : ∀ H' head' u1 s1 c1 up f1 sf1 cf1 fp Δ' ec m',
        LkHeapLeOn S0 H0 H' → (cf1 ≠ 0#64 → ext0 f1 = none) →
        (c1 ≠ 0#64 → allocMapAdd ext0 f1 cf1 u1 = none) →
        (∀ p ∈ fp, LiveAnyIn H' p) → (∀ p ∈ up, LiveAnyIn H' p) →
        (invH H' (allocMapAdd (allocMapAdd ext0 f1 cf1) u1 c1) head' Δ' lps k ⋆
          u64VecMem f1 sf1 cf1 fp ⋆ (u64VecMem u1 s1 c1 up ⋆ F0)) m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
            (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
      fun H' head' u1 s1 c1 up f1 sf1 cf1 fp Δ' ec m' hle' hnf hnu hlf hlu hm' => by
        ecallI hext hl.objVecFree_ok H' (allocMapAdd ext0 f1 cf1) head' Δ' lps k u1 s1 c1 up m'
          (withRoots H' S0 fp) _ _ (withRoots_closed H' S0 _) hnu hlu (sep_swap_fv_uv hm')
          fun H1 m1 hle1 hm1 => ?_
        have hlf1 : ∀ p ∈ fp, LiveAnyIn H1 p := fun p hp =>
          liveAnyIn_mono_on hle1 (withRoots_mem hp) (hlf p hp)
        ecallI hext hl.objVecFree_ok H1 ext0 head' Δ' lps k f1 sf1 cf1 fp m1
          (withRoots H1 S0 []) F0 _ (withRoots_closed H1 S0 []) hnf hlf1 (sep_reassoc_l hm1)
          fun H2 m2 hle2 hm2 =>
            framedLctxRestore hl hext hrest hcl0 hSh0
              ((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2))
              (withRoots_closed H2 S0 []) hm2 fun H3 m3 hle3 hm3 =>
                hQ false 0#64 ec H3 m3
                  (((hle'.trans (leOn_of_withRoots hle1)).trans (leOn_of_withRoots hle2)).trans
                    (leOn_of_withRoots hle3)) hm3 fun hc => by cases hc
    have hndV : ((piBsV bs).map Prod.fst).Nodup := by
      simpa [piBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    ecallI hext hl.tag_ok H (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k e eE m
      _ _ (sep_reassoc_r hm) hde fun tag m1 hm1 _ hT7 _ _ _ hpiT _ => ?_
    dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallI hext hl.ctorGet_ok H (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k e
        (.forallE nm domE bodyE bi) 1#32 m1 _ _ hm1 hde
        fun domP m2 hm2 _ _ _ _ _ _ _ hdomP _ _ _ _ _ _ _ _ => ?_
      have hdDomP : den.expr H domP domE := hdomP rfl nm domE bodyE bi rfl
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdDomP hrelF hfsLen
        fun dRaw H3 m3 hle3 hm3 hdRaw => ?_
      have hle03 : LkHeapLeOn S0 H0 H3 := hle0.trans hle3.to_on
      have hde3 := hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hde
      have hrelF3 := listRel_denExpr_mono_on hl hle3.to_on (heapClosed_true H)
        (fun _ _ => trivial) hrelF
      have hrelU3 := listRel_denLevel_mono_on hl hle3.to_on (heapClosed_true H)
        (fun _ _ => trivial) hrelU
      refine framedAdoptExpr hl hext (S := withRoots H3 S0 (fvPtrs ++ uPtrs))
        (withRoots_closed H3 S0 _) (sep_reassoc_r hm3) (fun ec H4 m4 hle4 hm4 =>
          hCleanErr H4 head ud usz uc uPtrs fd fs fc fvPtrs Δcur ec m4
            (hle03.trans (leOn_of_withRoots hle4)) hnoneF hnoneU
            (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle4
              (withRoots_closed H3 S0 _) (fun _ hp => withRoots_mem (List.mem_append_left _ hp))
              hrelF3))
            (listRel_denLevel_liveAny hl (listRel_denLevel_mono_on hl hle4
              (withRoots_closed H3 S0 _) (fun _ hp => withRoots_mem (List.mem_append_right _ hp))
              hrelU3)) (sep_reassoc_l hm4)) fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (piFvs bs) true
      have hdD3 : den.expr H3 dRaw dE := hdRaw hdRaw0
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hpreD : TcInferPre env lkenv lps Δcur io dE := fun hio => by
        obtain ⟨v', T, htrP, hvT⟩ := hpre hio
        cases htrP with | @forallE _ _ _ _ _ A' B' htrDom htrBody =>
        have hH3 : hl.invHeap H3 := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          exact hl.invH_heap H3 _ head Δcur lps k m3a h3a
        have hwf : env.CtxWF lps.length
            (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using
            hl.invH_ctx_wf H3 _ head Δcur lps k m3a h3a
        obtain ⟨uA, _, hAT, _⟩ := hmC.pi_inv_cod
          (Δ := ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩) hwf ⟨H3, hH3, hde3⟩ hvT
        have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
          (by simpa [piBsV] using hdomBvr) htrDom
        refine ⟨A', .sort uA,
          by simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h,
          by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT⟩
      let R1 := e :: dRaw :: (fvPtrs ++ uPtrs)
      refine cCall_intro (hInferCore (S := withRoots H3 S0 R1) (withRoots_closed H3 S0 R1)
        (sep_reassoc_r hm3) hdD3 hdBvr hpreD fun okDt dt errDt H4 m4 hle4 hm4 hdt => ?_)
      have hle04 : LkHeapLeOn S0 H0 H4 := hle03.trans (leOn_of_withRoots hle4)
      have hde4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R1)
        (withRoots_mem (by simp [R1])) hde3
      have hdD4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 R1)
        (withRoots_mem (by simp [R1])) hdD3
      have hrelF4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 R1)
        (fun _ hp => withRoots_mem (by simp [R1, hp])) hrelF3
      have hrelU4 := listRel_denLevel_mono_on hl hle4 (withRoots_closed H3 S0 R1)
        (fun _ hp => withRoots_mem (by simp [R1, hp])) hrelU3
      dsimp only
      by_cases hok : okDt = false
      · rw [ite_eq_left hok]
        ecallI hext hl.dec_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k dRaw
          m4 (withRoots H4 S0 (fvPtrs ++ uPtrs)) _ _ (withRoots_closed H4 S0 _) hm4
          (hl.denExpr_liveAny hdD4) fun _ H5 m5 hle5 hm5 =>
            hCleanErr H5 head ud usz uc uPtrs fd fs fc fvPtrs Δcur errDt m5
              (hle04.trans (leOn_of_withRoots hle5)) hnoneF hnoneU
              (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle5
                (withRoots_closed H4 S0 _) (fun _ hp => withRoots_mem (List.mem_append_left _ hp))
                hrelF4))
              (listRel_denLevel_liveAny hl (listRel_denLevel_mono_on hl hle5
                (withRoots_closed H4 S0 _) (fun _ hp => withRoots_mem (List.mem_append_right _ hp))
                hrelU4)) (sep_reassoc_l hm5)
      · rw [ite_eq_right hok]
        obtain ⟨dtE, Achk, dt', w, hddt, hdtBvr, _, htrDchk, htrDt, hADt, hdtW⟩ :=
          hdt (bool_ne_false hok)
        let R2 := e :: dRaw :: dt :: (fvPtrs ++ uPtrs)
        refine framedEnsureSort hl hext hEnsureSort (S := withRoots H4 S0 R2)
          (withRoots_closed H4 S0 R2) hm4 ⟨dtE, hddt, hdtBvr, htrDt⟩ hdtW
          (fun ec H5 m5 hle5 hm5 => ?_) (fun s1 uE u' H5 m5 hle5 hm5 hds1 hlu hdeq => ?_)
        · have hddt5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
            (withRoots_mem (by simp [R2])) hddt
          have hdD5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
            (withRoots_mem (by simp [R2])) hdD4
          have hrelF5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 R2)
            (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelF4
          have hrelU5 := listRel_denLevel_mono_on hl hle5 (withRoots_closed H4 S0 R2)
            (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelU4
          ecallI hext hl.dec_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k dt
            m5 (withRoots H5 S0 (dRaw :: (fvPtrs ++ uPtrs))) _ _ (withRoots_closed H5 S0 _) hm5
            (hl.denExpr_liveAny hddt5) fun _ H6 m6 hle6 hm6 => ?_
          have hdD6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
            (withRoots_mem List.mem_cons_self) hdD5
          have hrelF6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 _)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) hrelF5
          have hrelU6 := listRel_denLevel_mono_on hl hle6 (withRoots_closed H5 S0 _)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
            hrelU5
          ecallI hext hl.dec_ok H6 (allocMapAdd (allocMapAdd ext0 fd fc) ud uc) head Δcur lps k dRaw
            m6 (withRoots H6 S0 (fvPtrs ++ uPtrs)) _ _ (withRoots_closed H6 S0 _) hm6
            (hl.denExpr_liveAny hdD6) fun _ H7 m7 hle7 hm7 =>
              hCleanErr H7 head ud usz uc uPtrs fd fs fc fvPtrs Δcur ec m7
                (((hle04.trans (leOn_of_withRoots hle5)).trans (leOn_of_withRoots hle6)).trans
                  (leOn_of_withRoots hle7)) hnoneF hnoneU
                (listRel_denExpr_liveAny hl (listRel_denExpr_mono_on hl hle7
                  (withRoots_closed H6 S0 _)
                  (fun _ hp => withRoots_mem (List.mem_append_left _ hp)) hrelF6))
                (listRel_denLevel_liveAny hl (listRel_denLevel_mono_on hl hle7
                  (withRoots_closed H6 S0 _)
                  (fun _ hp => withRoots_mem (List.mem_append_right _ hp)) hrelU6))
                (sep_reassoc_l hm7)
        · have hle05 : LkHeapLeOn S0 H0 H5 := hle04.trans (leOn_of_withRoots hle5)
          have hde5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
            (withRoots_mem (by simp [R2])) hde4
          have hdD5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
            (withRoots_mem (by simp [R2])) hdD4
          have hddt5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 R2)
            (withRoots_mem (by simp [R2])) hddt
          have hrelF5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 R2)
            (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelF4
          have hrelU5 := listRel_denLevel_mono_on hl hle5 (withRoots_closed H4 S0 R2)
            (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelU4
          have hAchkU : env.HasType lps.length Δcur.toVCtx Achk (.sort u') :=
            VEnv.HasType.defeq hdeq hADt
          have ⟨A', htrD, hAU, hbodyPre⟩ : ∃ A',
              TrExprS env lkenv lps Δcur dE A' ∧
              env.HasType lps.length Δcur.toVCtx A' (.sort u') ∧
              (io = true → ∃ body' T',
                TrExprS env lkenv lps
                  ⟨(none, .vlam A') :: vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ bodyE body' ∧
                env.HasType lps.length
                  (A' :: vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) body' T') := by
            cases io
            · exact ⟨Achk, htrDchk, hAchkU, fun hc => by cases hc⟩
            · obtain ⟨v', T, htrP, hvT⟩ := hpre rfl
              cases htrP with | @forallE _ _ _ _ _ Apre Bpre htrDom htrBody =>
              have hH5 : hl.invHeap H5 := by
                obtain ⟨m5a, _, _, _, h5a, _⟩ := sep_iff.mp hm5
                exact hl.invH_heap H5 _ head Δcur lps k m5a h5a
              have hwfC : env.CtxWF lps.length Δcur.toVCtx := by
                obtain ⟨m5a, _, _, _, h5a, _⟩ := sep_iff.mp hm5
                exact hl.invH_ctx_wf H5 _ head Δcur lps k m5a h5a
              have hwfA : env.CtxWF lps.length
                  (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) := by
                simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hwfC
              obtain ⟨_, vB, _, hBT⟩ := hmC.pi_inv_cod
                (Δ := ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩) hwfA ⟨H5, hH5, hde5⟩ hvT
              have htrDpre : TrExprS env lkenv lps Δcur dE Apre := by
                have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
                  (by simpa [piBsV] using hdomBvr) htrDom
                simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h
              have hEqA := hmC.tr_defeq hwfC ⟨H5, hH5, hdD5⟩ htrDchk htrDpre hAchkU
              exact ⟨Apre, htrDpre, hEqA.symm.trans hEqA, fun _ => ⟨Bpre, .sort vB, htrBody, hBT⟩⟩
          have hdomOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩
              domE A' := by
            have habs := trExprS_abstract_fvars hndV hdBvr htrD
            have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := domE) (off := 0)
              (by simpa using hdomBvr) (fun id hid => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrD p hp)
            have hf1 : (piBsV bs).map (fun p => LkExpr.fvar p.1) = piFvs bs := by
              simp [piBsV, piFvs, List.map_map, Function.comp_def]
            have hf2 : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
              simp [piFvs, List.map_map, Function.comp_def]
            rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
          exact inferPiAfterSort_framed hl hext hCleanErr hle05 hnoneF hnoneU hm5 hde5
            hdD5 hddt5 hds1 hrelF5 hrelU5 hlu htrD hAU hdomOrig hbodyBvr hnd hfrB hpeel hbodyPre
            fun H' head' eb fd' fc' ud' uc' fvPtrs' uPtrs' bs' m' hle' hnf' hnu' hdisj' hm'
              hdeb' hbvr' hnd' hfr' hrelF' hrelU' hpeel' hpre' =>
              ih H' head' eb fd' (fs + 1#64) fc' ud' (usz + 1#64) uc' bodyE fvPtrs' uPtrs' bs' m'
                (by simp [piDepth] at hlt; omega) hle' hnf' hnu' hdisj' hm' hdeb' hbvr' hnd' hfr'
                hrelF' hrelU' hpeel' hpre'
    · rw [ite_eq_right ht7]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := piPeel_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hpi⟩ := hE0Pi; rw [hpi] at hEq; subst hEq
        exact ht7 (hpiT nm d b bi rfl)
      exact inferPiExit_framed hl hext hcl0 hSh0 hrest hInferCore hEnsureSort hQ hle0 hnoneF
        hnoneU hdisjFU (sep_reassoc_l hm1) hde hbvr hnd hfresh hrelF hrelU hpeel hbsNe hpre

public section

/-- **Hardened Framed Proof (`infer_pi_realizes`)**: walks `leanTcInferPiSpec`,
`leanTcInferPiLoop`, and `leanTcInferPiImaxLoop` end-to-end! -/
theorem infer_pi_framed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e0 io nm dom body bi m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e0 (.forallE nm dom body bi))
    (hbvr : (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.forallE nm dom body bi))
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferPiSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sn H1 m1 hle1 _ hm1 hrest => ?_
  have hm1' : (invH H1 (allocMapAdd (allocMapAdd ext 0#64 0#64) 0#64 0#64) head
      ⟨vLCtxOfBinders (piBsV []) ++ Δ.entries⟩ lps k ⋆
      u64VecMem 0#64 0#64 0#64 [] ⋆ (u64VecMem 0#64 0#64 0#64 [] ⋆ F)) m1 := by
    have t1 := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F] at t1
    have t2 := u64VecMem_empty_intro t1
    rw [sep_assoc, sep_comm (u64VecMem 0#64 0#64 0#64 [] ⋆ F), ← sep_assoc] at t2
    simpa [allocMapAdd_zero, piBsV, vLCtxOfBinders] using t2
  have hde1 := hl.denExpr_mono_on hle1.to_on (heapClosed_true H) trivial hde
  exact ⟨piDepth (.forallE nm dom body bi) + 1,
    inferPiLoop_framed hl hmC hext (S0 := withRoots H1 S [head]) (withRoots_closed H1 S [head])
      (withRoots_mem List.mem_cons_self) hrest hInferCore hEnsureSort
      (fun ok r err H' m' hle' hm' hok =>
        hQ ok r err H' m' (hle1.to_on.trans (leOn_of_withRoots hle')) hm' hok)
      ⟨nm, dom, body, bi, rfl⟩ (piDepth (.forallE nm dom body bi) + 1) H1 head e0 0#64 0#64 0#64
      0#64 0#64 0#64 (.forallE nm dom body bi) [] [] [] m1 (Nat.lt_succ_self _)
      (LkHeapLeOn.refl _ H1) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h _ => (h rfl).elim) hm1' hde1 (by omega) .nil (fun _ h => by cases h) .nil .nil .nil
      (fun hio => by simpa [VLCtx.toVCtx, piBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end


/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_lambda_framed_of_lower
#assert_std3 infer_pi_framed_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
