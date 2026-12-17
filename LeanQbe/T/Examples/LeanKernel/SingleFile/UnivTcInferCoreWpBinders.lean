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
# `TcLowerDeepInv` Binder Loops (`infer_lambda`/`pi`/`let`) (`UnivTcInferCoreWpBinders`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) separation-logic framed proofs of all `3` local-context
binder loops (`leanTcInferLambdaSpec`, `leanTcInferPiSpec`, `leanTcInferLetSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Core.Spec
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

private theorem framedInstRev0 {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {Δ lps k rt eP eE data sz cap ptrs es m} {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m)
    (he : den.expr eP eE) (hrel : ListRel den.expr ptrs es) (hlen : ptrs.length = sz.toNat)
    (hk : ∀ r m', (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m' →
      (r ≠ 0#64 → den.expr r (eE.instantiatePure 0 es true)) → cont r m') :
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, eP, sz, data, ()) cont m := by
  have h : Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, sz, data + 0#64 * 8#64, ()) m
      (fun r => cont r.1) (fun _ _ _ _ => False) :=
    hl.instRev_ok Δ lps k rt eP eE data sz cap ptrs es 0#64 sz m F _ hm he hrel (by simp [hlen])
      fun r m' hm' hr => hk r m' hm' fun hr0 => by
        have htake : (es.drop (0#64 : BitVec 64).toNat).take sz.toNat = es := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [h0, List.drop_zero, ← hlen, listRel_length hrel]; exact List.take_length
        have h1 := hr hr0; rwa [htake] at h1
  have h0 : data + 0#64 * 8#64 = data := by simp
  rw [h0] at h
  exact cCall_extSub hext h (by decide)

private theorem sep_swap_fv_uv {P A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ (B ⋆ Q)) m) : (P ⋆ B ⋆ (A ⋆ Q)) m := by
  rw [← sep_assoc (P ⋆ A), sep_assoc P A B, sep_comm A B, ← sep_assoc P B A,
    sep_assoc (P ⋆ B)] at h; exact h

/-! ## 6. Complete Separation-Logic Framed Proofs of ALL `5` Cyclic Loop Specs -/

/-! ### 6A. `infer_lambda` (`leanTcInferLambdaSpec` + `leanTcInferLambdaLoop`) -/

private abbrev LamB := LkName × LkName × LkExpr × LkBinderInfo × VExpr
private def lamBsV (bs : List LamB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlam x.2.2.2.2)
private def lamFvs (bs : List LamB) : List LkExpr := bs.map fun x => .fvar x.1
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
    TrExprS env lkenv lps Δ0 resE resV ∧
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
  refine ⟨h0.1, h0.2, fun x tl b0 b0' u0 hcons htrD0 hD0T htrB0 hB0T => ?_⟩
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
      ((tl.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1)).length + 1) = 0 := by
    simp [lamFvs]
  rw [h0sub, List.take_zero]
  have habsNil : x.2.2.1.abstractPure 0 [] = x.2.2.1 := by unfold LkExpr.abstractPure; rfl
  rw [habsNil]; exact .lam htrD0 htrB0 h1 hD0T hB0T

private theorem inferLambdaLoop_framed {env lkenv tc inv den Γext Γc}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ0 lps rt sh sn io e0E} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hrest : ∀ Δ' k' m' (F' : Mem 64 → Prop), (inv Δ' lps k' ⋆ F') m' →
      ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (inv Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ0 e0E r) → Q (ok, r, err, ()) m')
    (hE0Lam : ∃ nm d b bi, e0E = .lam nm d b bi) :
    ∀ (n : Nat) (e fd fs fc : BitVec 64) (eE : LkExpr) (fvPtrs : List (BitVec 64))
      (bs : List LamB) (m : Mem 64),
      lamDepth eE < n →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (lamBsV bs) ++ Δ0.entries⟩
      (inv Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F0) m →
      den.expr e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel den.expr fvPtrs (lamFvs bs) →
      LamPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) e' T) →
      leanTcInferLambdaLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro e fd fs fc eE fvPtrs bs m hlt Δcur hm hde hbvr hnd hfresh hrel hpeel hpre
    dsimp only [leanTcInferLambdaLoop]
    have hClean : ∀ d s c ps' Δ' res m', (inv Δ' lps k ⋆ u64VecMem d s c ps' ⋆ F0) m' →
        (res.1 = true → TcInferPost env lkenv lps den.expr Δ0 e0E res.2.1) →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m' :=
      fun d s c ps' Δ' ⟨ok, v, err, ⟨⟩⟩ m' hm' hok => by
        ecallI hext hl.objVecFree_ok Δ' lps k rt d s c ps' m' F0 _ hm' fun m1 hm1 =>
          framedLctxRestore hl hext hrest hm1 fun m2 hm2 => hQ ok v err m2 hm2 hok
    have hndV : ((lamBsV bs).map Prod.fst).Nodup := by
      simpa [lamBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hrelLen : fvPtrs.length = bs.length := by simpa [lamFvs] using listRel_length hrel
    ecallI hext hl.tag_ok Δcur lps k e m _ _ (sep_reassoc_r hm)
      fun tag m1 hm1 hT6 _ _ _ hlamT _ _ => ?_
    dsimp only
    by_cases ht6 : tag = 6#32
    · rw [ite_eq_left ht6]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT6 ht6 eE hde
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallI hext hl.ctorGet_ok Δcur lps k e 1#32 m1 _ _ hm1
        fun domP m2 hm2 _ _ _ _ hdomP _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdDomP : den.expr domP domE := hdomP rfl nm domE bodyE bi hde
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdDomP hrel hfsLen
        fun dRaw m3 hm3 hdRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm3) (fun ec m' hm' =>
        hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (lamFvs bs) true
      have hdD : den.expr dRaw dE := hdRaw hdRaw0
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = lamFvs bs := by
          simp [lamFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hafterChk : ∀ A' uA m4, (inv Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m4 →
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
        fun A' uA m4 hm4 htrD hAT hbodyPre => by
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
        ecallI hext hl.ctorGet_ok Δcur lps k e 0#32 m4 _ _ hm4
          fun bn m5 hm5 _ _ _ hbn _ _ _ _ _ _ _ _ _ _ _ _ => ?_
        ecallI hext hl.binderInfo_ok Δcur lps k e m5 _ _ hm5 fun biW m6 hm6 => ?_
        ecallI hext hl.mkCdeclFresh_ok Δcur lps k rt (hl.tcSt + 24#64) bn dRaw biW nm dE A' uA
          bodyE m6 _ _ hm6 (hbn rfl nm domE bodyE bi hde) hdD htrD hAT
          fun fvRaw m7 hfv0 hfvNe => ?_
        dsimp only [mAdoptExpr]
        by_cases h0 : fvRaw = 0#64
        · rw [ite_eq_left h0]
          refine framedFail hl hext (hfv0 h0) fun ec m8 hm8 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt dRaw m8 _ _ hm8 fun _ m9 hm9 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m9 (sep_reassoc_l hm9)
              fun hc => by cases hc
        · rw [ite_eq_right h0]
          obtain ⟨fid, hm7', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
          let bs' : List LamB := bs ++ [(fid, nm, dE, bi, A')]
          have hΔ' : Δcur.pushLam (some fid) A' = ⟨vLCtxOfBinders (lamBsV bs') ++ Δ0.entries⟩ := by
            simp [Δcur, bs', lamBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
          rw [hΔ'] at hm7'
          refine framedObjVecPush hl hext (sep_reassoc_l hm7') (fun d' s' c' m8 hm8 => ?_)
            (fun d' c' m8 hm8 => ?_)
          · ecallI hext hl.dec_ok _ lps k rt 1#64 m8 _ _ (sep_reassoc_r hm8) fun _ m9 hm9 =>
              framedFail hl hext hm9 fun ec m10 hm10 => ?_
            ecallI hext hl.dec_ok _ lps k rt dRaw m10 _ _ hm10 fun _ m11 hm11 =>
              hClean d' s' c' fvPtrs _ (false, 0#64, ec, ()) m11 (sep_reassoc_l hm11)
                fun hc => by cases hc
          · ecallI hext hl.dec_ok _ lps k rt 1#64 m8 _ _ (sep_reassoc_r hm8) fun _ m9 hm9 => ?_
            ecallI hext hl.ctorGet_ok _ lps k e 2#32 m9 _ _ hm9
              fun eb m10 hm10 _ _ _ _ _ heb _ _ _ _ _ _ _ _ _ _ => ?_
            ecallI hext hl.dec_ok _ lps k rt dRaw m10 _ _ hm10 fun _ m11 hm11 => ?_
            have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
              hnotIn (some p.1, .vlam p.2.2.2.2) (List.mem_append_left _ <|
                List.mem_map.mpr ⟨(p.1, .vlam p.2.2.2.2), List.mem_reverse.mpr <|
                  List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩) (congrArg some heq)
            have hnd' : (bs'.map Prod.fst).Nodup := by
              simp only [bs', List.map_append, List.map_singleton]
              exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                rw [List.mem_singleton.mp hy] at hxy; exact hnotBs p hp hxy⟩
            have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp => by
              rcases List.mem_append.mp hp with h1 | h2
              · exact hfrB p h1
              · rw [List.mem_singleton.mp h2]; exact hfrNew
            have hrel' : ListRel den.expr (fvPtrs ++ [fvRaw]) (lamFvs bs') := by
              simp only [bs', lamFvs, List.map_append, List.map_singleton]
              exact listRel_append hrel (.cons hdfv .nil)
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
            exact ih eb d' (fs + 1#64) c' bodyE (fvPtrs ++ [fvRaw]) bs' m11
              (by simp [lamDepth] at hlt; omega) (sep_reassoc_l hm11) (heb rfl nm domE bodyE bi hde)
              (by simpa [bs'] using hbodyBvr) hnd' hfr' hrel' hpeel' hpre'
      cases io
      · simp only [↓reduceIte]
        refine cCall_intro (hInferCore (sep_reassoc_r hm3) hdD (fun hc => by cases hc)
          fun okDt dt errDt m4 hm4 hdt => ?_)
        dsimp only
        by_cases hok : okDt = false
        · rw [ite_eq_left hok]
          ecallI hext hl.dec_ok Δcur lps k rt dRaw m4 _ _ hm4 fun _ m5 hm5 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, errDt, ()) m5 (sep_reassoc_l hm5)
              fun hc => by cases hc
        · rw [ite_eq_right hok]
          obtain ⟨dtE, A', dt', w, hddt, _, htrD, htrDt, hADt, hdtW⟩ :=
            hdt (bool_ne_false hok)
          refine framedEnsureSort hl hext hEnsureSort hm4 ⟨dtE, hddt, htrDt⟩ hdtW
            (fun ec m5 hm5 => ?_) (fun ds uE uA m5 hm5 _ _ hdeq => ?_)
          · ecallI hext hl.dec_ok Δcur lps k rt dt m5 _ _ hm5 fun _ m6 hm6 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt dRaw m6 _ _ hm6 fun _ m7 hm7 =>
              hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m7 (sep_reassoc_l hm7)
                fun hc => by cases hc
          · ecallI hext hl.dec_ok Δcur lps k rt ds m5 _ _ hm5 fun _ m6 hm6 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt dt m6 _ _ hm6 fun _ m7 hm7 =>
              hafterChk A' uA m7 hm7 htrD (VEnv.HasType.defeq hdeq hADt) fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨v', T, htrL, hvT⟩ := hpre rfl
        cases htrL with | lam htrDom htrBody =>
        rename_i A' b'
        have hwf : env.CtxWF lps.length
            (vLCtxToVCtx (vLCtxAnonOfBinders (lamBsV bs) ++ Δ0.entries)) := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using
            hl.inv_ctx_wf Δcur lps k m3a h3a
        obtain ⟨uA, B', hAT, hbT⟩ := hmC.lam_inv hwf hvT
        have htrD : TrExprS env lkenv lps Δcur dE A' := by
          have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
            (by simpa [lamBsV] using hdomBvr) htrDom
          simpa [Δcur, dE, lamBsV, lamFvs, List.map_map, Function.comp_def] using h
        have hATc : env.HasType lps.length Δcur.toVCtx A' (.sort uA) := by
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT
        exact hafterChk A' uA m3 (sep_reassoc_r hm3) htrD hATc fun _ => ⟨b', B', htrBody, hbT⟩
    · rw [ite_eq_right ht6]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := lamPeel_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hlam⟩ := hE0Lam; rw [hlam] at hEq; subst hEq
        exact ht6 (hlamT nm d b bi hde)
      refine framedInstRev0 hl hext (sep_reassoc_l hm1) hde hrel hfsLen fun bRaw m2 hm2 hbRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm2) (fun ec m' hm' =>
        hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun hbRaw0 => ?_
      let bE := eE.instantiatePure 0 (lamFvs bs) true
      have hdB : den.expr bRaw bE := hbRaw hbRaw0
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
      refine cCall_intro (hInferCore (sep_reassoc_r hm2) hdB hpreB
        fun okR0 r0 errR0 m3 hm3 hr0 => ?_)
      dsimp only
      by_cases hok : okR0 = false
      · rw [ite_eq_left hok]
        ecallI hext hl.dec_ok Δcur lps k rt bRaw m3 _ _ hm3 fun _ m4 hm4 =>
          hClean fd fs fc fvPtrs Δcur (false, 0#64, errR0, ()) m4 (sep_reassoc_l hm4)
            fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨r0E, e', r0', uR, hdr0, _, htrB, htrR0, he'R0, hr0U⟩ :=
          hr0 (bool_ne_false hok)
        ecallI hext hl.cheapBeta_ok Δcur lps k rt r0 r0E r0' uR m3 _ _ hm3 hdr0 htrR0 hr0U
          fun r1Raw m4 hm4 hr1 => ?_
        refine framedAdoptExpr hl hext hm4 (fun ec m5 hm5 => ?_) fun hr10 => ?_
        · ecallI hext hl.dec_ok Δcur lps k rt r0 m5 _ _ hm5 fun _ m6 hm6 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt bRaw m6 _ _ hm6 fun _ m7 hm7 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m7 (sep_reassoc_l hm7)
              fun hc => by cases hc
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
          obtain ⟨htrRes, ⟨uAll, hresU⟩, hchk⟩ :=
            mkPiLamPure_sound bs hnd hr1Bvr htrR1 hr1U (lamPeel_doms hpeel)
          dsimp only [inferLctxMkPi]
          ecallI hext hl.mkPiLam_ok Δ0 lps k rt fd fs fc fvPtrs r1Raw r1E bs m4 F0 _
            (sep_reassoc_l hm4) hdr1 hrel fun res m5 hm5 hres => ?_
          dsimp only
          by_cases hres0 : res = 0#64
          · rw [ite_eq_left hres0]
            ecallI hext hl.validateFvars_ok Δcur lps k fs fd m5 _ _ (sep_reassoc_r hm5)
              fun okV m6 hm6 => ?_
            dsimp only
            have hErrClean : ∀ ec m7, (inv Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m7 →
                cDec Γc rt r1Raw (cDec Γc rt r0 (cDec Γc rt bRaw
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn
                      (fun m'' => Q (false, 0#64, ec, ()) m''))))) m7 := fun ec m7 hm7 => by
              ecallI hext hl.dec_ok Δcur lps k rt r1Raw m7 _ _ hm7 fun _ m8 hm8 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt r0 m8 _ _ hm8 fun _ m9 hm9 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt bRaw m9 _ _ hm9 fun _ m10 hm10 =>
                hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m10 (sep_reassoc_l hm10)
                  fun hc => by cases hc
            by_cases hokV : okV = 0#32
            · rw [ite_eq_left hokV]; exact framedFail hl hext hm6 hErrClean
            · rw [ite_eq_right hokV]; exact framedFail hl hext hm6 hErrClean
          · rw [ite_eq_right hres0]
            have hpost : TcInferPost env lkenv lps den.expr Δ0 e0E res := by
              cases hcons : bs with
              | nil => exact absurd hcons hbsNe
              | cons x tl =>
                obtain ⟨b0, b0', u0, he0, hd0, hD0T, htrB0, hb0T⟩ := hhd x tl hcons
                have htrRes' : TrExprS env lkenv lps Δ0
                    (lkMkPiLamPure r1E (bs.map fun y => .fvar y.1)
                      (bs.map fun y => (y.2.1, y.2.2.1, y.2.2.2.1))
                      (r1E.abstractPure 0 (bs.map fun y => .fvar y.1)))
                    (VExpr.foralls (bs.map (·.2.2.2.2)) r1') := htrRes
                refine ⟨_, e0', VExpr.foralls (bs.map (·.2.2.2.2)) r1', uAll, hres hres0, ?_,
                  htr0, htrRes', h0T, hresU⟩
                rw [he0]; exact hchk x tl b0 b0' u0 hcons hd0 hD0T htrB0 hb0T
            ecallI hext hl.dec_ok Δcur lps k rt r1Raw m5 _ _ (sep_reassoc_r hm5) fun _ m6 hm6 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt r0 m6 _ _ hm6 fun _ m7 hm7 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt bRaw m7 _ _ hm7 fun _ m8 hm8 =>
              hClean fd fs fc fvPtrs Δcur (true, res, 0#32, ()) m8 (sep_reassoc_l hm8)
                fun _ => hpost

public section

/-- **Framed Proof #4 (`infer_lambda_realizes`)**: walks `leanTcInferLambdaSpec` +
`leanTcInferLambdaLoop` end-to-end! -/
theorem infer_lambda_framed_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e0 io nm dom body bi m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e0 (.lam nm dom body bi))
    (hbvr : (LkExpr.lam nm dom body bi).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.lam nm dom body bi))
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLambdaSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sh sn m1 hm1 hrest => ?_
  have hm1' : (inv ⟨vLCtxOfBinders (lamBsV []) ++ Δ.entries⟩ lps k ⋆
      u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
    have t := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F, ← sep_assoc] at t; simpa [lamBsV, vLCtxOfBinders] using t
  exact ⟨lamDepth (.lam nm dom body bi) + 1,
    inferLambdaLoop_framed hmC hl hext hrest hInferCore hEnsureSort hQ ⟨nm, dom, body, bi, rfl⟩
      (lamDepth (.lam nm dom body bi) + 1) e0 0#64 0#64 0#64 (.lam nm dom body bi) [] [] m1
      (Nat.lt_succ_self _) hm1' hde (by omega) .nil (fun _ h => by cases h) .nil .nil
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

private theorem inferPiImaxLoop_framed {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt ud usz uc uPtrs usE uBodyE} {F : Mem 64 → Prop}
    {onDone : BitVec 64 → Mem 64 → Prop} {onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hrelU : ListRel den.level uPtrs usE)
    (hErr : ∀ rl ec m', (inv Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m' → onErr rl ec m')
    (hDone : ∀ rLvl wE m', (inv Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m' →
      den.level rLvl wE → (∀ ρ, wE.eval ρ = (usE.foldr LkLevel.imax uBodyE).eval ρ) →
      onDone rLvl m') :
    ∀ (n : Nat) (i rLvl : BitVec 64) (wE : LkLevel) (m : Mem 64),
      i.toNat < n → i.toNat ≤ uPtrs.length →
      (inv Δ lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ F) m → den.level rLvl wE →
      (∀ ρ, wE.eval ρ = ((usE.drop i.toNat).foldr LkLevel.imax uBodyE).eval ρ) →
      leanTcInferPiImaxLoop Γc rt tc hl.tcSt ud onDone onErr n i rLvl m := by
  intro n; induction n with
  | zero => intro _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro i rLvl wE m hlt hle hm hdw heval
    dsimp only [leanTcInferPiImaxLoop]
    by_cases hgt : (0#64 : BitVec 64).ult i = true
    · rw [ite_eq_left hgt]
      have hiPos : 0 < i.toNat := BitVec.ult_iff_toNat_lt.mp hgt
      have hi'Nat : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ i.toNat; omega))]; rfl
      have hltU : (i - 1#64).toNat < uPtrs.length := by omega
      have hltE : (i - 1#64).toNat < usE.length := by rw [← listRel_length hrelU]; exact hltU
      refine frame_ex_rd64 (sep_reassoc_r hm) (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.1)
        fun pool => u64VecMem_rd64 hm hltU ?_
      have hdUi : den.level uPtrs[(i - 1#64).toNat] usE[(i - 1#64).toNat] :=
        listRel_getElem hrelU hltU hltE
      ecallI hext hl.levelMkIMax_ok Δ lps k rt pool uPtrs[(i - 1#64).toNat] rLvl
        usE[(i - 1#64).toNat] wE m _ _ (sep_reassoc_r hm) hdUi hdw fun nxtRaw m1 hm1 hnxt => ?_
      refine framedAdoptExpr hl hext hm1 (fun ec m' hm' => hErr rLvl ec m' (sep_reassoc_l hm'))
        fun hnxt0 => ?_
      obtain ⟨wE', hdw', hev'⟩ := hnxt hnxt0
      ecallI hext hl.dec_ok Δ lps k rt rLvl m1 _ _ hm1 fun _ m2 hm2 => ?_
      have hdrop : usE.drop (i - 1#64).toNat = usE[(i - 1#64).toNat]'hltE :: usE.drop i.toNat := by
        have h1 := List.drop_eq_getElem_cons hltE
        rw [show (i - 1#64).toNat + 1 = i.toNat by omega] at h1; exact h1
      exact ih (i - 1#64) nxtRaw wE' m2 (by omega) (by omega) (sep_reassoc_l hm2) hdw' fun ρ => by
        rw [hev' ρ, hdrop, List.foldr_cons]; simp [LkLevel.eval, heval ρ]
    · rw [ite_eq_right hgt]
      have hi0 : i.toNat = 0 := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hgt))
        change ¬ (0 < i.toNat) at h; omega
      exact hDone rLvl wE m hm hdw (by simpa [hi0] using heval)

private theorem inferPiLoop_framed {env lkenv tc inv den Γext Γc}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ0 lps rt sh sn io e0E} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hrest : ∀ Δ' k' m' (F' : Mem 64 → Prop), (inv Δ' lps k' ⋆ F') m' →
      ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (inv Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ0 e0E r) → Q (ok, r, err, ()) m')
    (hE0Pi : ∃ nm d b bi, e0E = .forallE nm d b bi) :
    ∀ (n : Nat) (e fd fs fc ud usz uc : BitVec 64) (eE : LkExpr)
      (fvPtrs uPtrs : List (BitVec 64)) (bs : List PiB) (m : Mem 64),
      piDepth eE < n →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
      (inv Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ (u64VecMem ud usz uc uPtrs ⋆ F0)) m →
      den.expr e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel den.expr fvPtrs (piFvs bs) → ListRel den.level uPtrs (piUsE bs) →
      PiPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' T) →
      leanTcInferPiLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc ud usz uc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro e fd fs fc ud usz uc eE fvPtrs uPtrs bs m hlt Δcur hm hde hbvr hnd hfresh hrelF hrelU
      hpeel hpre
    dsimp only [leanTcInferPiLoop]
    have hClean : ∀ u1 s1 c1 up f1 sf1 cf1 fp Δ' res m',
        (inv Δ' lps k ⋆ u64VecMem f1 sf1 cf1 fp ⋆ (u64VecMem u1 s1 c1 up ⋆ F0)) m' →
        (res.1 = true → TcInferPost env lkenv lps den.expr Δ0 e0E res.2.1) →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
            (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))) m' :=
      fun u1 s1 c1 up f1 sf1 cf1 fp Δ' ⟨ok, v, err, ⟨⟩⟩ m' hm' hok => by
        ecallI hext hl.objVecFree_ok Δ' lps k rt u1 s1 c1 up m' _ _ (sep_swap_fv_uv hm')
          fun m1 hm1 => ?_
        ecallI hext hl.objVecFree_ok Δ' lps k rt f1 sf1 cf1 fp m1 F0 _ (sep_reassoc_l hm1)
          fun m2 hm2 => framedLctxRestore hl hext hrest hm2 fun m3 hm3 => hQ ok v err m3 hm3 hok
    have hndV : ((piBsV bs).map Prod.fst).Nodup := by
      simpa [piBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hrelFLen : fvPtrs.length = bs.length := by simpa [piFvs] using listRel_length hrelF
    have hrelULen : uPtrs.length = bs.length := by simpa [piUsE] using listRel_length hrelU
    ecallI hext hl.tag_ok Δcur lps k e m _ _ (sep_reassoc_r hm)
      fun tag m1 hm1 _ hT7 _ _ _ hpiT _ => ?_
    dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7 eE hde
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallI hext hl.ctorGet_ok Δcur lps k e 1#32 m1 _ _ hm1
        fun domP m2 hm2 _ _ _ _ _ _ _ hdomP _ _ _ _ _ _ _ _ => ?_
      have hdDomP : den.expr domP domE := hdomP rfl nm domE bodyE bi hde
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdDomP hrelF hfsLen
        fun dRaw m3 hm3 hdRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm3) (fun ec m' hm' =>
        hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (piFvs bs) true
      have hdD : den.expr dRaw dE := hdRaw hdRaw0
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hpreD : TcInferPre env lkenv lps Δcur io dE := fun hio => by
        obtain ⟨v', T, htrP, hvT⟩ := hpre hio
        cases htrP with | @forallE _ _ _ _ _ A' B' htrDom _ =>
        have hwf : env.CtxWF lps.length
            (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp (sep_reassoc_r hm3)
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using
            hl.inv_ctx_wf Δcur lps k m3a h3a
        obtain ⟨uA, _, hAT, _⟩ := hmC.forallE_inv hwf hvT
        have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
          (by simpa [piBsV] using hdomBvr) htrDom
        refine ⟨A', .sort uA,
          by simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h,
          by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT⟩
      refine cCall_intro (hInferCore (sep_reassoc_r hm3) hdD hpreD
        fun okDt dt errDt m4 hm4 hdt => ?_)
      dsimp only
      by_cases hok : okDt = false
      · rw [ite_eq_left hok]
        ecallI hext hl.dec_ok Δcur lps k rt dRaw m4 _ _ hm4 fun _ m5 hm5 =>
          hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, errDt, ()) m5
            (sep_reassoc_l hm5) fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨dtE, Achk, dt', w, hddt, _, htrDchk, htrDt, hADt, hdtW⟩ :=
          hdt (bool_ne_false hok)
        refine framedEnsureSort hl hext hEnsureSort hm4 ⟨dtE, hddt, htrDt⟩ hdtW
          (fun ec m5 hm5 => ?_) (fun s1 uE u' m5 hm5 hds1 hlu hdeq => ?_)
        · ecallI hext hl.dec_ok Δcur lps k rt dt m5 _ _ hm5 fun _ m6 hm6 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt dRaw m6 _ _ hm6 fun _ m7 hm7 =>
            hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m7 (sep_reassoc_l hm7)
              fun hc => by cases hc
        · have hAchkU : env.HasType lps.length Δcur.toVCtx Achk (.sort u') :=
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
              cases htrP with | forallE htrDom htrBody =>
              rename_i Apre Bpre
              have hwfC : env.CtxWF lps.length Δcur.toVCtx := by
                obtain ⟨m5a, _, _, _, h5a, _⟩ := sep_iff.mp hm5
                exact hl.inv_ctx_wf Δcur lps k m5a h5a
              have hwfA : env.CtxWF lps.length
                  (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) := by
                simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hwfC
              obtain ⟨_, vB, _, hBT⟩ := hmC.forallE_inv hwfA hvT
              have htrDpre : TrExprS env lkenv lps Δcur dE Apre := by
                have h := trExprS_instantiateRev_fvars hndV (fun p hp => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
                  (by simpa [piBsV] using hdomBvr) htrDom
                simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h
              have hEqA := hmC.tr_defeq hwfC hdD htrDchk htrDpre hAchkU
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
          ecallI hext hl.ctorGet_ok Δcur lps k s1 0#32 m5 _ _ hm5
            fun uP m6 hm6 huP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
          have hdU : den.level uP uE := huP rfl uE hds1
          ecallI hext hl.inc_ok Δcur lps k uP m6 _ _ hm6 fun m7 hm7 => ?_
          refine framedObjVecPush hl hext (sep_swap_fv_uv (sep_reassoc_l hm7))
            (fun ud' us' uc' m8 hm8 => ?_) (fun ud' uc' m8 hm8 => ?_)
          · refine framedFail hl hext (sep_reassoc_r hm8) fun ec m9 hm9 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt s1 m9 _ _ hm9 fun _ m10 hm10 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt dt m10 _ _ hm10 fun _ m11 hm11 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt dRaw m11 _ _ hm11 fun _ m12 hm12 =>
              hClean ud' us' uc' uPtrs fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m12
                (sep_swap_fv_uv (sep_reassoc_l hm12)) fun hc => by cases hc
          · have hm8' := sep_reassoc_r (sep_swap_fv_uv hm8)
            ecallI hext hl.ctorGet_ok Δcur lps k e 0#32 m8 _ _ hm8'
              fun bn m9 hm9 _ _ _ _ _ _ hbn _ _ _ _ _ _ _ _ _ => ?_
            ecallI hext hl.binderInfo_ok Δcur lps k e m9 _ _ hm9 fun biW m10 hm10 => ?_
            ecallI hext hl.mkCdeclFresh_ok Δcur lps k rt (hl.tcSt + 24#64) bn dRaw biW nm dE A' u'
              bodyE m10 _ _ hm10 (hbn rfl nm domE bodyE bi hde) hdD htrD hAU
              fun fvRaw m11 hfv0 hfvNe => ?_
            dsimp only [mAdoptExpr]
            by_cases h0 : fvRaw = 0#64
            · rw [ite_eq_left h0]
              refine framedFail hl hext (hfv0 h0) fun ec m12 hm12 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt s1 m12 _ _ hm12 fun _ m13 hm13 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt dt m13 _ _ hm13 fun _ m14 hm14 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt dRaw m14 _ _ hm14 fun _ m15 hm15 =>
                hClean ud' (usz + 1#64) uc' (uPtrs ++ [uP]) fd fs fc fvPtrs Δcur
                  (false, 0#64, ec, ()) m15 (sep_reassoc_l hm15) fun hc => by cases hc
            · rw [ite_eq_right h0]
              obtain ⟨fid, hm11', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
              let bs' : List PiB := bs ++ [(fid, nm, dE, bi, A', uE, u')]
              have hΔ' : Δcur.pushLam (some fid) A' =
                  ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ := by
                simp [Δcur, bs', piBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
              rw [hΔ'] at hm11'
              refine framedObjVecPush hl hext (sep_reassoc_l hm11') (fun fd' fs' fc' m12 hm12 => ?_)
                (fun fd' fc' m12 hm12 => ?_)
              · ecallI hext hl.dec_ok _ lps k rt 1#64 m12 _ _ (sep_reassoc_r hm12) fun _ m13 hm13 =>
                  framedFail hl hext hm13 fun ec m14 hm14 => ?_
                ecallI hext hl.dec_ok _ lps k rt s1 m14 _ _ hm14 fun _ m15 hm15 => ?_
                ecallI hext hl.dec_ok _ lps k rt dt m15 _ _ hm15 fun _ m16 hm16 => ?_
                ecallI hext hl.dec_ok _ lps k rt dRaw m16 _ _ hm16 fun _ m17 hm17 =>
                  hClean ud' (usz + 1#64) uc' (uPtrs ++ [uP]) fd' fs' fc' fvPtrs _
                    (false, 0#64, ec, ()) m17 (sep_reassoc_l hm17) fun hc => by cases hc
              · ecallI hext hl.dec_ok _ lps k rt 1#64 m12 _ _ (sep_reassoc_r hm12)
                  fun _ m13 hm13 => ?_
                ecallI hext hl.ctorGet_ok _ lps k e 2#32 m13 _ _ hm13
                  fun eb m14 hm14 _ _ _ _ _ _ _ _ heb _ _ _ _ _ _ _ => ?_
                ecallI hext hl.dec_ok _ lps k rt s1 m14 _ _ hm14 fun _ m15 hm15 => ?_
                ecallI hext hl.dec_ok _ lps k rt dt m15 _ _ hm15 fun _ m16 hm16 => ?_
                ecallI hext hl.dec_ok _ lps k rt dRaw m16 _ _ hm16 fun _ m17 hm17 => ?_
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
                  · rw [List.mem_singleton.mp h2]; exact hfrNew
                have hrelF' : ListRel den.expr (fvPtrs ++ [fvRaw]) (piFvs bs') := by
                  simp only [bs', piFvs, List.map_append, List.map_singleton]
                  exact listRel_append hrelF (.cons hdfv .nil)
                have hrelU' : ListRel den.level (uPtrs ++ [uP]) (piUsE bs') := by
                  simp only [bs', piUsE, List.map_append, List.map_singleton]
                  exact listRel_append hrelU (.cons hdU .nil)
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
                exact ih eb fd' (fs + 1#64) fc' ud' (usz + 1#64) uc' bodyE
                  (fvPtrs ++ [fvRaw]) (uPtrs ++ [uP]) bs' m17
                  (by simp [piDepth] at hlt; omega) (sep_reassoc_l hm17)
                  (heb rfl nm domE bodyE bi hde) (by simpa [bs'] using hbodyBvr) hnd' hfr'
                  hrelF' hrelU' hpeel' hpre'
    · rw [ite_eq_right ht7]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := piPeel_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hpi⟩ := hE0Pi; rw [hpi] at hEq; subst hEq
        exact ht7 (hpiT nm d b bi hde)
      refine framedInstRev0 hl hext (sep_reassoc_l hm1) hde hrelF hfsLen fun bRaw m2 hm2 hbRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm2) (fun ec m' hm' =>
        hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun hbRaw0 => ?_
      let bE := eE.instantiatePure 0 (piFvs bs) true
      have hdB : den.expr bRaw bE := hbRaw hbRaw0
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
      refine cCall_intro (hInferCore (sep_reassoc_r hm2) hdB hpreB
        fun okBt bt errBt m3 hm3 hbt => ?_)
      dsimp only
      by_cases hok : okBt = false
      · rw [ite_eq_left hok]
        ecallI hext hl.dec_ok Δcur lps k rt bRaw m3 _ _ hm3 fun _ m4 hm4 =>
          hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, errBt, ()) m4
            (sep_reassoc_l hm4) fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨btE, e', bt', w, hdbt, _, htrB, htrBt, he'Bt, hbtW⟩ :=
          hbt (bool_ne_false hok)
        refine framedEnsureSort hl hext hEnsureSort hm3 ⟨btE, hdbt, htrBt⟩ hbtW
          (fun ec m4 hm4 => ?_) (fun s uBodyE uBody' m4 hm4 hds hluB hdeq => ?_)
        · ecallI hext hl.dec_ok Δcur lps k rt bt m4 _ _ hm4 fun _ m5 hm5 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt bRaw m5 _ _ hm5 fun _ m6 hm6 =>
            hClean ud usz uc uPtrs fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m6 (sep_reassoc_l hm6)
              fun hc => by cases hc
        · ecallI hext hl.ctorGet_ok Δcur lps k s 0#32 m4 _ _ hm4
            fun sl m5 hm5 hsl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
          ecallI hext hl.inc_ok Δcur lps k sl m5 _ _ hm5 fun m6 hm6 => ?_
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
          have hm6Sw := sep_swap_fv_uv (sep_reassoc_l hm6)
          have hCleanSw : ∀ rl res m',
              (inv Δcur lps k ⋆ u64VecMem ud usz uc uPtrs ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m' →
              (res.1 = true → TcInferPost env lkenv lps den.expr Δ0 e0E res.2.1) →
              cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt bRaw
                (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))))))) m' :=
            fun rl res m' hm' hok => by
              ecallI hext hl.dec_ok Δcur lps k rt rl m' _ _ (sep_reassoc_r hm') fun _ m7 hm7 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt s m7 _ _ hm7 fun _ m8 hm8 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt bt m8 _ _ hm8 fun _ m9 hm9 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt bRaw m9 _ _ hm9 fun _ m10 hm10 => ?_
              ecallI hext hl.objVecFree_ok Δcur lps k rt ud usz uc uPtrs m10 _ _
                (sep_reassoc_l hm10) fun m11 hm11 => ?_
              ecallI hext hl.objVecFree_ok Δcur lps k rt fd fs fc fvPtrs m11 F0 _
                (sep_reassoc_l hm11) fun m12 hm12 =>
                framedLctxRestore hl hext hrest hm12 fun m13 hm13 =>
                  hQ res.1 res.2.1 res.2.2.1 m13 hm13 hok
          have hfsEqU : fs.toNat = uPtrs.length := by omega
          have hdropEmpty : (piUsE bs).drop fs.toNat = [] := by
            rw [List.drop_eq_nil_iff]; simp [piUsE]; omega
          refine ⟨fs.toNat + 1, inferPiImaxLoop_framed hl hext hrelU
            (fun rl ec m' hm' => hCleanSw rl (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
            (fun rLvl wE m7 hm7 hdw heval => ?_)
            (fs.toNat + 1) fs sl uBodyE m6 (Nat.lt_succ_self _) (by omega) hm6Sw
            (hsl rfl uBodyE hds) (fun _ => by rw [hdropEmpty]; rfl)⟩
          ecallI hext hl.mkSort_ok Δcur lps k rt rLvl wE m7 _ _ (sep_reassoc_r hm7) hdw
            fun resRaw m8 hm8 hres => ?_
          refine framedAdoptExpr hl hext hm8
            (fun ec m' hm' => hCleanSw 1#64 (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
              fun hc => by cases hc) fun hres0 => ?_
          have hpost : TcInferPost env lkenv lps den.expr Δ0 e0E resRaw := by
            cases hcons : bs with
            | nil => exact absurd hcons hbsNe
            | cons x tl =>
              obtain ⟨b0, b0', he0, hd0, htrB0, hlu0, hluT, hD0T, hb0T⟩ := hhd x tl hcons
              have hdSortEq : den.expr resRaw (.sort ((piUsE bs).foldr LkLevel.imax uBodyE)) := by
                obtain ⟨m8a, _, _, _, h8a, _⟩ := sep_iff.mp hm8
                exact hl.den_levelEquiv Δcur lps k m8a resRaw _ _ h8a (hres hres0)
                  (.sort (Or.inr ⟨heval, _, hluAll⟩))
              refine ⟨.sort ((piUsE bs).foldr LkLevel.imax uBodyE), e0',
                .sort ((piUsV bs).foldr VLevel.imax uBody'),
                .succ ((piUsV bs).foldr VLevel.imax uBody'), hdSortEq, ?_, htr0, .sort hluAll,
                h0T, VEnv.HasType.sort (lkLevelToVLevel_wf hluAll)⟩
              rw [he0, hcons]
              exact .forallE hd0 htrB0 hlu0 hluT hD0T hb0T
          exact hCleanSw 1#64 (true, resRaw, 0#32, ()) m8 (sep_reassoc_l hm8) fun _ => hpost

public section

/-- **Framed Proof #5 (`infer_pi_realizes`)**: walks `leanTcInferPiSpec`, `leanTcInferPiLoop`,
and `leanTcInferPiImaxLoop` end-to-end! -/
theorem infer_pi_framed_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e0 io nm dom body bi m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e0 (.forallE nm dom body bi))
    (hbvr : (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.forallE nm dom body bi))
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferPiSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sh sn m1 hm1 hrest => ?_
  have hm1' : (inv ⟨vLCtxOfBinders (piBsV []) ++ Δ.entries⟩ lps k ⋆
      u64VecMem 0#64 0#64 0#64 [] ⋆ (u64VecMem 0#64 0#64 0#64 [] ⋆ F)) m1 := by
    have t1 := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F] at t1
    have t2 := u64VecMem_empty_intro t1
    rw [sep_assoc, sep_comm (u64VecMem 0#64 0#64 0#64 [] ⋆ F), ← sep_assoc] at t2
    simpa [piBsV, vLCtxOfBinders] using t2
  exact ⟨piDepth (.forallE nm dom body bi) + 1,
    inferPiLoop_framed hmC hl hext hrest hInferCore hEnsureSort hQ ⟨nm, dom, body, bi, rfl⟩
      (piDepth (.forallE nm dom body bi) + 1) e0 0#64 0#64 0#64 0#64 0#64 0#64
      (.forallE nm dom body bi) [] [] [] m1 (Nat.lt_succ_self _) hm1' hde (by omega) .nil
      (fun _ h => by cases h) .nil .nil .nil
      (fun hio => by simpa [VLCtx.toVCtx, piBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ### 6D. `infer_let` (`leanTcInferLetSpec` + `leanTcInferLetLoop`) -/

private abbrev LetB := LkName × LkName × LkExpr × LkExpr × VExpr × VExpr
private def letBsV (bs : List LetB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlet x.2.2.2.2.1 x.2.2.2.2.2)
private def letFvs (bs : List LetB) : List LkExpr := bs.map fun x => .fvar x.1
private def letDepth : LkExpr → Nat
  | .letE _ _ _ b _ => letDepth b + 1
  | _ => 0

private theorem letBsV_toVCtx (bs : List LetB) (Δ0 : VLCtx) :
    vLCtxToVCtx (vLCtxOfBinders (letBsV bs) ++ Δ0.entries) = Δ0.toVCtx := by
  rw [vLCtxToVCtx_append, VLCtx.toVCtx]
  suffices h : vLCtxToVCtx (vLCtxOfBinders (letBsV bs)) = [] by rw [h, List.nil_append]
  unfold vLCtxOfBinders letBsV; rw [← List.map_reverse, List.map_map]
  generalize bs.reverse = bsR
  induction bsR with
  | nil => rfl
  | cons _ _ ih => exact ih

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
    TrExprS env lkenv lps Δ0 (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)) r1' := by
  let fvs := letFvs bs; let bsV := letBsV bs
  have hndV : (bsV.map Prod.fst).Nodup := by
    simpa [bsV, letBsV, List.map_map, Function.comp_def] using hnd
  have htrAbs0 : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
      (r1E.abstractPure 0 fvs) r1' := by
    have h := trExprS_abstract_fvars hndV hr1Bvr htrR1
    simpa [bsV, letBsV, fvs, letFvs, List.map_map, Function.comp_def] using h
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
  simpa [Nat.sub_self, List.take_zero, List.drop_zero, letBsV, vLCtxAnonOfBinders] using
    hwalk bs.length (Nat.le_refl _)

private theorem inferLetLoop_framed {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ0 lps rt sh sn io e0E} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hrest : ∀ Δ' k' m' (F' : Mem 64 → Prop), (inv Δ' lps k' ⋆ F') m' →
      ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (inv Δ0 lps k' ⋆ F') m'')
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hIsDefEq : TcIsDefEqHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ0 lps k ⋆ F0) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ0 e0E r) → Q (ok, r, err, ()) m')
    (hE0Let : ∃ nm ty val b nd, e0E = .letE nm ty val b nd) :
    ∀ (n : Nat) (e fd fs fc : BitVec 64) (eE : LkExpr) (fvPtrs : List (BitVec 64))
      (bs : List LetB) (m : Mem 64),
      letDepth eE < n →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (letBsV bs) ++ Δ0.entries⟩
      (inv Δcur lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F0) m →
      den.expr e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel den.expr fvPtrs (letFvs bs) → LetPeel env lkenv lps Δ0 e0E bs eE →
      (io = true → ∃ e' T,
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ eE e' ∧
        env.HasType lps.length Δ0.toVCtx e' T) →
      leanTcInferLetLoop Γc rt tc hl.tcSt sh sn io Q n e fd fs fc m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro e fd fs fc eE fvPtrs bs m hlt Δcur hm hde hbvr hnd hfresh hrel hpeel hpre
    dsimp only [leanTcInferLetLoop]
    have hClean : ∀ d s c ps' Δ' res m', (inv Δ' lps k ⋆ u64VecMem d s c ps' ⋆ F0) m' →
        (res.1 = true → TcInferPost env lkenv lps den.expr Δ0 e0E res.2.1) →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m' :=
      fun d s c ps' Δ' ⟨ok, v, err, ⟨⟩⟩ m' hm' hok => by
        ecallI hext hl.objVecFree_ok Δ' lps k rt d s c ps' m' F0 _ hm' fun m1 hm1 =>
          framedLctxRestore hl hext hrest hm1 fun m2 hm2 => hQ ok v err m2 hm2 hok
    have hndV : ((letBsV bs).map Prod.fst).Nodup := by
      simpa [letBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    have hrelLen : fvPtrs.length = bs.length := by simpa [letFvs] using listRel_length hrel
    have hctxEq : Δcur.toVCtx = Δ0.toVCtx := letBsV_toVCtx bs Δ0
    ecallI hext hl.tag_ok Δcur lps k e m _ _ (sep_reassoc_r hm)
      fun tag m1 hm1 _ _ hT8 _ _ _ hletT => ?_
    dsimp only
    by_cases ht8 : tag = 8#32
    · rw [ite_eq_left ht8]
      obtain ⟨nm, tyE, valE, bodyE, nd, rfl⟩ := hT8 ht8 eE hde
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have htyBvr : tyE.structLooseBVarRange ≤ bs.length := hbvr.1.1
      have hvalBvr : valE.structLooseBVarRange ≤ bs.length := hbvr.1.2
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrT : ∀ p ∈ bs, lkExprNoFVar p.1 tyE := fun p hp => (hfresh p hp).1
      have hfrV : ∀ p ∈ bs, lkExprNoFVar p.1 valE := fun p hp => (hfresh p hp).2.1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2.2
      ecallI hext hl.ctorGet_ok Δcur lps k e 1#32 m1 _ _ hm1
        fun lTy m2 hm2 _ _ _ _ _ _ _ _ _ _ htyP _ _ _ _ _ => ?_
      have hdLTy : den.expr lTy tyE := htyP rfl nm tyE valE bodyE nd hde
      refine framedInstRev0 hl hext (sep_reassoc_l hm2) hdLTy hrel hfsLen
        fun tyRaw m3 hm3 htyRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm3) (fun ec m' hm' =>
        hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun htyRaw0 => ?_
      let tE := tyE.instantiatePure 0 (letFvs bs) true
      have hdT : den.expr tyRaw tE := htyRaw htyRaw0
      have htBvr : tE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := tyE) (off := 0)
          (by simpa using htyBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      ecallI hext hl.ctorGet_ok Δcur lps k e 2#32 m3 _ _ (sep_reassoc_r hm3)
        fun lVal m4 hm4 _ _ _ _ _ _ _ _ _ _ _ hvalP _ _ _ _ => ?_
      have hdLVal : den.expr lVal valE := hvalP rfl nm tyE valE bodyE nd hde
      refine framedInstRev0 hl hext (sep_reassoc_l hm4) hdLVal hrel hfsLen
        fun valRaw m5 hm5 hvalRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm5) (fun ec m' hm' => by
        ecallI hext hl.dec_ok Δcur lps k rt tyRaw m' _ _ hm' fun _ m'' hm'' =>
          hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m'' (sep_reassoc_l hm'')
            fun hc => by cases hc) fun hvalRaw0 => ?_
      let vE := valE.instantiatePure 0 (letFvs bs) true
      have hdV : den.expr valRaw vE := hvalRaw hvalRaw0
      have hvBvr : vE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := valE) (off := 0) (by simpa using hvalBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
          simp [letFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hafterChk : ∀ ty' val' uTy m6,
          (inv Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m6 →
          TrExprS env lkenv lps Δcur tE ty' → TrExprS env lkenv lps Δcur vE val' →
          env.HasType lps.length Δcur.toVCtx ty' (.sort uTy) →
          env.HasType lps.length Δcur.toVCtx val' ty' →
          (io = true → ∃ body' T',
            TrExprS env lkenv lps
              ⟨(none, .vlet ty' val') :: vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩ bodyE body' ∧
            env.HasType lps.length Δ0.toVCtx body' T') →
          cGet Γc e 0#32 (fun ln =>
          cCall1 Γc "lk_lctx_mk_ldecl_fresh" inferT6 i64
            (rt, tc + 8#64, hl.tcSt + 24#64, ln, tyRaw, valRaw, ()) (fun fvRaw =>
              mAdoptExpr Γc tc fvRaw
                (fun ec => cDec Γc rt valRaw (cDec Γc rt tyRaw
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')))))
                (fun fv => inferObjVecPush Γc rt fd fs fc fv
                  (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt valRaw (cDec Γc rt tyRaw
                      (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                        (inferLctxRestore Γc rt tc sh sn
                          (fun m'' => Q (false, 0#64, ec, ()) m'')))))))
                  (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 3#32 (fun eb =>
                    cDec Γc rt valRaw (cDec Γc rt tyRaw
                      (leanTcInferLetLoop Γc rt tc hl.tcSt sh sn io Q n eb d' s' c')))))))) m6 :=
        fun ty' val' uTy m6 hm6 htrT htrV htyT hvalT hbodyPre => by
        have htOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩
            tyE ty' := by
          have habs := trExprS_abstract_fvars hndV htBvr htrT
          have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := tyE) (off := 0)
            (by simpa using htyBvr) (fun id hid => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrT p hp)
          have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
            simp [letBsV, letFvs, List.map_map, Function.comp_def]
          have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
            simp [letFvs, List.map_map, Function.comp_def]
          rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
        have hvOrig : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries⟩
            valE val' := by
          have habs := trExprS_abstract_fvars hndV hvBvr htrV
          have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := valE) (off := 0)
            (by simpa using hvalBvr) (fun id hid => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrV p hp)
          have hf1 : (letBsV bs).map (fun p => LkExpr.fvar p.1) = letFvs bs := by
            simp [letBsV, letFvs, List.map_map, Function.comp_def]
          have hf2 : (bs.map Prod.fst).map LkExpr.fvar = letFvs bs := by
            simp [letFvs, List.map_map, Function.comp_def]
          rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
        ecallI hext hl.ctorGet_ok Δcur lps k e 0#32 m6 _ _ hm6
          fun ln m7 hm7 _ _ _ _ _ _ _ _ _ hln _ _ _ _ _ _ => ?_
        ecallI hext hl.mkLdeclFresh_ok Δcur lps k rt (hl.tcSt + 24#64) ln tyRaw valRaw nm tE vE
          ty' val' uTy bodyE m7 _ _ hm7 (hln rfl nm tyE valE bodyE nd hde) hdT hdV htrT htrV htyT
          hvalT fun fvRaw m8 hfv0 hfvNe => ?_
        dsimp only [mAdoptExpr]
        by_cases h0 : fvRaw = 0#64
        · rw [ite_eq_left h0]
          refine framedFail hl hext (hfv0 h0) fun ec m9 hm9 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt valRaw m9 _ _ hm9 fun _ m10 hm10 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt tyRaw m10 _ _ hm10 fun _ m11 hm11 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m11 (sep_reassoc_l hm11)
              fun hc => by cases hc
        · rw [ite_eq_right h0]
          obtain ⟨fid, hm8', hdfv, hfrNew, hnotIn⟩ := hfvNe h0
          let bs' : List LetB := bs ++ [(fid, nm, tE, vE, ty', val')]
          have hΔ' : Δcur.pushLet (some fid) ty' val' =
              ⟨vLCtxOfBinders (letBsV bs') ++ Δ0.entries⟩ := by
            simp [Δcur, bs', letBsV, vLCtxOfBinders, VLCtx.pushLet, List.reverse_append]
          rw [hΔ'] at hm8'
          refine framedObjVecPush hl hext (sep_reassoc_l hm8') (fun d' s' c' m9 hm9 => ?_)
            (fun d' c' m9 hm9 => ?_)
          · ecallI hext hl.dec_ok _ lps k rt 1#64 m9 _ _ (sep_reassoc_r hm9) fun _ m10 hm10 =>
              framedFail hl hext hm10 fun ec m11 hm11 => ?_
            ecallI hext hl.dec_ok _ lps k rt valRaw m11 _ _ hm11 fun _ m12 hm12 => ?_
            ecallI hext hl.dec_ok _ lps k rt tyRaw m12 _ _ hm12 fun _ m13 hm13 =>
              hClean d' s' c' fvPtrs _ (false, 0#64, ec, ()) m13 (sep_reassoc_l hm13)
                fun hc => by cases hc
          · ecallI hext hl.dec_ok _ lps k rt 1#64 m9 _ _ (sep_reassoc_r hm9) fun _ m10 hm10 => ?_
            ecallI hext hl.ctorGet_ok _ lps k e 3#32 m10 _ _ hm10
              fun eb m11 hm11 _ _ _ _ _ _ _ _ _ _ _ _ heb _ _ _ => ?_
            ecallI hext hl.dec_ok _ lps k rt valRaw m11 _ _ hm11 fun _ m12 hm12 => ?_
            ecallI hext hl.dec_ok _ lps k rt tyRaw m12 _ _ hm12 fun _ m13 hm13 => ?_
            have hnotBs : ∀ p ∈ bs, p.1 ≠ fid := fun p hp heq =>
              hnotIn (some p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2) (List.mem_append_left _ <|
                List.mem_map.mpr ⟨(p.1, .vlet p.2.2.2.2.1 p.2.2.2.2.2), List.mem_reverse.mpr <|
                  List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩) (congrArg some heq)
            have hnd' : (bs'.map Prod.fst).Nodup := by
              simp only [bs', List.map_append, List.map_singleton]
              exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                rw [List.mem_singleton.mp hy] at hxy; exact hnotBs p hp hxy⟩
            have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp => by
              rcases List.mem_append.mp hp with h1 | h2
              · exact hfrB p h1
              · rw [List.mem_singleton.mp h2]; exact hfrNew
            have hrel' : ListRel den.expr (fvPtrs ++ [fvRaw]) (letFvs bs') := by
              simp only [bs', letFvs, List.map_append, List.map_singleton]
              exact listRel_append hrel (.cons hdfv .nil)
            have hpeel' : LetPeel env lkenv lps Δ0 e0E bs' bodyE :=
              .snoc hpeel htBvr hvBvr htOrig hvOrig htrT htrV (hctxEq ▸ htyT) (hctxEq ▸ hvalT)
            have hpre' : io = true → ∃ e' T,
                TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries⟩ bodyE e' ∧
                env.HasType lps.length Δ0.toVCtx e' T := fun hio => by
              have hA' : vLCtxAnonOfBinders (letBsV bs') ++ Δ0.entries =
                  (none, .vlet ty' val') :: (vLCtxAnonOfBinders (letBsV bs) ++ Δ0.entries) := by
                simp [bs', letBsV, vLCtxAnonOfBinders, List.reverse_append]
              rw [hA']; exact hbodyPre hio
            exact ih eb d' (fs + 1#64) c' bodyE (fvPtrs ++ [fvRaw]) bs' m13
              (by simp [letDepth] at hlt; omega) (sep_reassoc_l hm13)
              (heb rfl nm tyE valE bodyE nd hde) (by simpa [bs'] using hbodyBvr)
              hnd' hfr' hrel' hpeel' hpre'
      cases io
      · simp only [↓reduceIte]
        refine cCall_intro (hInferCore (sep_reassoc_r hm5) hdT (fun hc => by cases hc)
          fun okTt tt errTt m6 hm6 htt => ?_)
        dsimp only
        by_cases hok : okTt = false
        · rw [ite_eq_left hok]
          ecallI hext hl.dec_ok Δcur lps k rt valRaw m6 _ _ hm6 fun _ m7 hm7 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt tyRaw m7 _ _ hm7 fun _ m8 hm8 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, errTt, ()) m8 (sep_reassoc_l hm8)
              fun hc => by cases hc
        · rw [ite_eq_right hok]
          obtain ⟨ttE, ty', tt', wT, hdtt, _, htrT, htrTt, htyTt, httW⟩ :=
            htt (bool_ne_false hok)
          refine framedEnsureSort hl hext hEnsureSort hm6 ⟨ttE, hdtt, htrTt⟩ httW
            (fun ec m7 hm7 => ?_) (fun ts uE uTy m7 hm7 _ _ hdeqT => ?_)
          · ecallI hext hl.dec_ok Δcur lps k rt tt m7 _ _ hm7 fun _ m8 hm8 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt valRaw m8 _ _ hm8 fun _ m9 hm9 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt tyRaw m9 _ _ hm9 fun _ m10 hm10 =>
              hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m10 (sep_reassoc_l hm10)
                fun hc => by cases hc
          · have htyU : env.HasType lps.length Δcur.toVCtx ty' (.sort uTy) :=
              VEnv.HasType.defeq hdeqT htyTt
            refine cCall_intro (hInferCore hm7 hdV (fun hc => by cases hc)
              fun okVt vt errVt m8 hm8 hvt => ?_)
            dsimp only
            by_cases hokV : okVt = false
            · rw [ite_eq_left hokV]
              ecallI hext hl.dec_ok Δcur lps k rt ts m8 _ _ hm8 fun _ m9 hm9 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt tt m9 _ _ hm9 fun _ m10 hm10 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt valRaw m10 _ _ hm10 fun _ m11 hm11 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt tyRaw m11 _ _ hm11 fun _ m12 hm12 =>
                hClean fd fs fc fvPtrs Δcur (false, 0#64, errVt, ()) m12 (sep_reassoc_l hm12)
                  fun hc => by cases hc
            · rw [ite_eq_right hokV]
              obtain ⟨vtE, val', vt', wV, hdvt, _, htrV, htrVt, hvalVt, hvtW⟩ :=
                hvt (bool_ne_false hokV)
              have hDec5 : ∀ ec m9, (inv Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m9 →
                  cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt valRaw (cDec Γc rt tyRaw
                    (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                      (inferLctxRestore Γc rt tc sh sn
                        (fun m'' => Q (false, 0#64, ec, ()) m''))))))) m9 := fun ec m9 hm9 => by
                ecallI hext hl.dec_ok Δcur lps k rt vt m9 _ _ hm9 fun _ m10 hm10 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt ts m10 _ _ hm10 fun _ m11 hm11 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt tt m11 _ _ hm11 fun _ m12 hm12 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt valRaw m12 _ _ hm12 fun _ m13 hm13 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt tyRaw m13 _ _ hm13 fun _ m14 hm14 =>
                  hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m14 (sep_reassoc_l hm14)
                    fun hc => by cases hc
              refine framedIsDefEq hl hext hIsDefEq hm8 ⟨vtE, hdvt, htrVt⟩ ⟨tE, hdT, htrT⟩
                hvtW ⟨.sort uTy, htyU⟩ hDec5 fun eq m9 hm9 heq => ?_
              by_cases heqF : eq = false
              · rw [ite_eq_left heqF]
                ecallI hext hl.ctorGet_ok Δcur lps k e 0#32 m9 _ _ hm9
                  fun ln m10 hm10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    framedFail hl hext hm10 hDec5
              · rw [ite_eq_right heqF]
                have hvalTy : env.HasType lps.length Δcur.toVCtx val' ty' :=
                  VEnv.HasType.defeq (heq (bool_ne_false heqF)) hvalVt
                ecallI hext hl.dec_ok Δcur lps k rt vt m9 _ _ hm9 fun _ m10 hm10 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt ts m10 _ _ hm10 fun _ m11 hm11 => ?_
                ecallI hext hl.dec_ok Δcur lps k rt tt m11 _ _ hm11 fun _ m12 hm12 =>
                  hafterChk ty' val' uTy m12 hm12 htrT htrV htyU hvalTy fun hc => by cases hc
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
        exact hafterChk ty' val' uTy m5 (sep_reassoc_r hm5) htrT htrV htyTc hvalTc
          fun _ => ⟨e', T, htrBody, he'T⟩
    · rw [ite_eq_right ht8]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := letPeel_nil_eq hpeel
        obtain ⟨nm, ty, v, b, nd, hlet⟩ := hE0Let; rw [hlet] at hEq; subst hEq
        exact ht8 (hletT nm ty v b nd hde)
      refine framedInstRev0 hl hext (sep_reassoc_l hm1) hde hrel hfsLen fun bRaw m2 hm2 hbRaw => ?_
      refine framedAdoptExpr hl hext (sep_reassoc_r hm2) (fun ec m' hm' =>
        hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m' (sep_reassoc_l hm')
          fun hc => by cases hc) fun hbRaw0 => ?_
      let bE := eE.instantiatePure 0 (letFvs bs) true
      have hdB : den.expr bRaw bE := hbRaw hbRaw0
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
      refine cCall_intro (hInferCore (sep_reassoc_r hm2) hdB hpreB
        fun okR0 r0 errR0 m3 hm3 hr0 => ?_)
      dsimp only
      by_cases hok : okR0 = false
      · rw [ite_eq_left hok]
        ecallI hext hl.dec_ok Δcur lps k rt bRaw m3 _ _ hm3 fun _ m4 hm4 =>
          hClean fd fs fc fvPtrs Δcur (false, 0#64, errR0, ()) m4 (sep_reassoc_l hm4)
            fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨r0E, e', r0', uR, hdr0, _, htrB, htrR0, he'R0, hr0U⟩ :=
          hr0 (bool_ne_false hok)
        ecallI hext hl.cheapBeta_ok Δcur lps k rt r0 r0E r0' uR m3 _ _ hm3 hdr0 htrR0 hr0U
          fun r1Raw m4 hm4 hr1 => ?_
        refine framedAdoptExpr hl hext hm4 (fun ec m5 hm5 => ?_) fun hr10 => ?_
        · ecallI hext hl.dec_ok Δcur lps k rt r0 m5 _ _ hm5 fun _ m6 hm6 => ?_
          ecallI hext hl.dec_ok Δcur lps k rt bRaw m6 _ _ hm6 fun _ m7 hm7 =>
            hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m7 (sep_reassoc_l hm7)
              fun hc => by cases hc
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
          have htrRes := mkPiLetPure_sound bs hnd hr1Bvr htrR1 (letPeel_decls hpeel)
          dsimp only [inferLctxMkPi]
          ecallI hext hl.mkPiLet_ok Δ0 lps k rt fd fs fc fvPtrs r1Raw r1E bs m4 F0 _
            (sep_reassoc_l hm4) hdr1 hrel fun res m5 hm5 hres => ?_
          dsimp only
          by_cases hres0 : res = 0#64
          · rw [ite_eq_left hres0]
            ecallI hext hl.validateFvars_ok Δcur lps k fs fd m5 _ _ (sep_reassoc_r hm5)
              fun okV m6 hm6 => ?_
            dsimp only
            have hErrClean : ∀ ec m7, (inv Δcur lps k ⋆ (u64VecMem fd fs fc fvPtrs ⋆ F0)) m7 →
                cDec Γc rt r1Raw (cDec Γc rt r0 (cDec Γc rt bRaw
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn
                      (fun m'' => Q (false, 0#64, ec, ()) m''))))) m7 := fun ec m7 hm7 => by
              ecallI hext hl.dec_ok Δcur lps k rt r1Raw m7 _ _ hm7 fun _ m8 hm8 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt r0 m8 _ _ hm8 fun _ m9 hm9 => ?_
              ecallI hext hl.dec_ok Δcur lps k rt bRaw m9 _ _ hm9 fun _ m10 hm10 =>
                hClean fd fs fc fvPtrs Δcur (false, 0#64, ec, ()) m10 (sep_reassoc_l hm10)
                  fun hc => by cases hc
            by_cases hokV : okV = 0#32
            · rw [ite_eq_left hokV]; exact framedFail hl hext hm6 hErrClean
            · rw [ite_eq_right hokV]; exact framedFail hl hext hm6 hErrClean
          · rw [ite_eq_right hres0]
            have hpost : TcInferPost env lkenv lps den.expr Δ0 e0E res := by
              cases hcons : bs with
              | nil => exact absurd hcons hbsNe
              | cons x tl =>
                obtain ⟨b0, nd0, u0, he0, hd0, hv0, hD0T, hV0T, htrB0⟩ := hhd x tl hcons
                refine ⟨_, e', r1', uR, hres hres0, ?_, htr0, htrRes, he'R1, hr1U⟩
                rw [he0]; exact .letE hd0 hv0 hD0T hV0T htrB0 htrRes he'R1
            ecallI hext hl.dec_ok Δcur lps k rt r1Raw m5 _ _ (sep_reassoc_r hm5) fun _ m6 hm6 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt r0 m6 _ _ hm6 fun _ m7 hm7 => ?_
            ecallI hext hl.dec_ok Δcur lps k rt bRaw m7 _ _ hm7 fun _ m8 hm8 =>
              hClean fd fs fc fvPtrs Δcur (true, res, 0#32, ()) m8 (sep_reassoc_l hm8)
                fun _ => hpost

public section

/-- **Framed Proof #7 (`infer_let_realizes`)**: walks `leanTcInferLetSpec` +
`leanTcInferLetLoop` end-to-end! -/
theorem infer_let_framed_of_lower {env lkenv tc inv den Γext}
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e0 io nm ty val body nd m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e0 (.letE nm ty val body nd))
    (hbvr : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.letE nm ty val body nd))
    (hInferCore : TcInferCoreHypF env lkenv tc inv den Γc k lps rt)
    (hEnsureSort : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hIsDefEq : TcIsDefEqHypF env lkenv tc inv den Γc k lps)
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferLetSpec]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).1) <|
    framedLctxSave hl hext hm fun sh sn m1 hm1 hrest => ?_
  have hm1' : (inv ⟨vLCtxOfBinders (letBsV []) ++ Δ.entries⟩ lps k ⋆
      u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
    have t := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F, ← sep_assoc] at t; simpa [letBsV, vLCtxOfBinders] using t
  exact ⟨letDepth (.letE nm ty val body nd) + 1,
    inferLetLoop_framed hl hext hrest hInferCore hEnsureSort hIsDefEq hQ
      ⟨nm, ty, val, body, nd, rfl⟩
      (letDepth (.letE nm ty val body nd) + 1) e0 0#64 0#64 0#64 (.letE nm ty val body nd) [] [] m1
      (Nat.lt_succ_self _) hm1' hde (by omega) .nil (fun _ h => by cases h) .nil .nil
      (fun hio => by simpa [letBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_lambda_framed_of_lower
#assert_std3 infer_pi_framed_of_lower
#assert_std3 infer_let_framed_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
