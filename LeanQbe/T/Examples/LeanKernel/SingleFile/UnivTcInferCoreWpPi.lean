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
# `TcLowerDeepInv` Hardened `infer_pi` Proof (`SingleFile/UnivTcInferCoreWpPi`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) heap-indexed separation-logic framed proof of
`leanTcInferPiSpec`, `leanTcInferPiLoop`, and `leanTcInferPiImaxLoop` with exact
`LkWorklistDropOomSafe` RC ownership (`OwnedStateRetH`/`ConsumeToOwnedH`/`LctxPushOwnedH`),
byte-capacity `capB`-tracked `u64VecMem`, `CtorGetValid`, and closed `structLooseBVarRange = 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpPi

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
    throwError "SingleFile.UnivTcInferCoreWpPi leaked arch imports: {arch.toList}"

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem sep_swap_fv_uv {P A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ (B ⋆ Q)) m) : (P ⋆ B ⋆ (A ⋆ Q)) m := by
  rw [← sep_assoc (P ⋆ A), sep_assoc P A B, sep_comm A B, ← sep_assoc P B A,
    sep_assoc (P ⋆ B)] at h; exact h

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

private theorem listRel_denLevel_mono_on {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, (∀ p ∈ ps, S p) →
      ListRel (den.level H) ps us → ListRel (den.level H') ps us
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (hl.denLevel_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_denLevel_mono_on hl hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

private theorem listRel_denExpr_liveAny {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, ListRel (den.expr H) ps es →
      ∀ p ∈ ps, LiveAnyIn H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hl.denExpr_liveAny h1
    · exact listRel_denExpr_liveAny hl hr p h'

private theorem listRel_denLevel_liveAny {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, ListRel (den.level H) ps us →
      ∀ p ∈ ps, LiveAnyIn H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hl.denLevel_liveAny h1
    · exact listRel_denLevel_liveAny hl hr p h'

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

private theorem inferPiImaxLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 ext head k Δ lps ud usz uc uPtrs usE uBodyE tail} {uCapB : Nat}
    {S0 : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onDone : BitVec 64 → Mem 64 → Prop} {onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hlf0 : LiveFootprintH H0 S0) (hHead : head ∈ tail) (hUsub : ∀ u ∈ uPtrs, u ∈ tail)
    (hvalidU : ∀ (j : Nat) (hj : j < usE.length), ∃ u', lkLevelToVLevel lps usE[j] = some u')
    (hErr : ∀ rl ec H' m', OwnedStateH invBase S0 H0 H' (rl :: tail) →
      (invH H' ext head Δ lps k ⋆ u64VecMem ud usz uc uCapB uPtrs ⋆ F) m' → onErr rl ec m')
    (hDone : ∀ rLvl wE w' H' m', OwnedStateH invBase S0 H0 H' (rLvl :: tail) →
      (invH H' ext head Δ lps k ⋆ u64VecMem ud usz uc uCapB uPtrs ⋆ F) m' →
      den.level H' rLvl wE → lkLevelToVLevel lps wE = some w' →
      (∀ ρ, wE.eval ρ = (usE.foldr LkLevel.imax uBodyE).eval ρ) → onDone rLvl m') :
    ∀ (n : Nat) (H : LkHeapMap) (i rLvl : BitVec 64) (wE : LkLevel) (w' : VLevel) (m : Mem 64),
      i.toNat < n → i.toNat ≤ uPtrs.length → OwnedStateH invBase S0 H0 H (rLvl :: tail) →
      (∀ x ∈ tail, LiveAnyIn H x) →
      (invH H ext head Δ lps k ⋆ u64VecMem ud usz uc uCapB uPtrs ⋆ F) m →
      ListRel (den.level H) uPtrs usE → den.level H rLvl wE →
      lkLevelToVLevel lps wE = some w' →
      (∀ ρ, wE.eval ρ = ((usE.drop i.toNat).foldr LkLevel.imax uBodyE).eval ρ) →
      leanTcInferPiImaxLoop Γc rt tc hl.tcSt ud onDone onErr n i rLvl m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i rLvl wE w' m hlt hle hOS htailL hm hrelU hdw hlw heval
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
      have ⟨_, hndH, _⟩ := invH_wf_sep hl (sep_reassoc_r hm)
      have hlfCur : LiveFootprintH H (withRoots H S0 (rLvl :: tail)) :=
        liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denLevel_liveAny hdw
          · exact htailL x hx
      ecallI hext hl.levelMkIMax_ok H ext head Δ lps k uPtrs[(i - 1#64).toNat] rLvl
        usE[(i - 1#64).toNat] wE ui' w' m (withRoots H S0 (rLvl :: tail)) _ _ hlfCur
        (sep_reassoc_r hm) hdUi hdw hui' hlw fun nxtRaw H1 m1 hb1 hm1 hnxt => ?_
      have hOS1b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb1
      have htailL1 : ∀ x ∈ tail, LiveAnyIn H1 x := fun x hx =>
        liveAnyIn_mono_on hb1.1 (withRoots_mem (List.mem_cons_of_mem _ hx)) (htailL x hx)
      have hrelU1 := listRel_denLevel_mono_on hl hb1.1 (withRoots_closed H S0 (rLvl :: tail))
        (fun p hp => withRoots_mem (List.mem_cons_of_mem _ (hUsub p hp))) hrelU
      refine framedAdoptExpr hl hext hm1
        (fun ec H2 m2 hext2 hm2 =>
          hErr rLvl ec H2 m2 (ownedStateRetH_heapExt hOS1b hext2) (sep_reassoc_l hm2))
        fun hnxt0 => ?_
      obtain ⟨hfNxt, wE', w'', hdw', hlw', hev'⟩ := hnxt hnxt0
      have hOS1 : OwnedStateH invBase S0 H0 H1 (rLvl :: nxtRaw :: tail) :=
        ownedStateH_push_fresh (loc1 := [rLvl]) (loc2 := tail) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfNxt
      refine framedDecOwned hl hext hlf0 (Or.inl (List.mem_cons_of_mem _ hHead)) hm1 hOS1
        fun H2 m2 hle2 hOS2 hm2 => ?_
      have hdw'2 := hl.denLevel_mono_on hle2 (withRoots_closed H1 S0 _)
        (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdw'
      have htailL2 : ∀ x ∈ tail, LiveAnyIn H2 x := fun x hx =>
        liveAnyIn_mono_on hle2
          (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL1 x hx)
      have hrelU2 := listRel_denLevel_mono_on hl hle2 (withRoots_closed H1 S0 _)
        (fun p hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (hUsub p hp))))
        hrelU1
      have hdrop : usE.drop (i - 1#64).toNat = usE[(i - 1#64).toNat]'hltE :: usE.drop i.toNat := by
        have h1 := List.drop_eq_getElem_cons hltE
        rw [show (i - 1#64).toNat + 1 = i.toNat by omega] at h1; exact h1
      exact ih H2 (i - 1#64) nxtRaw wE' w'' m2 (by omega) (by omega) hOS2 htailL2
        (sep_reassoc_l hm2) hrelU2 hdw'2 hlw' fun ρ => by
          rw [hev' ρ, hdrop, List.foldr_cons]; simp [LkLevel.eval, heval ρ]
    · rw [ite_eq_right hgt]
      have hi0 : i.toNat = 0 := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hgt))
        change ¬ (0 < i.toNat) at h; omega
      exact hDone rLvl wE w' H m hOS hm hdw hlw (by simpa [hi0] using heval)

private theorem inferPiExit_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 H ext0 sh head k Δ0 lps sn io e0E e fd fs fc ud usz uc eE fvPtrs uPtrs bs m}
    {fCapB uCapB : Nat} {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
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
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hOS : OwnedStateH invBase S0 H0 H (uPtrs ++ fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd ext0 fd fc fCapB ud = none)
    (_hdisjFU : fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud)
    (hm : (invH H (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k ⋆
      u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ F0)) m)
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
  let loc0 := uPtrs ++ fvPtrs ++ [head]
  have hHeadLoc0 : head ∈ loc0 := List.mem_append_right _ List.mem_cons_self
  have hndV : ((piBsV bs).map Prod.fst).Nodup := by
    simpa [piBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
  have hrelFLen : fvPtrs.length = bs.length := by simpa [piFvs] using listRel_length hrelF
  have hrelULen : uPtrs.length = bs.length := by simpa [piUsE] using listRel_length hrelU
  have hCleanErr : ∀ H' ec m', OwnedStateH invBase S0 H0 H' loc0 →
      (invH H' (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head Δcur lps k ⋆
        u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ F0)) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
    fun H' ec m' hOS' hm' =>
      framedObjVecFreeOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
        hnoneU (sep_swap_fv_uv hm') (by simpa [loc0, List.append_assoc] using hOS')
        fun H1 m1 _ hOS1 hm1 =>
          framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnoneF
            (sep_reassoc_l hm1) hOS1 fun H2 m2 _ hOS2 hm2 =>
              framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm2 hOS2 fun H3 m3 _ hOS3 hm3 =>
                hQ false 0#64 ec H3 m3 (ownedStateH_to_borrow hOS3) hm3 fun hc => by cases hc
  have ⟨_, hndH, hheadL⟩ := invH_wf_sep hl (sep_reassoc_r hm)
  have hlfCur0 : LiveFootprintH H (withRoots H S0 loc0) :=
    liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
      simp only [loc0, List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | h2) | rfl
      · exact listRel_denLevel_liveAny hl hrelU x h1
      · exact listRel_denExpr_liveAny hl hrelF x h2
      · exact hheadL
  refine framedInstRev0 hl hext hlfCur0 hm hde hrelF hfsLen fun bRaw H2 m2 hb2 hm2 hbRaw => ?_
  have hOS2b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
    (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb2
  have hrelF2 := listRel_denExpr_mono_on hl hb2.1 (withRoots_closed H S0 loc0)
    (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_append_right _ hp))) hrelF
  have hrelU2 := listRel_denLevel_mono_on hl hb2.1 (withRoots_closed H S0 loc0)
    (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrelU
  refine framedAdoptExpr hl hext (sep_reassoc_r hm2)
    (fun ec H3 m3 hext3 hm3 =>
      hCleanErr H3 ec m3 (ownedStateRetH_heapExt hOS2b hext3) (sep_reassoc_l hm3))
    fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (piFvs bs) true
  obtain ⟨hfB2, hdB2⟩ := hbRaw hbRaw0
  have hOS2 : OwnedStateH invBase S0 H0 H2 (bRaw :: loc0) :=
    ownedStateH_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRoots_left)
      (fun _ hx => withRoots_mem hx) hfB2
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
  let loc1 := bRaw :: loc0
  have ⟨_, hnd2, hheadL2⟩ := invH_wf_sep hl (sep_reassoc_r hm2)
  have hlfCur1 : LiveFootprintH H2 (withRoots H2 S0 loc1) :=
    liveFootprintH_roots hlf0 hOS2.1 hnd2 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.denExpr_liveAny hdB2
      · simp only [loc0, List.mem_append, List.mem_singleton] at hx
        rcases hx with (h1 | h2) | rfl
        · exact listRel_denLevel_liveAny hl hrelU2 x h1
        · exact listRel_denExpr_liveAny hl hrelF2 x h2
        · exact hheadL2
  refine cCall_intro (hInferCore (S := withRoots H2 S0 loc1) hlfCur1
    (sep_reassoc_r hm2) hdB2 hbBvr hpreB fun okBt bt errBt H3 m3 hb3 hm3 hbt => ?_)
  have hOS3b := ownedStateRetH_borrow hOS2 (fun _ => withRoots_left)
    (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb3
  have hdB3 := hl.denExpr_mono_on hb3.1 (withRoots_closed H2 S0 loc1)
    (withRoots_mem List.mem_cons_self) hdB2
  have hrelF3 := listRel_denExpr_mono_on hl hb3.1 (withRoots_closed H2 S0 loc1)
    (fun _ hp => withRoots_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF2
  have hrelU3 := listRel_denLevel_mono_on hl hb3.1 (withRoots_closed H2 S0 loc1)
    (fun _ hp => withRoots_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ hp)))) hrelU2
  dsimp only
  by_cases hok : okBt = false
  · rw [ite_eq_left hok]
    exact framedDecOwned hl hext hlf0 (Or.inl hHeadLoc0) hm3 hOS3b fun H4 m4 _ hOS4 hm4 =>
      hCleanErr H4 errBt m4 hOS4 (sep_reassoc_l hm4)
  · rw [ite_eq_right hok]
    obtain ⟨hfBt, btE, e', bt', w, hdbt, hbtBvr, _, htrB, htrBt, he'Bt, hbtW⟩ :=
      hbt (bool_ne_false hok)
    have hOS3 : OwnedStateH invBase S0 H0 H3 (bt :: loc1) :=
      ownedStateH_push_fresh (loc1 := []) (loc2 := loc1) hOS2 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) hfBt
    let loc2 := bt :: loc1
    have ⟨_, hnd3, hheadL3⟩ := invH_wf_sep hl hm3
    have hlfCur2 : LiveFootprintH H3 (withRoots H3 S0 loc2) :=
      liveFootprintH_roots hlf0 hOS3.1 hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hdbt
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdB3
          · simp only [loc0, List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | h2) | rfl
            · exact listRel_denLevel_liveAny hl hrelU3 x h1
            · exact listRel_denExpr_liveAny hl hrelF3 x h2
            · exact hheadL3
    have hHead2 : withRoots H3 S0 loc2 head :=
      withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hHeadLoc0))
    refine framedEnsureSort hl hext hEnsureSort (S := withRoots H3 S0 loc2) hlfCur2 hHead2
      hm3 ⟨btE, hdbt, hbtBvr, htrBt⟩ hbtW
      (fun ec H4 m4 hb4 hm4 => ?_) (fun s uBodyE uBody' H4 m4 hfS hm4 hds hluB hdeq => ?_)
    · have hOS4 := ownedStateRetH_borrow hOS3 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb4
      refine framedDecOwned hl hext hlf0 (Or.inl (List.mem_cons_of_mem _ hHeadLoc0)) hm4 hOS4
        fun H5 m5 _ hOS5 hm5 =>
          framedDecOwned hl hext hlf0 (Or.inl hHeadLoc0) hm5 hOS5 fun H6 m6 _ hOS6 hm6 =>
            hCleanErr H6 ec m6 hOS6 (sep_reassoc_l hm6)
    · have hOS4 : OwnedStateH invBase S0 H0 H4 (s :: loc2) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := loc2) hOS3 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfS
      have hdbt4 := hl.denExpr_mono_on hfS.1.1 (withRoots_closed H3 S0 loc2)
        (withRoots_mem List.mem_cons_self) hdbt
      have hdB4 := hl.denExpr_mono_on hfS.1.1 (withRoots_closed H3 S0 loc2)
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdB3
      have hrelF4 := listRel_denExpr_mono_on hl hfS.1.1 (withRoots_closed H3 S0 loc2)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF3
      have hrelU4 := listRel_denLevel_mono_on hl hfS.1.1 (withRoots_closed H3 S0 loc2)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU3
      ecallI hext hl.ctorGet_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
        Δcur lps k s (.sort uBodyE) 0#32 m4 _ _ hm4 hds rfl
        fun sl m5 hm5 _ hsl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdSl4 : den.level H4 sl uBodyE := hsl rfl uBodyE rfl
      ecallI hext hl.inc_ok H4 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
        Δcur lps k sl m5 _ _ hm5 (hl.denLevel_liveAny hdSl4) fun H6 m6 hext6 hfrSl hm6 => ?_
      let tail := s :: loc2
      have hOS6 : OwnedStateH invBase S0 H0 H6 (sl :: tail) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := tail) hOS4 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) (hfrSl (withRoots H4 S0 tail))
      have hds6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H4) trivial hds
      have hdbt6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H4) trivial hdbt4
      have hdB6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H4) trivial hdB4
      have hdSl6 := hl.denLevel_mono_on hext6.1.to_on (heapClosed_true H4) trivial hdSl4
      have hrelF6 := listRel_denExpr_mono_on hl hext6.1.to_on (heapClosed_true H4)
        (fun _ _ => trivial) hrelF4
      have hrelU6 := listRel_denLevel_mono_on hl hext6.1.to_on (heapClosed_true H4)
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
      have hHeadTail : head ∈ tail :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hHeadLoc0))
      have hCleanTail : ∀ rl H' m' (res : Tup Val tExpE) (ret : Option (BitVec 64)),
          OwnedStateRetH invBase S0 H0 H' (rl :: tail) ret →
          (res.1 = true → ret = some res.2.1) →
          (invH H' (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head Δcur lps k ⋆
            u64VecMem ud usz uc uCapB uPtrs ⋆ (u64VecMem fd fs fc fCapB fvPtrs ⋆ F0)) m' →
          (∀ Hfin, LkHeapLeOn (withRoots H' S0 ret.toList) H' Hfin →
            res.1 = true → TcInferPostClosed env lkenv lps (den.expr Hfin) Δ0 e0E res.2.1) →
          cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt bRaw
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))))))) m' :=
        fun rl H' m' ⟨ok, v, err, ⟨⟩⟩ ret hOS' hretEq hm' hpostFn => by
          refine framedDecOwned hl hext hlf0 (Or.inl hHeadTail) (sep_reassoc_r hm') hOS'
            fun Ha ma hlea hOSa hma => ?_
          refine framedDecOwned hl hext hlf0
            (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hHeadLoc0))) hma hOSa
            fun Hb mb hleb hOSb hmb => ?_
          refine framedDecOwned hl hext hlf0 (Or.inl (List.mem_cons_of_mem _ hHeadLoc0)) hmb hOSb
            fun Hc mc hlec hOSc hmc => ?_
          refine framedDecOwned hl hext hlf0 (Or.inl hHeadLoc0) hmc hOSc
            fun Hd md hled hOSd hmd => ?_
          refine framedObjVecFreeOwned hl hext hlf0
            (Or.inl (List.mem_append_right _ List.mem_cons_self)) hnoneU (sep_reassoc_l hmd)
            (by simpa [loc0, List.append_assoc] using hOSd) fun He me hlee hOSe hme => ?_
          refine framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnoneF
            (sep_reassoc_l hme) hOSe fun Hf mf hlef hOSf hmf => ?_
          refine framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hmf hOSf
            fun Hg mg hleg hOSg hmg => ?_
          have hleA : LkHeapLeOn (withRoots H' S0 ret.toList) H' Ha :=
            hlea.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleB : LkHeapLeOn (withRoots Ha S0 ret.toList) Ha Hb :=
            hleb.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleC : LkHeapLeOn (withRoots Hb S0 ret.toList) Hb Hc :=
            hlec.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleD : LkHeapLeOn (withRoots Hc S0 ret.toList) Hc Hd :=
            hled.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleE : LkHeapLeOn (withRoots Hd S0 ret.toList) Hd He :=
            hlee.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleF : LkHeapLeOn (withRoots He S0 ret.toList) He Hf :=
            hlef.anti fun _ hp => heapReach_mono (fun _ hr => by
              rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
          have hleAB := hleA.trans (hleB.anti fun _ hp => heapReach_mono_on hleA hp)
          have hleAC := hleAB.trans (hleC.anti fun _ hp => heapReach_mono_on hleAB hp)
          have hleAD := hleAC.trans (hleD.anti fun _ hp => heapReach_mono_on hleAC hp)
          have hleAE := hleAD.trans (hleE.anti fun _ hp => heapReach_mono_on hleAD hp)
          have hleAF := hleAE.trans (hleF.anti fun _ hp => heapReach_mono_on hleAE hp)
          have hleAll : LkHeapLeOn (withRoots H' S0 ret.toList) H' Hg :=
            hleAF.trans (hleg.anti fun _ hp => heapReach_mono_on hleAF hp)
          refine hQ ok v err Hg mg ⟨hOSg.1, hOSg.2.1⟩ hmg fun hok => ?_
          have ⟨hwfg, hndg, _⟩ := invH_wf_sep hl hmg
          have hretSome := hretEq hok
          subst hretSome
          exact ⟨ownedStateRetH_finish hlf0 hwfg hndg hOSg, hpostFn Hg hleAll hok⟩
      have hdropEmpty : (piUsE bs).drop fs.toNat = [] := by
        rw [List.drop_eq_nil_iff]; simp [piUsE]; omega
      have ⟨_, _, hheadL6⟩ := invH_wf_sep hl hm6
      have htailL6 : ∀ x ∈ tail, LiveAnyIn H6 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.denExpr_liveAny hds6
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdbt6
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdB6
            · simp only [loc0, List.mem_append, List.mem_singleton] at hx
              rcases hx with (h1 | h2) | rfl
              · exact listRel_denLevel_liveAny hl hrelU6 x h1
              · exact listRel_denExpr_liveAny hl hrelF6 x h2
              · exact hheadL6
      refine ⟨fs.toNat + 1, inferPiImaxLoop_framed hl hext hlf0 hHeadTail
        (fun u hu => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hu)))))
        (piPeel_us_valid hpeel)
        (fun rl ec H' m' hOS' hm' =>
          hCleanTail rl H' m' (false, 0#64, ec, ()) none hOS' (fun hc => by cases hc) hm'
            fun _ _ hc => by cases hc)
        (fun rLvl wE w' H7 m7 hOS7 hm7 hdw7 hlw7 heval => ?_)
        (fs.toNat + 1) H6 fs sl uBodyE uBody' m6 (Nat.lt_succ_self _) (by omega) hOS6 htailL6
        (sep_swap_fv_uv (sep_reassoc_l hm6)) hrelU6 hdSl6 hluB
        (fun _ => by rw [hdropEmpty]; rfl)⟩
      let S_sort := fun p => S0 p ∨ p ∈ tail
      have hEqSort : withInvRoots invBase H7 head S_sort =
          HeapReach H7 (fun p => S0 p ∨ invBase H7 p ∨ p ∈ tail ++ []) := by
        simpa [S_sort] using withInvRoots_eq_list_of_mem (invBase := invBase) (H := H7)
          (S := S0) (xs := tail) hHeadTail
      have ⟨hwf7, hnd7, _⟩ := invH_wf_sep hl (sep_reassoc_r hm7)
      have hDropLvl : LkDecDropSafe H7 (withInvRoots invBase H7 head S_sort) rLvl := by
        rw [hEqSort]; exact ownedStateRetH_head_dropSafe hlf0 hwf7 hnd7 hOS7
      ecallI hext hl.mkSort_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
        Δcur lps k rLvl wE m7 S_sort _ _ (sep_reassoc_r hm7) hdw7 hDropLvl
        fun resRaw H8 m8 hm8 hoom8 hres8 => ?_
      dsimp only [mAdoptExpr]
      by_cases hres0 : resRaw = 0#64
      · rw [ite_eq_left hres0]
        have ⟨hwf8, hnd8, _⟩ := invH_wf_sep hl hm8
        have hst8 := hoom8 hres0
        rw [hEqSort] at hst8
        have hOS8 := ownedStateRetH_pop_dec hwf7 hnd7 hwf8 hnd8 hOS7 hst8
        exact framedFail hl hext hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H9 m9 hext9 hm9 =>
            hCleanTail 1#64 H9 m9 (false, 0#64, ec, ()) none
              (ownedStateRetH_push_scalar (loc1 := []) (loc2 := tail) (o := 1#64)
                (Or.inr (by decide)) (ownedStateRetH_heapExt hOS8 hext9))
              (fun hc => by cases hc) (sep_reassoc_l hm9) fun _ _ hc => by cases hc
      · rw [ite_eq_right hres0]
        obtain ⟨hc8, hdSort8⟩ := hres8 hres0
        have hOS8 : OwnedStateRetH invBase S0 H0 H8 tail (some resRaw) :=
          ownedStateH_consume_to_ret (consumed := [rLvl]) (rest := tail) hOS7
            (fun _ hp => withInvRoots_left (Or.inl hp))
            (fun _ hx => withInvRoots_left (Or.inr hx)) hc8
        have hOS8s := ownedStateRetH_push_scalar (loc1 := []) (loc2 := tail)
          (o := 1#64) (Or.inr (by decide)) hOS8
        have hdSortEq : den.expr H8 resRaw (.sort ((piUsE bs).foldr LkLevel.imax uBodyE)) := by
          obtain ⟨m8a, _, _, _, h8a, _⟩ := sep_iff.mp hm8
          have hH8 := hl.invH_heap H8 _ head Δcur lps k m8a h8a
          have hlps := hl.invH_lps H8 _ head Δcur lps k m8a h8a
          rw [hlps] at hlw7 hluAll
          exact hl.den_levelEquiv H8 resRaw _ _ hH8 hdSort8
            (.sort (Or.inr ⟨heval, ⟨w', hlw7⟩, ⟨_, hluAll⟩⟩))
        refine hCleanTail 1#64 H8 m8 (true, resRaw, 0#32, ()) (some resRaw) hOS8s (fun _ => rfl)
          (sep_reassoc_l hm8) fun Hfin hleRes _ => ?_
        have hdResFin := hl.denExpr_mono_on hleRes (withRoots_closed H8 S0 [resRaw])
          (withRoots_mem List.mem_cons_self) hdSortEq
        cases hcons : bs with
        | nil => exact absurd hcons hbsNe
        | cons x tl =>
          obtain ⟨b0, b0', he0, hd0, htrB0, hlu0, hluT, hD0T, hb0T⟩ := hhd x tl hcons
          refine ⟨.sort ((piUsE bs).foldr LkLevel.imax uBodyE), e0',
            .sort ((piUsV bs).foldr VLevel.imax uBody'),
            .succ ((piUsV bs).foldr VLevel.imax uBody'), hdResFin, rfl, ?_, htr0, .sort hluAll,
            h0T, VEnv.HasType.sort (lkLevelToVLevel_wf hluAll)⟩
          rw [he0, hcons]; exact .forallE hd0 htrB0 hlu0 hluT hD0T hb0T

private theorem inferPiAfterSort_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 H5 ext0 sh head k Δ0 lps sn io e0E e fd fs fc ud usz uc nm domE bodyE bi
      dRaw dt dtE s1 uE u' A' fvPtrs uPtrs bs m5 n} {fCapB uCapB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hSe : S0 e)
    (hCleanErr : ∀ H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m',
      OwnedStateH invBase S0 H0 H' (up ++ fp ++ [head']) →
      (cf1 ≠ 0#64 → ext0 f1 = none) →
      (c1 ≠ 0#64 → allocMapAdd ext0 f1 cf1 fCB u1 = none) →
      (invH H' (allocMapAdd (allocMapAdd ext0 f1 cf1 fCB) u1 c1 uCB) head' Δ' lps k ⋆
        u64VecMem f1 sf1 cf1 fCB fp ⋆ (u64VecMem u1 s1 c1 uCB up ⋆ F0)) m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m')
    (hOS5 : OwnedStateH invBase S0 H0 H5 (s1 :: dt :: dRaw :: (uPtrs ++ fvPtrs ++ [head])))
    (hnoneF : fc ≠ 0#64 → ext0 fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd ext0 fd fc fCapB ud = none)
    (hm5 : (invH H5 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k ⋆
      (u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ F0))) m5)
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
    (hNext : ∀ (H : LkHeapMap) (head' eb fd' fc' ud' uc' : BitVec 64) (fCapB' uCapB' : Nat)
      (fvPtrs' uPtrs' : List (BitVec 64)) (bs' : List PiB) (m : Mem 64),
      OwnedStateH invBase S0 H0 H (uPtrs' ++ fvPtrs' ++ [head']) →
      (fc' ≠ 0#64 → ext0 fd' = none) → (uc' ≠ 0#64 → allocMapAdd ext0 fd' fc' fCapB' ud' = none) →
      (fc' ≠ 0#64 → uc' ≠ 0#64 → fd' ≠ ud') → S0 eb →
      (invH H (allocMapAdd (allocMapAdd ext0 fd' fc' fCapB') ud' uc' uCapB') head'
        ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ lps k ⋆
        u64VecMem fd' (fs + 1#64) fc' fCapB' fvPtrs' ⋆
        (u64VecMem ud' (usz + 1#64) uc' uCapB' uPtrs' ⋆ F0)) m →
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
  ecallI hext hl.ctorGet_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
    Δcur lps k s1 (.sort uE) 0#32 m5 _ _ hm5 hds1 rfl
    fun uP m6 hm6 _ huP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdU5 : den.level H5 uP uE := huP rfl uE rfl
  ecallI hext hl.inc_ok H5 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head Δcur lps k
    uP m6 _ _ hm6 (hl.denLevel_liveAny hdU5) fun H7 m7 hext7 hfrU hm7 => ?_
  have hde7 := hl.denExpr_mono_on hext7.1.to_on (heapClosed_true H5) trivial hde5
  have hdD7 := hl.denExpr_mono_on hext7.1.to_on (heapClosed_true H5) trivial hdD5
  have hddt7 := hl.denExpr_mono_on hext7.1.to_on (heapClosed_true H5) trivial hddt5
  have hds17 := hl.denExpr_mono_on hext7.1.to_on (heapClosed_true H5) trivial hds1
  have hdU7 := hl.denLevel_mono_on hext7.1.to_on (heapClosed_true H5) trivial hdU5
  have hrelF7 := listRel_denExpr_mono_on hl hext7.1.to_on (heapClosed_true H5)
    (fun _ _ => trivial) hrelF5
  have hrelU7 := listRel_denLevel_mono_on hl hext7.1.to_on (heapClosed_true H5)
    (fun _ _ => trivial) hrelU5
  let loc5 := s1 :: dt :: dRaw :: (uPtrs ++ fvPtrs ++ [head])
  have hOS7_fail : OwnedStateH invBase S0 H0 H7 (uP :: loc5) :=
    ownedStateH_push_fresh (loc1 := []) (loc2 := loc5) hOS5 (fun _ => withRoots_left)
      (fun _ hx => withRoots_mem hx) (hfrU (withRoots H5 S0 loc5))
  have hOS7_ok : OwnedStateH invBase S0 H0 H7
      (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head])) := by
    simpa [List.append_assoc] using
      ownedStateH_push_fresh (loc1 := s1 :: dt :: dRaw :: uPtrs) (loc2 := fvPtrs ++ [head])
        (by simpa [List.append_assoc] using hOS5) (fun _ => withRoots_left)
        (fun x hx => by
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with (rfl | rfl | rfl | h1) | h2 | rfl | hnil
          · exact withRoots_mem List.mem_cons_self
          · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h1)))))
          · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h2)))))
          · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · cases hnil)
        (hfrU (withRoots H5 S0 loc5))
  have ⟨hwf7, hnd7, _⟩ := invH_wf_sep hl hm7
  have hHeadLoc5 : head ∈ loc5 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)))
  let S_pushU := fun p => S0 p ∨ p ∈ loc5
  have hEqPushU : withInvRoots invBase H7 head S_pushU =
      HeapReach H7 (fun p => S0 p ∨ invBase H7 p ∨ p ∈ loc5 ++ []) := by
    simpa [S_pushU] using withInvRoots_eq_list_of_mem (invBase := invBase) (H := H7)
      (S := S0) (xs := loc5) hHeadLoc5
  have hDropU : LkDecDropSafe H7 (withInvRoots invBase H7 head S_pushU) uP := by
    rw [hEqPushU]; exact ownedStateRetH_head_dropSafe hlf0 hwf7 hnd7 hOS7_fail
  refine framedObjVecPush hl hext (S := S_pushU) hnoneU hDropU (sep_swap_fv_uv (sep_reassoc_l hm7))
    (fun H8 m8 hst8 hm8 => ?_) (fun ud' uc' uCapB' m8 hnu' hm8 => ?_)
  · have ⟨hwf8, hnd8, _⟩ := invH_wf_sep hl (sep_reassoc_r hm8)
    rw [hEqPushU] at hst8
    have hOS8 := ownedStateRetH_pop_dec hwf7 hnd7 hwf8 hnd8 hOS7_fail hst8
    refine framedFail hl hext (sep_reassoc_r hm8) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hext9 hm9 => ?_
    have hOS9 := ownedStateRetH_heapExt hOS8 hext9
    refine framedDecOwned hl hext hlf0
      (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self))))
      hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
        framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self)))
          hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
            framedDecOwned hl hext hlf0
              (Or.inl (List.mem_append_right _ List.mem_cons_self))
              hm11 hOS11 fun H12 m12 _ hOS12 hm12 =>
                hCleanErr H12 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m12 hOS12
                  hnoneF hnoneU (sep_swap_fv_uv (sep_reassoc_l hm12))
  · have hdisjFU' : fc ≠ 0#64 → uc' ≠ 0#64 → fd ≠ ud' := fun hfc huc' heq => by
      subst heq; have h1 := hnu' huc'; rw [allocMapAdd_lookup_self hfc] at h1; cases h1
    have hnoneU0' : uc' ≠ 0#64 → ext0 ud' = none := fun huc' => by
      have h1 := hnu' huc'
      by_cases hfc : fc = 0#64
      · simpa [allocMapAdd, hfc] using h1
      · simp only [allocMapAdd, hfc, ↓reduceIte, AllocMap.insert] at h1
        rw [ite_eq_right (Ne.symm (hdisjFU' hfc huc'))] at h1; exact h1
    have hnoneF' : fc ≠ 0#64 → allocMapAdd ext0 ud' uc' uCapB' fd = none := fun hfc => by
      by_cases huc' : uc' = 0#64
      · simp [allocMapAdd, huc', hnoneF hfc]
      · simp only [allocMapAdd, huc', ↓reduceIte, AllocMap.insert]
        rw [ite_eq_right (hdisjFU' hfc huc')]; exact hnoneF hfc
    have hrelU7' : ListRel (den.level H7) (uPtrs ++ [uP]) (piUsE bs ++ [uE]) :=
      listRel_append hrelU7 (.cons hdU7 .nil)
    have hm8' := sep_reassoc_r (sep_swap_fv_uv hm8)
    ecallI hext hl.ctorGet_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud' uc' uCapB') head
      Δcur lps k e (.forallE nm domE bodyE bi) 0#32 m8 _ _ hm8' hde7 (Or.inl rfl)
      fun bn m9 hm9 _ _ _ _ _ _ _ hbn _ _ _ _ _ _ _ _ _ => ?_
    ecallI hext hl.binderInfo_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud' uc' uCapB')
      head Δcur lps k e (.forallE nm domE bodyE bi) m9 _ _ hm9 hde7
      (Or.inr ⟨nm, domE, bodyE, bi, rfl⟩) fun biW m10 hm10 _ hbiP => ?_
    let loc7' := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head])
    have ⟨_, hnd7', hheadL7'⟩ := invH_wf_sep hl hm10
    have hlfCur7 : LiveFootprintH H7 (withRoots H7 S0 loc7') :=
      liveFootprintH_roots hlf0 hOS7_ok.1 hnd7' fun x hx => by
        simp only [loc7', List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | rfl | rfl | ((h1 | rfl | hnil) | h2) | rfl | hnil
        · exact hl.denExpr_liveAny hds17
        · exact hl.denExpr_liveAny hddt7
        · exact hl.denExpr_liveAny hdD7
        · exact listRel_denLevel_liveAny hl hrelU7 x h1
        · exact hl.denLevel_liveAny hdU7
        · cases hnil
        · exact listRel_denExpr_liveAny hl hrelF7 x h2
        · exact hheadL7'
        · cases hnil
    ecallI hext hl.mkCdeclFresh_ok H7 (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud' uc' uCapB')
      head Δcur lps k bn dRaw biW nm dE bi A' u' e (.forallE nm domE bodyE bi) m10
      (withRoots H7 S0 loc7') _ _ hlfCur7 hm10 (hbn rfl nm domE bodyE bi rfl) hdD7
      (hbiP nm domE bodyE bi rfl) htrD hAU hde7 fun fvRaw H11 m11 hfv0 hfvNe => ?_
    have hDec3Clean : ∀ Hc headc f1 sf1 cf1 fCB1 Δc ec mc,
        OwnedStateH invBase S0 H0 Hc (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [headc])) →
        (cf1 ≠ 0#64 → ext0 f1 = none) →
        (uc' ≠ 0#64 → allocMapAdd ext0 f1 cf1 fCB1 ud' = none) →
        (invH Hc (allocMapAdd (allocMapAdd ext0 f1 cf1 fCB1) ud' uc' uCapB') headc Δc lps k ⋆
          (u64VecMem f1 sf1 cf1 fCB1 fvPtrs ⋆
            (u64VecMem ud' (usz + 1#64) uc' uCapB' (uPtrs ++ [uP]) ⋆ F0))) mc →
        cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud', usz + 1#64, ())
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
              (inferLctxRestore Γc rt tc sh sn
                (fun m'' => Q (false, 0#64, ec, ()) m'')))))) mc :=
      fun Hc headc f1 sf1 cf1 fCB1 Δc ec mc hOSc hnf1 hnu1 hmc =>
        framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))
          hmc hOSc fun Hd md _ hOSd hmd =>
            framedDecOwned hl hext hlf0
              (Or.inl (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self)))
              hmd hOSd fun He me _ hOSe hme =>
                framedDecOwned hl hext hlf0
                  (Or.inl (List.mem_append_right _ List.mem_cons_self))
                  hme hOSe fun Hf mf _ hOSf hmf =>
                    hCleanErr Hf headc ud' (usz + 1#64) uc' uCapB' (uPtrs ++ [uP]) f1 sf1 cf1 fCB1
                      fvPtrs Δc ec mf hOSf hnf1 hnu1 (sep_reassoc_l hmf)
    dsimp only [mAdoptExpr]
    by_cases h0 : fvRaw = 0#64
    · rw [ite_eq_left h0]
      obtain ⟨hb11, hm11⟩ := hfv0 h0
      have hOS11b := ownedStateRetH_borrow hOS7_ok (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb11
      exact framedFail hl hext hm11 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H12 m12 hext12 hm12 =>
          hDec3Clean H12 head fd fs fc fCapB Δcur ec m12 (ownedStateRetH_heapExt hOS11b hext12)
            hnoneF hnu' hm12
    · rw [ite_eq_right h0]
      obtain ⟨fid, head', _, _, _, _, _, _, hpPush, hm11', _, _, _, _, _, _, hdfv, hfrNew,
        hnotIn⟩ := hfvNe h0
      have hde11 := hl.denExpr_mono_on hpPush.1.1.to_on (heapClosed_true H7) trivial hde7
      have hrelF11 := listRel_denExpr_mono_on hl hpPush.1.1.to_on (heapClosed_true H7)
        (fun _ _ => trivial) hrelF7
      have hrelU11' := listRel_denLevel_mono_on hl hpPush.1.1.to_on (heapClosed_true H7)
        (fun _ _ => trivial) hrelU7'
      have hOS11_fail : OwnedStateH invBase S0 H0 H11
          (fvRaw :: s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head'])) := by
        simpa [List.append_assoc] using
          ownedStateH_lctx_push (loc1 := [])
            (loc2 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs))
            (by simpa [List.append_assoc] using hOS7_ok) (fun _ => withRoots_left)
            (fun x hx => by
              simp only [List.nil_append] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact withRoots_mem List.mem_cons_self
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRoots_mem (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))
            hpPush
      have hOS11_ok : OwnedStateH invBase S0 H0 H11
          (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ (fvPtrs ++ [fvRaw]) ++ [head'])) := by
        simpa [List.append_assoc] using
          ownedStateH_lctx_push (loc1 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs))
            (loc2 := []) (by simpa [List.append_assoc] using hOS7_ok) (fun _ => withRoots_left)
            (fun x hx => by
              simp only [List.append_nil] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact withRoots_mem List.mem_cons_self
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRoots_mem (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))
            hpPush
      let bs' : List PiB := bs ++ [(fid, nm, dE, bi, A', uE, u')]
      have hΔ' : Δcur.pushLam (some fid) A' =
          ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ := by
        simp [Δcur, bs', piBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
      rw [hΔ', allocMapAdd_swap hdisjFU'] at hm11'
      let loc11 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head'])
      have hHeadLoc11 : head' ∈ loc11 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ List.mem_cons_self)))
      have ⟨hwf11, hnd11, _⟩ := invH_wf_sep hl hm11'
      let S_pushF := fun p => S0 p ∨ p ∈ loc11
      have hEqPushF : withInvRoots invBase H11 head' S_pushF =
          HeapReach H11 (fun p => S0 p ∨ invBase H11 p ∨ p ∈ loc11 ++ []) := by
        simpa [S_pushF] using withInvRoots_eq_list_of_mem (invBase := invBase) (H := H11)
          (S := S0) (xs := loc11) hHeadLoc11
      have hDropFv : LkDecDropSafe H11 (withInvRoots invBase H11 head' S_pushF) fvRaw := by
        rw [hEqPushF]; exact ownedStateRetH_head_dropSafe hlf0 hwf11 hnd11 hOS11_fail
      refine framedObjVecPush hl hext (S := S_pushF) hnoneF' hDropFv (sep_reassoc_l hm11')
        (fun H12 m12 hst12 hm12 => ?_) (fun fd' fc' fCapB' m12 hnf12 hm12 => ?_)
      · rw [allocMapAdd_swap (fun h1 h2 => (hdisjFU' h2 h1).symm)] at hm12
        have ⟨hwf12, hnd12, _⟩ := invH_wf_sep hl (sep_reassoc_r hm12)
        rw [hEqPushF] at hst12
        have hOS12 := ownedStateRetH_pop_dec hwf11 hnd11 hwf12 hnd12 hOS11_fail hst12
        have hOS12s := ownedStateH_push_scalar (loc1 := []) (loc2 := loc11)
          (o := 1#64) (Or.inr (by decide)) hOS12
        refine framedDecOwned hl hext hlf0 (Or.inl hHeadLoc11) (sep_reassoc_r hm12) hOS12s
          fun H13 m13 _ hOS13 hm13 =>
            framedFail hl hext hm13 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H14 m14 hext14 hm14 =>
                hDec3Clean H14 head' fd fs fc fCapB _ ec m14 (ownedStateRetH_heapExt hOS13 hext14)
                  hnoneF hnu' hm14
      · have hdisjFU2 : fc' ≠ 0#64 → uc' ≠ 0#64 → fd' ≠ ud' := fun hfc' huc' heq => by
          subst heq; have h1 := hnf12 hfc'
          rw [allocMapAdd_lookup_self huc'] at h1; cases h1
        have hnoneF2 : fc' ≠ 0#64 → ext0 fd' = none := fun hfc' => by
          have h1 := hnf12 hfc'
          by_cases huc' : uc' = 0#64
          · simpa [allocMapAdd, huc'] using h1
          · simp only [allocMapAdd, huc', ↓reduceIte, AllocMap.insert] at h1
            rw [ite_eq_right (hdisjFU2 hfc' huc')] at h1; exact h1
        have hnoneU2 : uc' ≠ 0#64 → allocMapAdd ext0 fd' fc' fCapB' ud' = none := fun huc' => by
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
        let loc11ok := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ (fvPtrs ++ [fvRaw]) ++ [head'])
        have hOS11s := ownedStateH_push_scalar (loc1 := []) (loc2 := loc11ok)
          (o := 1#64) (Or.inr (by decide)) hOS11_ok
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self)))))
          (sep_reassoc_r hm12) hOS11s fun H13 m13 hle13 hOS13 hm13 => ?_
        have hde13 := hl.denExpr_mono_on hle13 (withRoots_closed H11 S0 _)
          (withRoots_left hSe) hde11
        have hrelF13 := listRel_denExpr_mono_on hl hle13 (withRoots_closed H11 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ hp))))))) hrelF11'
        have hrelU13 := listRel_denLevel_mono_on hl hle13 (withRoots_closed H11 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ hp))))))) hrelU11''
        ecallI hext hl.ctorGet_ok H13 (allocMapAdd (allocMapAdd ext0 fd' fc' fCapB') ud' uc' uCapB')
          head' _ lps k e (.forallE nm domE bodyE bi) 2#32 m13 _ _ hm13 hde13 (Or.inr (Or.inr rfl))
          fun eb m14 hm14 hclEb _ _ _ _ _ _ _ _ heb _ _ _ _ _ _ _ => ?_
        have hdeb13 : den.expr H13 eb bodyE := heb rfl nm domE bodyE bi rfl
        have hSeb : S0 eb :=
          hclEb S0 (liveFootprintH_of_leOn hOS13.1 (fun _ hp => hp) hlf0).1 hSe
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))
          hm14 hOS13 fun H15 m15 hle15 hOS15 hm15 => ?_
        have hdeb15 := hl.denExpr_mono_on hle15 (withRoots_closed H13 S0 _)
          (withRoots_left hSeb) hdeb13
        have hrelF15 := listRel_denExpr_mono_on hl hle15 (withRoots_closed H13 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hp))))))
          hrelF13
        have hrelU15 := listRel_denLevel_mono_on hl hle15 (withRoots_closed H13 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp))))))
          hrelU13
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self)))
          hm15 hOS15 fun H16 m16 hle16 hOS16 hm16 => ?_
        have hdeb16 := hl.denExpr_mono_on hle16 (withRoots_closed H15 S0 _)
          (withRoots_left hSeb) hdeb15
        have hrelF16 := listRel_denExpr_mono_on hl hle16 (withRoots_closed H15 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF15
        have hrelU16 := listRel_denLevel_mono_on hl hle16 (withRoots_closed H15 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU15
        refine framedDecOwned hl hext hlf0
          (Or.inl (List.mem_append_right _ List.mem_cons_self))
          hm16 hOS16 fun H17 m17 hle17 hOS17 hm17 => ?_
        have hdeb17 := hl.denExpr_mono_on hle17 (withRoots_closed H16 S0 _)
          (withRoots_left hSeb) hdeb16
        have hrelF17 := listRel_denExpr_mono_on hl hle17 (withRoots_closed H16 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF16
        have hrelU17 := listRel_denLevel_mono_on hl hle17 (withRoots_closed H16 S0 _)
          (fun _ hp => withRoots_mem (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hp)))) hrelU16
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
        exact hNext H17 head' eb fd' fc' ud' uc' fCapB' uCapB' (fvPtrs ++ [fvRaw]) (uPtrs ++ [uP])
          bs' m17 hOS17 hnoneF2 hnoneU2 hdisjFU2 hSeb (sep_reassoc_l hm17)
          hdeb17 (by simpa [bs'] using hbodyBvr) hnd' hfr' hrelF17 hrelU17 hpeel' hpre'

private theorem inferPiLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (hext : ExtSub Γext Γc)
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
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 sh Δ0 lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ0 e0E r) →
      Q (ok, r, err, ()) m')
    (hE0Pi : ∃ nm d b bi, e0E = .forallE nm d b bi) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc ud usz uc : BitVec 64) (fCapB uCapB : Nat)
      (eE : LkExpr) (fvPtrs uPtrs : List (BitVec 64)) (bs : List PiB) (m : Mem 64),
      piDepth eE < n → OwnedStateH invBase S0 H0 H (uPtrs ++ fvPtrs ++ [head]) →
      (fc ≠ 0#64 → ext0 fd = none) → (uc ≠ 0#64 → allocMapAdd ext0 fd fc fCapB ud = none) →
      (fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud) → S0 e →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
      (invH H (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head Δcur lps k ⋆
        u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ F0)) m →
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
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc ud usz uc fCapB uCapB eE fvPtrs uPtrs bs m hlt hOS hnoneF hnoneU
      hdisjFU hSe Δcur hm hde hbvr hnd hfresh hrelF hrelU hpeel hpre
    dsimp only [leanTcInferPiLoop]
    have hCleanErr : ∀ H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m',
        OwnedStateH invBase S0 H0 H' (up ++ fp ++ [head']) →
        (cf1 ≠ 0#64 → ext0 f1 = none) →
        (c1 ≠ 0#64 → allocMapAdd ext0 f1 cf1 fCB u1 = none) →
        (invH H' (allocMapAdd (allocMapAdd ext0 f1 cf1 fCB) u1 c1 uCB) head' Δ' lps k ⋆
          u64VecMem f1 sf1 cf1 fCB fp ⋆ (u64VecMem u1 s1 c1 uCB up ⋆ F0)) m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
            (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
      fun H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m' hOS' hnf hnu hm' =>
        framedObjVecFreeOwned hl hext hlf0 (Or.inl (List.mem_append_right _ List.mem_cons_self))
          hnu (sep_swap_fv_uv hm') (by simpa [List.append_assoc] using hOS')
          fun H1 m1 _ hOS1 hm1 =>
            framedObjVecFreeOwned hl hext hlf0 (Or.inl List.mem_cons_self) hnf
              (sep_reassoc_l hm1) hOS1 fun H2 m2 _ hOS2 hm2 =>
                framedLctxRestoreOwned hl hext hrest hlf0 hSh0 hm2 hOS2 fun H3 m3 _ hOS3 hm3 =>
                  hQ false 0#64 ec H3 m3 (ownedStateH_to_borrow hOS3) hm3 fun hc => by cases hc
    have hndV : ((piBsV bs).map Prod.fst).Nodup := by
      simpa [piBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := u64VecMem_len hm
    ecallI hext hl.tag_ok H (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head Δcur
      lps k e eE m _ _ (sep_reassoc_r hm) hde fun tag m1 hm1 _ hT7 _ _ _ hpiT _ => ?_
    dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallI hext hl.ctorGet_ok H (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
        Δcur lps k e (.forallE nm domE bodyE bi) 1#32 m1 _ _ hm1 hde (Or.inr (Or.inl rfl))
        fun domP m2 hm2 _ _ _ _ _ _ _ _ hdomP _ _ _ _ _ _ _ _ => ?_
      have hdDomP : den.expr H domP domE := hdomP rfl nm domE bodyE bi rfl
      let loc0 := uPtrs ++ fvPtrs ++ [head]
      have hHeadLoc0 : head ∈ loc0 :=
        List.mem_append_right _ List.mem_cons_self
      have ⟨_, hndH, hheadL⟩ := invH_wf_sep hl hm2
      have hlfCur0 : LiveFootprintH H (withRoots H S0 loc0) :=
        liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
          simp only [loc0, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | h2) | rfl
          · exact listRel_denLevel_liveAny hl hrelU x h1
          · exact listRel_denExpr_liveAny hl hrelF x h2
          · exact hheadL
      refine framedInstRev0 hl hext hlfCur0 (sep_reassoc_l hm2) hdDomP hrelF hfsLen
        fun dRaw H3 m3 hb3 hm3 hdRaw => ?_
      have hOS3b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb3
      have hde3 := hl.denExpr_mono_on hb3.1 (withRoots_closed H S0 loc0) (withRoots_left hSe) hde
      have hrelF3 := listRel_denExpr_mono_on hl hb3.1 (withRoots_closed H S0 loc0)
        (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_append_right _ hp))) hrelF
      have hrelU3 := listRel_denLevel_mono_on hl hb3.1 (withRoots_closed H S0 loc0)
        (fun _ hp => withRoots_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrelU
      refine framedAdoptExpr hl hext (sep_reassoc_r hm3)
        (fun ec H4 m4 hext4 hm4 =>
          hCleanErr H4 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m4
            (ownedStateRetH_heapExt hOS3b hext4) hnoneF hnoneU (sep_reassoc_l hm4))
        fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (piFvs bs) true
      obtain ⟨hfD3, hdD3⟩ := hdRaw hdRaw0
      have hOS3 : OwnedStateH invBase S0 H0 H3 (dRaw :: loc0) :=
        ownedStateH_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfD3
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
      let loc1 := dRaw :: loc0
      have ⟨_, hnd3, hheadL3⟩ := invH_wf_sep hl (sep_reassoc_r hm3)
      have hlfCur1 : LiveFootprintH H3 (withRoots H3 S0 loc1) :=
        liveFootprintH_roots hlf0 hOS3.1 hnd3 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.denExpr_liveAny hdD3
          · simp only [loc0, List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | h2) | rfl
            · exact listRel_denLevel_liveAny hl hrelU3 x h1
            · exact listRel_denExpr_liveAny hl hrelF3 x h2
            · exact hheadL3
      refine cCall_intro (hInferCore (S := withRoots H3 S0 loc1) hlfCur1
        (sep_reassoc_r hm3) hdD3 hdBvr hpreD fun okDt dt errDt H4 m4 hb4 hm4 hdt => ?_)
      have hOS4b := ownedStateRetH_borrow hOS3 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb4
      have hde4 := hl.denExpr_mono_on hb4.1 (withRoots_closed H3 S0 loc1) (withRoots_left hSe) hde3
      have hdD4 := hl.denExpr_mono_on hb4.1 (withRoots_closed H3 S0 loc1)
        (withRoots_mem List.mem_cons_self) hdD3
      have hrelF4 := listRel_denExpr_mono_on hl hb4.1 (withRoots_closed H3 S0 loc1)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF3
      have hrelU4 := listRel_denLevel_mono_on hl hb4.1 (withRoots_closed H3 S0 loc1)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hp)))) hrelU3
      dsimp only
      by_cases hok : okDt = false
      · rw [ite_eq_left hok]
        exact framedDecOwned hl hext hlf0 (Or.inl hHeadLoc0) hm4 hOS4b fun H5 m5 _ hOS5 hm5 =>
          hCleanErr H5 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur errDt m5 hOS5
            hnoneF hnoneU (sep_reassoc_l hm5)
      · rw [ite_eq_right hok]
        obtain ⟨hfDt, dtE, Achk, dt', w, hddt, hdtBvr, _, htrDchk, htrDt, hADt, hdtW⟩ :=
          hdt (bool_ne_false hok)
        have hOS4 : OwnedStateH invBase S0 H0 H4 (dt :: loc1) :=
          ownedStateH_push_fresh (loc1 := []) (loc2 := loc1) hOS3 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) hfDt
        let loc2 := dt :: loc1
        have ⟨_, hnd4, hheadL4⟩ := invH_wf_sep hl hm4
        have hlfCur2 : LiveFootprintH H4 (withRoots H4 S0 loc2) :=
          liveFootprintH_roots hlf0 hOS4.1 hnd4 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hddt
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hl.denExpr_liveAny hdD4
              · simp only [loc0, List.mem_append, List.mem_singleton] at hx
                rcases hx with (h1 | h2) | rfl
                · exact listRel_denLevel_liveAny hl hrelU4 x h1
                · exact listRel_denExpr_liveAny hl hrelF4 x h2
                · exact hheadL4
        have hHead2 : withRoots H4 S0 loc2 head :=
          withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hHeadLoc0))
        refine framedEnsureSort hl hext hEnsureSort (S := withRoots H4 S0 loc2) hlfCur2 hHead2
          hm4 ⟨dtE, hddt, hdtBvr, htrDt⟩ hdtW
          (fun ec H5 m5 hb5 hm5 => ?_) (fun s1 uE u' H5 m5 hfS1 hm5 hds1 hlu hdeq => ?_)
        · have hOS5 := ownedStateRetH_borrow hOS4 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb5
          refine framedDecOwned hl hext hlf0 (Or.inl (List.mem_cons_of_mem _ hHeadLoc0)) hm5 hOS5
            fun H6 m6 _ hOS6 hm6 =>
              framedDecOwned hl hext hlf0 (Or.inl hHeadLoc0) hm6 hOS6 fun H7 m7 _ hOS7 hm7 =>
                hCleanErr H7 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m7 hOS7
                  hnoneF hnoneU (sep_reassoc_l hm7)
        · have hOS5 : OwnedStateH invBase S0 H0 H5 (s1 :: loc2) :=
            ownedStateH_push_fresh (loc1 := []) (loc2 := loc2) hOS4 (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) hfS1
          have hde5 := hl.denExpr_mono_on hfS1.1.1 (withRoots_closed H4 S0 loc2)
            (withRoots_left hSe) hde4
          have hdD5 := hl.denExpr_mono_on hfS1.1.1 (withRoots_closed H4 S0 loc2)
            (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdD4
          have hddt5 := hl.denExpr_mono_on hfS1.1.1 (withRoots_closed H4 S0 loc2)
            (withRoots_mem List.mem_cons_self) hddt
          have hrelF5 := listRel_denExpr_mono_on hl hfS1.1.1 (withRoots_closed H4 S0 loc2)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF4
          have hrelU5 := listRel_denLevel_mono_on hl hfS1.1.1 (withRoots_closed H4 S0 loc2)
            (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU4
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
          exact inferPiAfterSort_framed hl hext hlf0 hSe hCleanErr hOS5 hnoneF hnoneU hm5 hde5
            hdD5 hddt5 hds1 hrelF5 hrelU5 hlu htrD hAU hdomOrig hbodyBvr hnd hfrB hpeel hbodyPre
            fun H' head' eb fd' fc' ud' uc' fCB' uCB' fvPtrs' uPtrs' bs' m' hOS' hnf' hnu'
              hdisj' hSeb' hm' hdeb' hbvr' hnd' hfr' hrelF' hrelU' hpeel' hpre' =>
              ih H' head' eb fd' (fs + 1#64) fc' ud' (usz + 1#64) uc' fCB' uCB' bodyE fvPtrs'
                uPtrs' bs' m' (by simp [piDepth] at hlt; omega) hOS' hnf' hnu' hdisj' hSeb' hm'
                hdeb' hbvr' hnd' hfr' hrelF' hrelU' hpeel' hpre'
    · rw [ite_eq_right ht7]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := piPeel_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hpi⟩ := hE0Pi; rw [hpi] at hEq; subst hEq
        exact ht7 (hpiT nm d b bi rfl)
      exact inferPiExit_framed hl hext hlf0 hSh0 hrest hInferCore hEnsureSort hQ hOS hnoneF
        hnoneU hdisjFU (sep_reassoc_l hm1) hde hbvr hnd hfresh hrelF hrelU hpeel hbsNe hpre

public section

/-- **Hardened Framed Proof (`infer_pi_realizes`)**: walks `leanTcInferPiSpec`,
`leanTcInferPiLoop`, and `leanTcInferPiImaxLoop` end-to-end with exact `LkWorklistDropOomSafe`
RC ownership (`OwnedStateRetH`/`ConsumeToOwnedH`/`LctxPushOwnedH`), byte-capacity `capB`-tracked
`u64VecMem`, `CtorGetValid`, and `structLooseBVarRange = 0`! -/
theorem infer_pi_framed_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e0 io nm dom body bi m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e0 (.forallE nm dom body bi))
    (hbvr : (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.forallE nm dom body bi))
    (hInferCore : TcInferCoreHypH env lkenv tc rt invH invBase den Γc k lps)
    (hEnsureSort : TcEnsureSortHypH env lkenv tc invH invBase den Γc k lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H H' S r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferPiSpec]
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
  have hm1' : (invH H1 (allocMapAdd (allocMapAdd ext 0#64 0#64 0) 0#64 0#64 0) head
      ⟨vLCtxOfBinders (piBsV []) ++ Δ.entries⟩ lps k ⋆
      u64VecMem 0#64 0#64 0#64 0 [] ⋆ (u64VecMem 0#64 0#64 0#64 0 [] ⋆ F)) m1 := by
    have t1 := u64VecMem_empty_intro hm1
    rw [sep_assoc, sep_comm F] at t1
    have t2 := u64VecMem_empty_intro t1
    rw [sep_assoc, sep_comm (u64VecMem 0#64 0#64 0#64 0 [] ⋆ F), ← sep_assoc] at t2
    simpa [allocMapAdd_zero, piBsV, vLCtxOfBinders] using t2
  have hOS1 : OwnedStateH invBase S0 H H1 ([] ++ [] ++ [head]) :=
    ownedStateH_push_fresh (loc1 := []) (loc2 := []) (ownedStateH_refl invBase S0 H)
      (fun _ hp => hp) (fun _ hx => by cases hx) (hfr1 S0)
  have hde1 := hl.denExpr_mono_on hext1.1.to_on (heapClosed_true H) trivial hde
  exact ⟨piDepth (.forallE nm dom body bi) + 1,
    inferPiLoop_framed hl hmC hext hlf0 hSh0 hrest hInferCore hEnsureSort
      (fun ok r err H' m' hb' hm' hok =>
        hQ ok r err H' m' (borrowStepH_anti (fun _ => withRoots_left) hb') hm' fun h =>
          let ⟨hf, hp⟩ := hok h; ⟨freshOwnedH_anti (fun _ => withRoots_left) hf, hp⟩)
      ⟨nm, dom, body, bi, rfl⟩ (piDepth (.forallE nm dom body bi) + 1) H1 head e0 0#64 0#64 0#64
      0#64 0#64 0#64 0 0 (.forallE nm dom body bi) [] [] [] m1 (Nat.lt_succ_self _) hOS1
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h _ => (h rfl).elim) hSe0 hm1' hde1
      (by omega) .nil (fun _ h => by cases h) .nil .nil .nil
      (fun hio => by simpa [VLCtx.toVCtx, piBsV, vLCtxAnonOfBinders] using hpre hio)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_pi_framed_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpPi
