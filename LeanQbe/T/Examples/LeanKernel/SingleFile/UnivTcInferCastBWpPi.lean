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
# 19-Rule `IsDefEqCastB` Polymorphic-`Frame` `infer_pi` Proof (`UnivTcInferCastBWpPi`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` proof of `leanTcInferPiSpec`,
`leanTcInferPiLoop`, and `leanTcInferPiImaxLoop` directly on 19-rule `IsDefEqCastB`, `TrExprCastB`,
`TcCheckRuleCastB19`, `LkExprLevelsBound`/`LkExprSortBound`, `TcInferCastBMeta`, polymorphic
`Frame : Type`, literal `LiveExprIn`/`LiveLevelIn` (ZERO `toLevelEquivHeapDen` wrapper!), and
`SF-C2`-aligned `LiveFootprint`/`BorrowStepH`/`FreshOwnedH`/`OwnedStateRetC`/`ConsumeToOwnedC`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpPi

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
    throwError "SingleFile.UnivTcInferCastBWpPi leaked arch imports: {arch.toList}"

local macro "ecallP" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem frUpd_swap_vecs {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    {H Fr ext head A B C Δ lps k m}
    (h : invH H (hl.frUpd Fr ext head (A ⋆ (B ⋆ C))) Δ lps k m) :
    invH H (hl.frUpd Fr ext head (B ⋆ (A ⋆ C))) Δ lps k m :=
  hl.invH_frUpd_congr (fun _ hm => by
    rw [← sep_assoc, sep_comm A B, sep_assoc] at hm; exact hm) h

private abbrev PiB := LkName × LkName × LkExpr × LkBinderInfo × VExpr × LkLevel × VLevel
private def piBsV (bs : List PiB) : List (LkName × VLocalDecl) :=
  bs.map fun x => (x.1, .vlam x.2.2.2.2.1)
private def piFvs (bs : List PiB) : List LkExpr := bs.map fun x => .fvar x.1
private def piUsE (bs : List PiB) : List LkLevel := bs.map fun x => x.2.2.2.2.2.1
private def piUsV (bs : List PiB) : List VLevel := bs.map fun x => x.2.2.2.2.2.2
private def piDepth : LkExpr → Nat
  | .forallE _ _ b _ => piDepth b + 1
  | _ => 0

private inductive PiPeelC (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ0 : VLCtx) (e0E : LkExpr) :
    List PiB → LkExpr → Prop where
  | nil : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E [] e0E
  | snoc {bs : List PiB} {fid nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {A' : VExpr} {uE : LkLevel} {u' : VLevel} :
      PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs (.forallE nm domE bodyE bi) →
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ domE A' →
      uE.DepthBounded →
      lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v) →
      InBound (u'.eval v + 1) →
      HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) A' (.sort u') →
      PiPeelC InBound bud env oc lkenv lps v Δ0 e0E
        (bs ++ [(fid, nm, domE.instantiatePure 0 (piFvs bs) true, bi, A', uE, u')]) bodyE

private theorem piPeelC_nil_eq {InBound bud env oc lkenv lps v Δ0 e0E eE}
    (h : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E [] eE) : eE = e0E := by
  generalize hbs : ([] : List PiB) = bs at h
  cases h with | nil => rfl | snoc => exact absurd (List.append_eq_nil_iff.mp hbs.symm).2 (by simp)

private theorem piPeelC_us_valid {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hp : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ (j : Nat) (hj : j < (piUsE bs).length),
      (piUsE bs)[j].DepthBounded ∧ ∃ u', lkLevelToVLevel lps (piUsE bs)[j] = some u' := by
  induction hp with
  | nil => intro _ hj; cases hj
  | @snoc bs fid nm domE bodyE bi A' uE u' _ _ hdb hlu _ _ _ ih =>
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
      rw [hget]; exact ⟨hdb, u', hlu⟩

private theorem piPeelC_wrap {InBound bud env oc lkenv lps v Δ0 e0E bs eE}
    (hIB : InBoundWf InBound) (hp : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) :
    ∀ {e' uBodyE uBody'},
      TrExprCastB InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' →
      lkLevelToVLevel lps uBodyE = some uBody' →
      InBound (uBody'.eval v) →
      InBound (uBody'.eval v + 1) →
      HasTypeCastB InBound bud env oc lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' (.sort uBody') →
      ∃ e0', TrExprCastB InBound bud env oc lkenv lps v Δ0 e0E e0' ∧
        lkLevelToVLevel lps ((piUsE bs).foldr LkLevel.imax uBodyE) =
          some ((piUsV bs).foldr VLevel.imax uBody') ∧
        InBound (((piUsV bs).foldr VLevel.imax uBody').eval v) ∧
        InBound (((piUsV bs).foldr VLevel.imax uBody').eval v + 1) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx e0'
          (.sort ((piUsV bs).foldr VLevel.imax uBody')) ∧
        (∀ x tl, bs = x :: tl → ∃ b0 b0',
          e0E = .forallE x.2.1 x.2.2.1 b0 x.2.2.2.1 ∧
          TrExprCastB InBound bud env oc lkenv lps v Δ0 x.2.2.1 x.2.2.2.2.1 ∧
          TrExprCastB InBound bud env oc lkenv lps v (Δ0.pushLam none x.2.2.2.2.1) b0 b0' ∧
          lkLevelToVLevel lps x.2.2.2.2.2.1 = some x.2.2.2.2.2.2 ∧
          lkLevelToVLevel lps ((piUsE tl).foldr LkLevel.imax uBodyE) =
            some ((piUsV tl).foldr VLevel.imax uBody') ∧
          InBound (x.2.2.2.2.2.2.eval v) ∧
          InBound (((piUsV tl).foldr VLevel.imax uBody').eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx x.2.2.2.2.1
            (.sort x.2.2.2.2.2.2) ∧
          HasTypeCastB InBound bud env oc lps.length v (x.2.2.2.2.1 :: Δ0.toVCtx) b0'
            (.sort ((piUsV tl).foldr VLevel.imax uBody'))) := by
  induction hp with
  | nil =>
    intro e' uBodyE uBody' htr hlu hBuB hBuBS hT
    exact ⟨e', by simpa [piBsV, vLCtxAnonOfBinders] using htr,
      by simpa [piUsE, piUsV] using hlu,
      by simpa [piUsV] using hBuB, by simpa [piUsV] using hBuBS,
      by simpa [VLCtx.toVCtx, piBsV, vLCtxAnonOfBinders, piUsV] using hT, fun _ _ h => by cases h⟩
  | @snoc bs fid nm domE bodyE bi A' uE u' hprev hdomOrig _ hlu hBu' hBu'S hAT ih =>
    intro e' uBodyE uBody' htr hluB hBuB hBuBS hT
    have hctx : vLCtxAnonOfBinders (piBsV (bs ++ [(fid, nm,
        domE.instantiatePure 0 (piFvs bs) true, bi, A', uE, u')])) ++ Δ0.entries =
        (none, .vlam A') :: (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries) := by
      simp [piBsV, vLCtxAnonOfBinders, List.reverse_append]
    rw [hctx] at htr hT
    have hluIm : lkLevelToVLevel lps (.imax uE uBodyE) = some (.imax u' uBody') := by
      simp [lkLevelToVLevel, hlu, hluB]
    have hBuIm : InBound ((VLevel.imax u' uBody').eval v) := inBound_imax hIB hBu' hBuB
    have hBuImS : InBound ((VLevel.imax u' uBody').eval v + 1) :=
      inBound_imax_succ hIB hBu'S hBuBS
    obtain ⟨e0', htr0, hlu0, hB0, hB0S, h0T, hhd⟩ :=
      ih (.forallE hdomOrig htr) hluIm hBuIm hBuImS (.forallEDF hBu' hBuB hAT hT)
    have hfE : ∀ (xs : List LkLevel),
        (xs ++ [uE]).foldr LkLevel.imax uBodyE = xs.foldr LkLevel.imax (.imax uE uBodyE) :=
      fun xs => by simp [List.foldr_append]
    have hfV : ∀ (xs : List VLevel),
        (xs ++ [u']).foldr VLevel.imax uBody' = xs.foldr VLevel.imax (.imax u' uBody') :=
      fun xs => by simp [List.foldr_append]
    refine ⟨e0', htr0, by simpa [piUsE, piUsV, List.map_append, hfE, hfV] using hlu0,
      by simpa [piUsV, List.map_append, hfV] using hB0,
      by simpa [piUsV, List.map_append, hfV] using hB0S,
      by simpa [piUsV, List.map_append, hfV] using h0T, fun x tl hcons => ?_⟩
    cases bs with
    | nil =>
      have he0Eq := (piPeelC_nil_eq hprev).symm
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hd0 : domE.instantiatePure 0 (piFvs []) true = domE := lkExpr_instantiatePure_nil _ _ _
      simp only [piBsV, vLCtxAnonOfBinders, List.map_nil, List.reverse_nil,
        List.nil_append] at hdomOrig hAT htr hT
      exact ⟨bodyE, e', by rw [hd0, he0Eq], by simpa [hd0] using hdomOrig, htr, hlu,
        by simpa [piUsE, piUsV] using hluB, hBu', by simpa [piUsV] using hBuB,
        by simpa [VLCtx.toVCtx] using hAT,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, piUsV] using hT⟩
    | cons y rest =>
      simp only [List.cons_append, List.cons.injEq] at hcons; rcases hcons with ⟨rfl, rfl⟩
      obtain ⟨b0, b0', he0, hd0, hb0, hlu0', hluT, hB0', hBT, h0, hb0T⟩ := hhd y rest rfl
      exact ⟨b0, b0', he0, hd0, hb0, hlu0',
        by simpa [piUsE, piUsV, List.map_append, hfE, hfV] using hluT,
        hB0', by simpa [piUsV, List.map_append, hfV] using hBT, h0,
        by simpa [piUsV, List.map_append, hfV] using hb0T⟩

private theorem inferPiImaxLoop_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 Fr ext head P k Δ lps ud usz uc uPtrs usE uBodyE tail} {uCapB : Nat}
    {S0 : BitVec 64 → Prop}
    {onDone : BitVec 64 → Mem 64 → Prop} {onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hUsub : ∀ u ∈ uPtrs, u ∈ tail)
    (hvalidU : ∀ (j : Nat) (hj : j < usE.length),
      usE[j].DepthBounded ∧ ∃ u', lkLevelToVLevel lps usE[j] = some u')
    (hErr : ∀ rl ec H' m', OwnedStateC S0 H0 H' (rl :: tail) →
      invH H' (hl.frUpd Fr ext head (u64VecMem ud usz uc uCapB uPtrs ⋆ P)) Δ lps k m' →
      onErr rl ec m')
    (hDone : ∀ rLvl wE w' H' m', OwnedStateC S0 H0 H' (rLvl :: tail) →
      invH H' (hl.frUpd Fr ext head (u64VecMem ud usz uc uCapB uPtrs ⋆ P)) Δ lps k m' →
      LiveLevelIn H' rLvl wE → wE.DepthBounded → lkLevelToVLevel lps wE = some w' →
      (∀ ρ, wE.eval ρ = (usE.foldr LkLevel.imax uBodyE).eval ρ) → onDone rLvl m') :
    ∀ (n : Nat) (H : LkHeapMap) (i rLvl : BitVec 64) (wE : LkLevel) (w' : VLevel) (m : Mem 64),
      i.toNat < n → i.toNat ≤ uPtrs.length → OwnedStateC S0 H0 H (rLvl :: tail) →
      (∀ x ∈ tail, LkLiveObjAtH H x) →
      invH H (hl.frUpd Fr ext head (u64VecMem ud usz uc uCapB uPtrs ⋆ P)) Δ lps k m →
      ListRel (LiveLevelIn H) uPtrs usE → LiveLevelIn H rLvl wE → wE.DepthBounded →
      lkLevelToVLevel lps wE = some w' →
      (∀ ρ, wE.eval ρ = ((usE.drop i.toNat).foldr LkLevel.imax uBodyE).eval ρ) →
      leanTcInferPiImaxLoop Γc rt tc st ud onDone onErr n i rLvl m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i rLvl wE w' m hlt hle hOS htailL hm hrelU hdw hwDb hlw heval
    dsimp only [leanTcInferPiImaxLoop]
    by_cases hgt : (0#64 : BitVec 64).ult i = true
    · rw [ite_eq_left hgt]
      have hiPos : 0 < i.toNat := BitVec.ult_iff_toNat_lt.mp hgt
      have hi'Nat : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ i.toNat; omega))]; rfl
      have hltU : (i - 1#64).toNat < uPtrs.length := by omega
      have hltE : (i - 1#64).toNat < usE.length := by rw [← listRel_length hrelU]; exact hltU
      refine castB_rd64 (hl.inv_ptrs hm).2.2.1 (castB_vec_rd64 hl hm hltU ?_)
      have hdUi : LiveLevelIn H uPtrs[(i - 1#64).toNat] usE[(i - 1#64).toNat] :=
        listRel_getElem hrelU hltU hltE
      obtain ⟨huiDb, ui', hui'⟩ := hvalidU (i - 1#64).toNat hltE
      have hndH := (hl.invH_wf hm).2.1
      have hfpCur : LiveFootprint H (withRootsC H S0 (rLvl :: tail)) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ liveLevelIn_liveObjAtH hdw) (htailL x)
      ecallP hext hl.levelMkIMax_ok H (withRootsC H S0 (rLvl :: tail)) _ Δ lps k
        uPtrs[(i - 1#64).toNat] rLvl usE[(i - 1#64).toNat] wE ui' w' m _ hfpCur hm hdUi hdw
        huiDb hwDb hui' hlw fun nxtRaw H1 m1 hb1 hm1 hnxt => ?_
      have hOS1b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb1
      have htailL1 : ∀ x ∈ tail, LkLiveObjAtH H1 x := fun x hx =>
        lkLiveObjAtH_mono_on hb1.1 (withRootsC_mem (List.mem_cons_of_mem _ hx)) (htailL x hx)
      have hrelU1 := listRel_liveLevel_mono_on hb1.1 (withRootsC_closed H S0 (rLvl :: tail))
        (fun p hp => withRootsC_mem (List.mem_cons_of_mem _ (hUsub p hp))) hrelU
      refine castBAdoptExpr hl hext hm1
        (fun ec H2 m2 hext2 hm2 => hErr rLvl ec H2 m2 (ownedStateRetC_heapExt hOS1b hext2) hm2)
        fun hnxt0 => ?_
      obtain ⟨hfNxt, wE', w'', hdw', hw'Db, hlw', hev'⟩ := hnxt hnxt0
      have hOS1 : OwnedStateC S0 H0 H1 (rLvl :: nxtRaw :: tail) :=
        ownedStateC_push_fresh (loc1 := [rLvl]) (loc2 := tail) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfNxt
      refine castBDecOwned hl hext hfp0 hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hdw'2 := liveLevelIn_mono_on hle2 (withRootsC_closed H1 S0 _)
        (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdw'
      have htailL2 : ∀ x ∈ tail, LkLiveObjAtH H2 x := fun x hx =>
        lkLiveObjAtH_mono_on hle2
          (withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL1 x hx)
      have hrelU2 := listRel_liveLevel_mono_on hle2 (withRootsC_closed H1 S0 _)
        (fun p hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (hUsub p hp))))
        hrelU1
      have hdrop : usE.drop (i - 1#64).toNat = usE[(i - 1#64).toNat]'hltE :: usE.drop i.toNat := by
        have h1 := List.drop_eq_getElem_cons hltE
        rw [show (i - 1#64).toNat + 1 = i.toNat by omega] at h1; exact h1
      exact ih H2 (i - 1#64) nxtRaw wE' w'' m2 (by omega) (by omega) hOS2 htailL2 hm2 hrelU2
        hdw'2 hw'Db hlw' fun ρ => by
          rw [hev' ρ, hdrop, List.foldr_cons]; simp [LkLevel.eval, heval ρ]
    · rw [ite_eq_right hgt]
      have hi0 : i.toNat = 0 := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hgt))
        change ¬ (0 < i.toNat) at h; omega
      exact hDone rLvl wE w' H m hOS hm hdw hwDb hlw (by simpa [hi0] using heval)

private theorem inferPiExit_castB {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) (hext : ExtSub Γext Γc)
    {H0 H Fr head k Δ0 lps sn io e0E e fd fs fc ud usz uc eE fvPtrs uPtrs bs m}
    {fCapB uCapB : Nat} {S0 : BitVec 64 → Prop} {Q : Post tExpE}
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
    (hOS : OwnedStateC S0 H0 H (uPtrs ++ fvPtrs ++ [head]))
    (hnoneF : fc ≠ 0#64 → hl.extOf Fr fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd (hl.extOf Fr) fd fc fCapB ud = none)
    (_hdisjFU : fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud)
    (hm : invH H (hl.frUpd Fr (allocMapAdd (allocMapAdd (hl.extOf Fr) fd fc fCapB) ud uc uCapB)
      head (u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ emp)))
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k m)
    (hde : LiveExprIn H e eE) (hbvr : eE.structLooseBVarRange ≤ bs.length)
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 eE)
    (hrelF : ListRel (LiveExprIn H) fvPtrs (piFvs bs))
    (hrelU : ListRel (LiveLevelIn H) uPtrs (piUsE bs))
    (hpeel : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE) (hbsNe : bs ≠ [])
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ io eE) :
    let sh := hl.headOf Fr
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
                ∃ k : Nat, leanTcInferPiImaxLoop Γc rt tc st ud
                  (fun rLvl => cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, rLvl, ()) (fun resRaw =>
                    mAdoptExpr Γc tc resRaw
                      (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
                      (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
                  (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ()))
                    k fs sl m3))) m2))) m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
  let loc0 := uPtrs ++ fvPtrs ++ [head]
  have hndV : ((piBsV bs).map Prod.fst).Nodup := by
    simpa [piBsV, List.map_map, Function.comp_def] using hnd
  have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
  have hrelFLen : fvPtrs.length = bs.length := by simpa [piFvs] using listRel_length hrelF
  have hrelULen : uPtrs.length = bs.length := by simpa [piUsE] using listRel_length hrelU
  have hCleanErr : ∀ H' ec m', OwnedStateC S0 H0 H' loc0 →
      invH H' (hl.frUpd Fr (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ emp)))
        Δcur lps k m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
    fun H' ec m' hOS' hm' =>
      castBObjVecFreeOwned hl hext hfp0 hnoneU (frUpd_swap_vecs hl hm')
        (by simpa [loc0, List.append_assoc] using hOS') fun H1 m1 _ hOS1 hm1 =>
          castBObjVecFreeOwned hl hext hfp0 hnoneF hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
            castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm2 hOS2 fun H3 m3 _ hOS3 hm3 =>
              hQ false 0#64 ec H3 m3 (ownedStateC_to_borrow hOS3) (hl.invH_frUpd_id.mp hm3)
                fun hc => by cases hc
  have hndH := (hl.invH_wf hm).2.1
  have hheadL := hl.invH_frUpd_head_live hm
  have hfpCur0 : LiveFootprint H (withRootsC H S0 loc0) :=
    liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx => by
      simp only [loc0, List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | h2) | rfl
      · exact listRel_liveLevel_liveObjAt hrelU x h1
      · exact listRel_liveExpr_liveObjAt hrelF x h2
      · exact hheadL
  refine castBInstRev0 hl hext hfpCur0 hm hde hrelF hfsLen fun bRaw H2 m2 hb2 hm2 hbRaw => ?_
  have hOS2b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
    (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb2
  have hrelF2 := listRel_liveExpr_mono_on hb2.1 (withRootsC_closed H S0 loc0)
    (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_right _ hp))) hrelF
  have hrelU2 := listRel_liveLevel_mono_on hb2.1 (withRootsC_closed H S0 loc0)
    (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrelU
  refine castBAdoptExpr hl hext hm2
    (fun ec H3 m3 hext3 hm3 => hCleanErr H3 ec m3 (ownedStateRetC_heapExt hOS2b hext3) hm3)
    fun hbRaw0 => ?_
  let bE := eE.instantiatePure 0 (piFvs bs) true
  obtain ⟨hfB2, hdB2⟩ := hbRaw hbRaw0
  have hOS2 : OwnedStateC S0 H0 H2 (bRaw :: loc0) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) hfB2
  have hbBvr : bE.structLooseBVarRange = 0 := by
    have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst) (e := eE) (off := 0)
      (by simpa using hbvr)
    have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
      simp [piFvs, List.map_map, Function.comp_def]
    rw [hf] at h; exact Nat.le_zero.mp h
  have hpreB : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur io bE := by
    have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
      simp [piFvs, List.map_map, Function.comp_def]
    refine ⟨fun hio => ?_, fun hio => ?_⟩
    · simpa [bE, hf] using lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) (hpre.1 hio)
    · obtain ⟨⟨e', T, htrE, hET⟩, hSB⟩ := hpre.2 hio
      have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfresh q hq)
        (by simpa [piBsV] using hbvr) htrE
      refine ⟨⟨e', T, by simpa [Δcur, bE, piBsV, piFvs, List.map_map, Function.comp_def] using h,
        by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hET⟩, ?_⟩
      simpa [bE, hf] using lkExprSortBound_instFVars (ids := bs.map Prod.fst) hSB
  let loc1 := bRaw :: loc0
  have hnd2 := (hl.invH_wf hm2).2.1
  have hheadL2 := hl.invH_frUpd_head_live hm2
  have hfpCur1 : LiveFootprint H2 (withRootsC H2 S0 loc1) :=
    liveFootprint_withRootsC hfp0 hOS2.1 hnd2 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveExprIn_liveObjAtH hdB2
      · simp only [loc0, List.mem_append, List.mem_singleton] at hx
        rcases hx with (h1 | h2) | rfl
        · exact listRel_liveLevel_liveObjAt hrelU2 x h1
        · exact listRel_liveExpr_liveObjAt hrelF2 x h2
        · exact hheadL2
  refine cCall_intro (hInferCore (S0 := withRootsC H2 S0 loc1) (fun _ hc => by cases hc)
    hm2 hfpCur1 (withRootsC_mem List.mem_cons_self) hdB2 (fun _ => hbBvr) hpreB
    fun okBt bt errBt H3 m3 hb3 hm3 hbt => ?_)
  have hOS3b := ownedStateRetC_borrow hOS2 (fun _ => withRootsC_left)
    (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb3
  have hdB3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (withRootsC_mem List.mem_cons_self) hdB2
  have hrelF3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF2
  have hrelU3 := listRel_liveLevel_mono_on hb3.1 (withRootsC_closed H2 S0 loc1)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ hp)))) hrelU2
  dsimp only
  by_cases hok : okBt = false
  · rw [ite_eq_left hok]
    exact castBDecOwned hl hext hfp0 hm3 hOS3b fun H4 m4 _ hOS4 hm4 =>
      hCleanErr H4 errBt m4 hOS4 hm4
  · rw [ite_eq_right hok]
    obtain ⟨hfBt, btE, e', bt', w, hdbt, hbtBvr, _, htrB, htrBt, he'Bt, hBw, hbtW⟩ :=
      hbt (bool_ne_false hok)
    have hOS3 : OwnedStateC S0 H0 H3 (bt :: loc1) :=
      ownedStateC_push_fresh (loc1 := []) (loc2 := loc1) hOS2 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) hfBt
    let loc2 := bt :: loc1
    have hnd3 := (hl.invH_wf hm3).2.1
    have hheadL3 := hl.invH_frUpd_head_live hm3
    have hfpCur2 : LiveFootprint H3 (withRootsC H3 S0 loc2) :=
      liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hdbt
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdB3
          · simp only [loc0, List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | h2) | rfl
            · exact listRel_liveLevel_liveObjAt hrelU3 x h1
            · exact listRel_liveExpr_liveObjAt hrelF3 x h2
            · exact hheadL3
    refine castBEnsureSort hl hext hEnsureSort (S := withRootsC H3 S0 loc2) hfpCur2
      (withRootsC_mem List.mem_cons_self)
      (Or.inr (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
      hm3 ⟨btE, hdbt, hbtBvr, htrBt⟩ hBw hbtW
      (fun ec H4 m4 hb4 hm4 => ?_) (fun s uBodyE uBody' H4 m4 hfS hm4 hds hluB hBuB hdeq => ?_)
    · have hOS4 := ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb4
      refine castBDecOwned hl hext hfp0 hm4 hOS4 fun H5 m5 _ hOS5 hm5 =>
        castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 _ hOS6 hm6 =>
          hCleanErr H6 ec m6 hOS6 hm6
    · have hOS4 : OwnedStateC S0 H0 H4 (s :: loc2) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS3 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfS
      have hdbt4 := liveExprIn_mono_on hfS.1.1 (withRootsC_closed H3 S0 loc2)
        (withRootsC_mem List.mem_cons_self) hdbt
      have hdB4 := liveExprIn_mono_on hfS.1.1 (withRootsC_closed H3 S0 loc2)
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdB3
      have hrelF4 := listRel_liveExpr_mono_on hfS.1.1 (withRootsC_closed H3 S0 loc2)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF3
      have hrelU4 := listRel_liveLevel_mono_on hfS.1.1 (withRootsC_closed H3 S0 loc2)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU3
      ecallP hext hl.ctorGet_ok H4 _ Δcur lps k s (.sort uBodyE) 0#32 m4 _ hm4 hds rfl
        fun sl m5 hm5 hclSl hsl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdSl4 : LiveLevelIn H4 sl uBodyE := hsl rfl uBodyE rfl
      have hBodyDb : uBodyE.DepthBounded := by obtain ⟨_, _, _, hdb⟩ := hds; exact hdb
      let tail := s :: loc2
      have hfp4 : LiveFootprint H4 (withRootsC H4 S0 tail) := by
        simpa [tail] using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm5).2.1 hOS4
      ecallP hext hl.inc_ok H4 (withRootsC H4 S0 tail) _ Δcur lps k sl m5 _ hm5 hfp4
        (liveLevelIn_liveObjAtH hdSl4) fun H6 m6 hb6 hfrSl hm6 => ?_
      have hOS6 : OwnedStateC S0 H0 H6 (sl :: tail) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := tail) hOS4 (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfrSl
      have hds6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (withRootsC_mem List.mem_cons_self) hds
      have hdbt6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdbt4
      have hdB6 := liveExprIn_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdB4
      have hdSl6 := liveLevelIn_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (hclSl _ (withRootsC_closed H4 S0 tail) (withRootsC_mem List.mem_cons_self)) hdSl4
      have hrelF6 := listRel_liveExpr_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hp)))))) hrelF4
      have hrelU6 := listRel_liveLevel_mono_on hb6.1 (withRootsC_closed H4 S0 tail)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))))) hrelU4
      have htrOrig : TrExprCastB InBound bud env oc lkenv lps v
          ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ eE e' := by
        have habs := trExprCastB_abstract_fvars hndV hbBvr htrB
        have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := eE) (off := 0)
          (by simpa using hbvr) (fun id hid => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfresh p hp)
        have hf1 : (piBsV bs).map (fun p => LkExpr.fvar p.1) = piFvs bs := by
          simp [piBsV, piFvs, List.map_map, Function.comp_def]
        have hf2 : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
      have hBuBS : InBound (uBody'.eval v + 1) := hmI.sort_inv (IsDefEqCastB.refl_r hdeq)
      have he'U : HasTypeCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) e' (.sort uBody') := by
        have h : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx e' (.sort uBody') :=
          .defeq hBw hdeq he'Bt
        simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using h
      obtain ⟨e0', htr0, hluAll, _, hBAllS, h0T, hhd⟩ :=
        piPeelC_wrap hmI.inBound_wf hpeel htrOrig hluB hBuB hBuBS he'U
      have hCleanTail : ∀ rl H' m' (res : Tup Val tExpE) (ret : Option (BitVec 64)),
          OwnedStateRetC S0 H0 H' (rl :: tail) ret →
          (res.1 = true → ret = some res.2.1) →
          invH H' (hl.frUpd Fr (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud uc uCapB) head
            (u64VecMem ud usz uc uCapB uPtrs ⋆ (u64VecMem fd fs fc fCapB fvPtrs ⋆ emp)))
            Δcur lps k m' →
          (∀ Hfin, LkHeapLeOn (withRootsC H' S0 ret.toList) H' Hfin →
            res.1 = true →
            TcInferPostCastB19 InBound bud env oc lkenv lps v Hfin Δ0 e0E res.2.1) →
          cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt bRaw
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))))))) m' :=
        fun rl H' m' ⟨ok, rv, err, ⟨⟩⟩ ret hOS' hretEq hm' hpostFn => by
          refine castBDecOwned hl hext hfp0 hm' hOS' fun Ha ma hlea hOSa hma =>
            castBDecOwned hl hext hfp0 hma hOSa fun Hb mb hleb hOSb hmb =>
              castBDecOwned hl hext hfp0 hmb hOSb fun Hc mc hlec hOSc hmc =>
                castBDecOwned hl hext hfp0 hmc hOSc fun Hd md hled hOSd hmd =>
                  castBObjVecFreeOwned hl hext hfp0 hnoneU hmd
                    (by simpa [loc0, List.append_assoc] using hOSd) fun He me hlee hOSe hme =>
                    castBObjVecFreeOwned hl hext hfp0 hnoneF hme hOSe fun Hf mf hlef hOSf hmf =>
                      castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hmf hOSf
                        fun Hg mg hleg hOSg hmg => ?_
          have hlift : ∀ {Hx Hy xs},
              LkHeapLeOn (withRootsC Hx S0 (xs ++ ret.toList)) Hx Hy →
              LkHeapLeOn (withRootsC Hx S0 ret.toList) Hx Hy := fun h =>
            h.anti fun _ hp => heapReach_monoC (fun _ hr =>
              hr.elim Or.inl fun h2 => Or.inr (List.mem_append_right _ h2)) hp
          have hleA := hlift hlea; have hleB := hlift hleb; have hleC := hlift hlec
          have hleD := hlift hled; have hleE := hlift hlee; have hleF := hlift hlef
          have hleAB := hleA.trans
            (hleB.anti fun _ hp => heapReach_fwd_of_leOn hleA (fun _ x => x) hp)
          have hleAC := hleAB.trans
            (hleC.anti fun _ hp => heapReach_fwd_of_leOn hleAB (fun _ x => x) hp)
          have hleAD := hleAC.trans
            (hleD.anti fun _ hp => heapReach_fwd_of_leOn hleAC (fun _ x => x) hp)
          have hleAE := hleAD.trans
            (hleE.anti fun _ hp => heapReach_fwd_of_leOn hleAD (fun _ x => x) hp)
          have hleAF := hleAE.trans
            (hleF.anti fun _ hp => heapReach_fwd_of_leOn hleAE (fun _ x => x) hp)
          have hleAll : LkHeapLeOn (withRootsC H' S0 ret.toList) H' Hg :=
            hleAF.trans (hleg.anti fun _ hp => heapReach_fwd_of_leOn hleAF (fun _ x => x) hp)
          refine hQ ok rv err Hg mg ⟨hOSg.1, hOSg.2.1⟩ (hl.invH_frUpd_id.mp hmg) fun hok => ?_
          have ⟨hwfg, hndg, _⟩ := hl.invH_wf hmg
          have hretSome := hretEq hok
          subst hretSome
          exact ⟨ownedStateRetC_finish hfp0 hwfg hndg hOSg, hpostFn Hg hleAll hok⟩
      have hdropEmpty : (piUsE bs).drop fs.toNat = [] := by
        rw [List.drop_eq_nil_iff]; simp [piUsE]; omega
      have hheadL6 := hl.invH_frUpd_head_live hm6
      have htailL6 : ∀ x ∈ tail, LkLiveObjAtH H6 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact liveExprIn_liveObjAtH hds6
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdbt6
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact liveExprIn_liveObjAtH hdB6
            · simp only [loc0, List.mem_append, List.mem_singleton] at hx
              rcases hx with (h1 | h2) | rfl
              · exact listRel_liveLevel_liveObjAt hrelU6 x h1
              · exact listRel_liveExpr_liveObjAt hrelF6 x h2
              · exact hheadL6
      refine ⟨fs.toNat + 1, inferPiImaxLoop_castB hl hext hfp0
        (fun u hu => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hu)))))
        (piPeelC_us_valid hpeel)
        (fun rl ec H' m' hOS' hm' =>
          hCleanTail rl H' m' (false, 0#64, ec, ()) none hOS' (fun hc => by cases hc) hm'
            fun _ _ hc => by cases hc)
        (fun rLvl wE w' H7 m7 hOS7 hm7 hdw7 hwDb7 hlw7 heval => ?_)
        (fs.toNat + 1) H6 fs sl uBodyE uBody' m6 (Nat.lt_succ_self _) (by omega) hOS6 htailL6
        (frUpd_swap_vecs hl hm6) hrelU6 hdSl6 hBodyDb hluB (fun _ => by rw [hdropEmpty]; rfl)⟩
      have ⟨hwf7, hnd7, _⟩ := hl.invH_wf hm7
      have hDropLvl : LkDecDropSafe H7 (withRootsC H7 S0 tail) rLvl := by
        simpa [tail, loc2, loc1, loc0, List.append_assoc] using
          ownedStateRetC_head_dropSafe hfp0 hwf7 hnd7 hOS7
      ecallP hext hl.mkSort_ok H7 (withRootsC H7 S0 tail) _ Δcur lps k rLvl wE m7 _ hm7 hdw7 hwDb7
        hDropLvl fun resRaw H8 m8 hm8 hoom8 hres8 => ?_
      dsimp only [mAdoptExpr]
      by_cases hres0 : resRaw = 0#64
      · rw [ite_eq_left hres0]
        have ⟨hwf8, hnd8, _⟩ := hl.invH_wf hm8
        have hOS8 := ownedStateRetC_pop_dec hwf7 hnd7 hwf8 hnd8 hOS7
          (by simpa [tail, loc2, loc1, loc0, List.append_assoc] using hoom8 hres0)
        exact castBFail hl hext hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H9 m9 hext9 hm9 =>
            hCleanTail 1#64 H9 m9 (false, 0#64, ec, ()) none
              (ownedStateRetC_push_scalar (loc1 := []) (loc2 := tail) (o := 1#64)
                (Or.inr (by decide)) (ownedStateRetC_heapExt hOS8 hext9))
              (fun hc => by cases hc) hm9 fun _ _ hc => by cases hc
      · rw [ite_eq_right hres0]
        obtain ⟨hc8, hdSort8⟩ := hres8 hres0
        have hOS8 : OwnedStateRetC S0 H0 H8 tail (some resRaw) :=
          ownedStateC_consume_to_ret (consumed := [rLvl]) (rest := tail) hOS7
            (fun _ => withRootsC_left) (fun _ => withRootsC_mem) hc8
        have hOS8s := ownedStateRetC_push_scalar (loc1 := []) (loc2 := tail)
          (o := 1#64) (Or.inr (by decide)) hOS8
        refine hCleanTail 1#64 H8 m8 (true, resRaw, 0#32, ()) (some resRaw) hOS8s (fun _ => rfl)
          hm8 fun Hfin hleRes _ => ?_
        have hdResFin := liveExprIn_mono_on hleRes (withRootsC_closed H8 S0 [resRaw])
          (withRootsC_mem List.mem_cons_self) hdSort8
        have heqv : VLevel.Equiv ((piUsV bs).foldr VLevel.imax uBody') w' :=
          lkLevelToVLevel_eval_equiv hluAll hlw7 fun ρ => (heval ρ).symm
        have hBw'S : InBound (w'.eval v + 1) := by rw [← heqv v]; exact hBAllS
        have h0Tw' : HasTypeCastB InBound bud env oc lps.length v Δ0.toVCtx e0' (.sort w') :=
          HasTypeCastB.sort_equiv h0T (lkLevelToVLevel_wf hluAll) (lkLevelToVLevel_wf hlw7)
            heqv hBAllS
        cases hcons : bs with
        | nil => exact absurd hcons hbsNe
        | cons x tl =>
          obtain ⟨b0, b0', he0, hd0, htrB0, hlu0, hluT, hBu0, hBuT, hD0T, hb0T⟩ := hhd x tl hcons
          refine ⟨.sort wE, e0', .sort w', .succ w', hdResFin, rfl, ?_, htr0, .sort hlw7,
            h0Tw', hBw'S, HasTypeCastB.sort (lkLevelToVLevel_wf hlw7) hBw'S⟩
          rw [he0]
          exact .forallE hd0 htrB0 hlu0 hluT hlw7 (by simpa [hcons, piUsV] using heqv)
            hBu0 hBuT (by simpa [hcons, piUsV] using hBAllS) hD0T hb0T

private theorem inferPiAfterSort_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H5 Fr head k Δ0 lps sn io e0E e fd fs fc ud usz uc nm domE bodyE bi
      dRaw dt dtE s1 uE u' A' fvPtrs uPtrs bs m5 n} {fCapB uCapB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSe : S0 e)
    (hCleanErr : ∀ H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m',
      OwnedStateC S0 H0 H' (up ++ fp ++ [head']) →
      (cf1 ≠ 0#64 → hl.extOf Fr f1 = none) →
      (c1 ≠ 0#64 → allocMapAdd (hl.extOf Fr) f1 cf1 fCB u1 = none) →
      invH H' (hl.frUpd Fr (allocMapAdd (allocMapAdd (hl.extOf Fr) f1 cf1 fCB) u1 c1 uCB) head'
        (u64VecMem f1 sf1 cf1 fCB fp ⋆ (u64VecMem u1 s1 c1 uCB up ⋆ emp))) Δ' lps k m' →
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc (hl.headOf Fr) sn (fun m'' => Q (false, 0#64, ec, ()) m'')))
        m')
    (hOS5 : OwnedStateC S0 H0 H5 (s1 :: dt :: dRaw :: (uPtrs ++ fvPtrs ++ [head])))
    (hnoneF : fc ≠ 0#64 → hl.extOf Fr fd = none)
    (hnoneU : uc ≠ 0#64 → allocMapAdd (hl.extOf Fr) fd fc fCapB ud = none)
    (hm5 : invH H5 (hl.frUpd Fr (allocMapAdd (allocMapAdd (hl.extOf Fr) fd fc fCapB) ud uc uCapB)
      head (u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ emp)))
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ lps k m5)
    (hde5 : LiveExprIn H5 e (.forallE nm domE bodyE bi))
    (hdD5 : LiveExprIn H5 dRaw (domE.instantiatePure 0 (piFvs bs) true))
    (hddt5 : LiveExprIn H5 dt dtE) (hds1 : LiveExprIn H5 s1 (.sort uE))
    (hrelF5 : ListRel (LiveExprIn H5) fvPtrs (piFvs bs))
    (hrelU5 : ListRel (LiveLevelIn H5) uPtrs (piUsE bs))
    (hlu : lkLevelToVLevel lps uE = some u')
    (htrD : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩ (domE.instantiatePure 0 (piFvs bs) true) A')
    (hBu' : InBound (u'.eval v)) (hBu'S : InBound (u'.eval v + 1))
    (hAU : HasTypeCastB InBound bud env oc lps.length v
      (VLCtx.mk (vLCtxOfBinders (piBsV bs) ++ Δ0.entries)).toVCtx A' (.sort u'))
    (hdomOrig : TrExprCastB InBound bud env oc lkenv lps v
      ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ domE A')
    (hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1)
    (hnd : (bs.map Prod.fst).Nodup) (hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE)
    (hpeel : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs (.forallE nm domE bodyE bi))
    (hbodyPre : TcInferPreCastB19 InBound bud env oc lkenv lps v
      ⟨(none, .vlam A') :: vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ io bodyE)
    (hNext : ∀ (H : LkHeapMap) (head' eb fd' fc' ud' uc' : BitVec 64) (fCapB' uCapB' : Nat)
      (fvPtrs' uPtrs' : List (BitVec 64)) (bs' : List PiB) (m : Mem 64),
      OwnedStateC S0 H0 H (uPtrs' ++ fvPtrs' ++ [head']) →
      (fc' ≠ 0#64 → hl.extOf Fr fd' = none) →
      (uc' ≠ 0#64 → allocMapAdd (hl.extOf Fr) fd' fc' fCapB' ud' = none) →
      (fc' ≠ 0#64 → uc' ≠ 0#64 → fd' ≠ ud') → S0 eb →
      invH H (hl.frUpd Fr (allocMapAdd (allocMapAdd (hl.extOf Fr) fd' fc' fCapB') ud' uc' uCapB')
        head' (u64VecMem fd' (fs + 1#64) fc' fCapB' fvPtrs' ⋆
          (u64VecMem ud' (usz + 1#64) uc' uCapB' uPtrs' ⋆ emp)))
        ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ lps k m →
      LiveExprIn H eb bodyE → bodyE.structLooseBVarRange ≤ bs'.length →
      (bs'.map Prod.fst).Nodup → (∀ p ∈ bs', lkExprNoFVar p.1 bodyE) →
      ListRel (LiveExprIn H) fvPtrs' (piFvs bs') → ListRel (LiveLevelIn H) uPtrs' (piUsE bs') →
      PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs' bodyE →
      TcInferPreCastB19 InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries⟩ io bodyE →
      leanTcInferPiLoop Γc rt tc st (hl.headOf Fr) sn io Q n eb fd' (fs + 1#64) fc'
        ud' (usz + 1#64) uc' m) :
    let sh := hl.headOf Fr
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
            (rt, tc + 8#64, st + 24#64, bn, dRaw, biW, ()) (fun fvRaw =>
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
                        (leanTcInferPiLoop Γc rt tc st sh sn io Q n
                          eb fd' fs' fc' ud' us' uc'))))))))))))) m5 := by
  let ext0 := hl.extOf Fr
  let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
  let dE := domE.instantiatePure 0 (piFvs bs) true
  ecallP hext hl.ctorGet_ok H5 _ Δcur lps k s1 (.sort uE) 0#32 m5 _ hm5 hds1 rfl
    fun uP m6 hm6 hclU huP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdU5 : LiveLevelIn H5 uP uE := huP rfl uE rfl
  have huEDb : uE.DepthBounded := by obtain ⟨_, _, _, hdb⟩ := hds1; exact hdb
  let loc5 := s1 :: dt :: dRaw :: (uPtrs ++ fvPtrs ++ [head])
  have hfp5 : LiveFootprint H5 (withRootsC H5 S0 loc5) := by
    simpa [loc5] using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm6).2.1 hOS5
  ecallP hext hl.inc_ok H5 (withRootsC H5 S0 loc5) _ Δcur lps k uP m6 _ hm6 hfp5
    (liveLevelIn_liveObjAtH hdU5) fun H7 m7 hb7 hfrU hm7 => ?_
  have hde7 := liveExprIn_mono_on hb7.1 (withRootsC_closed H5 S0 loc5) (withRootsC_left hSe) hde5
  have hdD7 := liveExprIn_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdD5
  have hddt7 := liveExprIn_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hddt5
  have hds17 := liveExprIn_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (withRootsC_mem List.mem_cons_self) hds1
  have hdU7 := liveLevelIn_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (hclU _ (withRootsC_closed H5 S0 loc5) (withRootsC_mem List.mem_cons_self)) hdU5
  have hrelF7 := listRel_liveExpr_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hp)))))) hrelF5
  have hrelU7 := listRel_liveLevel_mono_on hb7.1 (withRootsC_closed H5 S0 loc5)
    (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))))) hrelU5
  have hOS7_fail : OwnedStateC S0 H0 H7 (uP :: loc5) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := loc5) hOS5 (fun _ => withRootsC_left)
      (fun _ hx => withRootsC_mem hx) hfrU
  have hOS7_ok : OwnedStateC S0 H0 H7
      (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head])) := by
    simpa [List.append_assoc] using
      ownedStateC_push_fresh (loc1 := s1 :: dt :: dRaw :: uPtrs) (loc2 := fvPtrs ++ [head])
        (by simpa [List.append_assoc] using hOS5) (fun _ => withRootsC_left)
        (fun x hx => by
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with (rfl | rfl | rfl | h1) | h2 | rfl | hnil
          · exact withRootsC_mem List.mem_cons_self
          · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact withRootsC_mem
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h1)))))
          · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h2)))))
          · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · cases hnil)
        hfrU
  have ⟨hwf7, hnd7, _⟩ := hl.invH_wf hm7
  have hfp7 : LiveFootprint H7 (withRootsC H7 S0 loc5) := by
    simpa using ownedStateRetC_tail_liveFootprint hfp0 hnd7 hOS7_fail
  have hDropU : LkDecDropSafe H7 (withRootsC H7 S0 loc5) uP := by
    simpa using ownedStateRetC_head_dropSafe hfp0 hwf7 hnd7 hOS7_fail
  refine castBObjVecPush hl hext (S := withRootsC H7 S0 loc5) hnoneU hfp7 hDropU
    (frUpd_swap_vecs hl hm7)
    (fun H8 m8 hst8 hm8 => ?_) (fun ud' uc' uCapB' m8 hnu' hm8 => ?_)
  · have ⟨hwf8, hnd8, _⟩ := hl.invH_wf hm8
    have hOS8 := ownedStateRetC_pop_dec hwf7 hnd7 hwf8 hnd8 hOS7_fail (by simpa using hst8)
    refine castBFail hl hext hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H9 m9 hext9 hm9 => ?_
    have hOS9 := ownedStateRetC_heapExt hOS8 hext9
    refine castBDecOwned hl hext hfp0 hm9 hOS9 fun H10 m10 _ hOS10 hm10 =>
      castBDecOwned hl hext hfp0 hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
        castBDecOwned hl hext hfp0 hm11 hOS11 fun H12 m12 _ hOS12 hm12 =>
          hCleanErr H12 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m12 hOS12
            hnoneF hnoneU (frUpd_swap_vecs hl hm12)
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
      · simp [allocMapAdd, huc', ext0, hnoneF hfc]
      · simp only [allocMapAdd, huc', ↓reduceIte, AllocMap.insert]
        rw [ite_eq_right (hdisjFU' hfc huc')]; exact hnoneF hfc
    have hrelU7' : ListRel (LiveLevelIn H7) (uPtrs ++ [uP]) (piUsE bs ++ [uE]) :=
      listRel_append hrelU7 (.cons hdU7 .nil)
    have hm8' := frUpd_swap_vecs hl hm8
    ecallP hext hl.ctorGet_ok H7 _ Δcur lps k e (.forallE nm domE bodyE bi) 0#32 m8 _ hm8' hde7
      (Or.inl rfl) fun bn m9 hm9 _ _ _ _ _ _ _ hbn _ _ _ _ _ _ _ _ _ => ?_
    ecallP hext hl.binderInfo_ok H7 _ Δcur lps k e (.forallE nm domE bodyE bi) m9 _ hm9 hde7
      (Or.inr ⟨nm, domE, bodyE, bi, rfl⟩) fun biW m10 hm10 _ hbiP => ?_
    let loc7' := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head])
    have hnd7' := (hl.invH_wf hm10).2.1
    have hheadL7' := hl.invH_frUpd_head_live hm10
    have hfpCur7 : LiveFootprint H7 (withRootsC H7 S0 loc7') :=
      liveFootprint_withRootsC hfp0 hOS7_ok.1 hnd7' fun x hx => by
        simp only [loc7', List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | rfl | rfl | ((h1 | rfl | hnil) | h2) | rfl | hnil
        · exact liveExprIn_liveObjAtH hds17
        · exact liveExprIn_liveObjAtH hddt7
        · exact liveExprIn_liveObjAtH hdD7
        · exact listRel_liveLevel_liveObjAt hrelU7 x h1
        · exact liveLevelIn_liveObjAtH hdU7
        · cases hnil
        · exact listRel_liveExpr_liveObjAt hrelF7 x h2
        · exact hheadL7'
        · cases hnil
    ecallP hext hl.mkCdeclFresh_ok H7 (withRootsC H7 S0 loc7') Fr
      (allocMapAdd (allocMapAdd ext0 fd fc fCapB) ud' uc' uCapB') head
      (u64VecMem fd fs fc fCapB fvPtrs ⋆
        (u64VecMem ud' (usz + 1#64) uc' uCapB' (uPtrs ++ [uP]) ⋆ emp))
      Δcur lps k bn dRaw biW nm dE bi A' u' e (.forallE nm domE bodyE bi) m10 _ hfpCur7 hm10
      (hbn rfl nm domE bodyE bi rfl) hdD7 (hbiP nm domE bodyE bi rfl) htrD hBu' hAU hde7
      fun fvRaw H11 m11 hfv0 hfvNe => ?_
    have hDec3Clean : ∀ Hc headc f1 sf1 cf1 fCB1 Δc ec mc,
        OwnedStateC S0 H0 Hc (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [headc])) →
        (cf1 ≠ 0#64 → ext0 f1 = none) →
        (uc' ≠ 0#64 → allocMapAdd ext0 f1 cf1 fCB1 ud' = none) →
        invH Hc (hl.frUpd Fr (allocMapAdd (allocMapAdd ext0 f1 cf1 fCB1) ud' uc' uCapB') headc
          (u64VecMem f1 sf1 cf1 fCB1 fvPtrs ⋆
            (u64VecMem ud' (usz + 1#64) uc' uCapB' (uPtrs ++ [uP]) ⋆ emp))) Δc lps k mc →
        cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt dRaw
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud', usz + 1#64, ())
            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
              (inferLctxRestore Γc rt tc (hl.headOf Fr) sn
                (fun m'' => Q (false, 0#64, ec, ()) m'')))))) mc :=
      fun Hc headc f1 sf1 cf1 fCB1 Δc ec mc hOSc hnf1 hnu1 hmc =>
        castBDecOwned hl hext hfp0 hmc hOSc fun Hd md _ hOSd hmd =>
          castBDecOwned hl hext hfp0 hmd hOSd fun He me _ hOSe hme =>
            castBDecOwned hl hext hfp0 hme hOSe fun Hf mf _ hOSf hmf =>
              hCleanErr Hf headc ud' (usz + 1#64) uc' uCapB' (uPtrs ++ [uP]) f1 sf1 cf1 fCB1
                fvPtrs Δc ec mf hOSf hnf1 hnu1 hmf
    dsimp only [mAdoptExpr]
    by_cases h0 : fvRaw = 0#64
    · rw [ite_eq_left h0]
      obtain ⟨hb11, hm11⟩ := hfv0 h0
      have hOS11b := ownedStateRetC_borrow hOS7_ok (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb11
      exact castBFail hl hext hm11 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H12 m12 hext12 hm12 =>
          hDec3Clean H12 head fd fs fc fCapB Δcur ec m12 (ownedStateRetC_heapExt hOS11b hext12)
            hnoneF hnu' hm12
    · rw [ite_eq_right h0]
      obtain ⟨fid, head', _, _, _, _, _, _, hpPush, hm11', _, _, _, _, _, _, hdfv, hfrNew,
        hnotIn⟩ := hfvNe h0
      have hde11 := liveExprIn_mono_on hpPush.1.1.to_on (heapClosed_true H7) trivial hde7
      have hrelF11 := listRel_liveExpr_mono_on hpPush.1.1.to_on (heapClosed_true H7)
        (fun _ _ => trivial) hrelF7
      have hrelU11' := listRel_liveLevel_mono_on hpPush.1.1.to_on (heapClosed_true H7)
        (fun _ _ => trivial) hrelU7'
      have hOS11_fail : OwnedStateC S0 H0 H11
          (fvRaw :: s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head'])) := by
        simpa [List.append_assoc] using
          ownedStateC_lctx_push (loc1 := [])
            (loc2 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs))
            (by simpa [List.append_assoc] using hOS7_ok) (fun _ => withRootsC_left)
            (fun x hx => by
              simp only [List.nil_append] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact withRootsC_mem List.mem_cons_self
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRootsC_mem (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))
            hpPush
      have hOS11_ok : OwnedStateC S0 H0 H11
          (s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ (fvPtrs ++ [fvRaw]) ++ [head'])) := by
        simpa [List.append_assoc] using
          ownedStateC_lctx_push (loc1 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs))
            (loc2 := []) (by simpa [List.append_assoc] using hOS7_ok) (fun _ => withRootsC_left)
            (fun x hx => by
              simp only [List.append_nil] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact withRootsC_mem List.mem_cons_self
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRootsC_mem (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))
            hpPush
      let bs' : List PiB := bs ++ [(fid, nm, dE, bi, A', uE, u')]
      have hΔ' : Δcur.pushLam (some fid) A' = ⟨vLCtxOfBinders (piBsV bs') ++ Δ0.entries⟩ := by
        simp [Δcur, bs', piBsV, vLCtxOfBinders, VLCtx.pushLam, List.reverse_append]
      rw [hΔ', allocMapAdd_swap hdisjFU'] at hm11'
      let loc11 := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ fvPtrs ++ [head'])
      have ⟨hwf11, hnd11, _⟩ := hl.invH_wf hm11'
      have hfp11 : LiveFootprint H11 (withRootsC H11 S0 loc11) := by
        simpa [loc11, List.append_assoc] using
          ownedStateRetC_tail_liveFootprint hfp0 hnd11 hOS11_fail
      have hDropFv : LkDecDropSafe H11 (withRootsC H11 S0 loc11) fvRaw := by
        simpa [loc11, List.append_assoc] using
          ownedStateRetC_head_dropSafe hfp0 hwf11 hnd11 hOS11_fail
      refine castBObjVecPush hl hext (S := withRootsC H11 S0 loc11) hnoneF' hfp11 hDropFv hm11'
        (fun H12 m12 hst12 hm12 => ?_) (fun fd' fc' fCapB' m12 hnf12 hm12 => ?_)
      · rw [allocMapAdd_swap (fun h1 h2 => (hdisjFU' h2 h1).symm)] at hm12
        have ⟨hwf12, hnd12, _⟩ := hl.invH_wf hm12
        have hOS12 := ownedStateRetC_pop_dec hwf11 hnd11 hwf12 hnd12 hOS11_fail
          (by simpa [loc11, List.append_assoc] using hst12)
        have hOS12s := ownedStateC_push_scalar (loc1 := []) (loc2 := loc11)
          (o := 1#64) (Or.inr (by decide)) hOS12
        refine castBDecOwned hl hext hfp0 hm12 hOS12s fun H13 m13 _ hOS13 hm13 =>
          castBFail hl hext hm13 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H14 m14 hext14 hm14 =>
              hDec3Clean H14 head' fd fs fc fCapB _ ec m14 (ownedStateRetC_heapExt hOS13 hext14)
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
        have hrelF11' : ListRel (LiveExprIn H11) (fvPtrs ++ [fvRaw]) (piFvs bs') := by
          simp only [bs', piFvs, List.map_append, List.map_singleton]
          exact listRel_append hrelF11 (.cons hdfv .nil)
        have hrelU11'' : ListRel (LiveLevelIn H11) (uPtrs ++ [uP]) (piUsE bs') := by
          simpa [bs', piUsE, List.map_append, List.map_singleton] using hrelU11'
        let loc11ok := s1 :: dt :: dRaw :: ((uPtrs ++ [uP]) ++ (fvPtrs ++ [fvRaw]) ++ [head'])
        have hOS11s := ownedStateC_push_scalar (loc1 := []) (loc2 := loc11ok)
          (o := 1#64) (Or.inr (by decide)) hOS11_ok
        refine castBDecOwned hl hext hfp0 hm12 hOS11s fun H13 m13 hle13 hOS13 hm13 => ?_
        have hde13 := liveExprIn_mono_on hle13 (withRootsC_closed H11 S0 _)
          (withRootsC_left hSe) hde11
        have hrelF13 := listRel_liveExpr_mono_on hle13 (withRootsC_closed H11 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ hp))))))) hrelF11'
        have hrelU13 := listRel_liveLevel_mono_on hle13 (withRootsC_closed H11 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ hp))))))) hrelU11''
        ecallP hext hl.ctorGet_ok H13 _ _ lps k e (.forallE nm domE bodyE bi) 2#32 m13 _ hm13 hde13
          (Or.inr (Or.inr rfl)) fun eb m14 hm14 hclEb _ _ _ _ _ _ _ _ heb _ _ _ _ _ _ _ => ?_
        have hdeb13 : LiveExprIn H13 eb bodyE := heb rfl nm domE bodyE bi rfl
        have hSeb : S0 eb := hclEb S0 (liveFootprint_mono_on hfp0 hOS13.1).1 hSe
        refine castBDecOwned hl hext hfp0 hm14 hOS13 fun H15 m15 hle15 hOS15 hm15 => ?_
        have hdeb15 := liveExprIn_mono_on hle15 (withRootsC_closed H13 S0 _)
          (withRootsC_left hSeb) hdeb13
        have hrelF15 := listRel_liveExpr_mono_on hle15 (withRootsC_closed H13 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hp))))))
          hrelF13
        have hrelU15 := listRel_liveLevel_mono_on hle15 (withRootsC_closed H13 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp))))))
          hrelU13
        refine castBDecOwned hl hext hfp0 hm15 hOS15 fun H16 m16 hle16 hOS16 hm16 => ?_
        have hdeb16 := liveExprIn_mono_on hle16 (withRootsC_closed H15 S0 _)
          (withRootsC_left hSeb) hdeb15
        have hrelF16 := listRel_liveExpr_mono_on hle16 (withRootsC_closed H15 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF15
        have hrelU16 := listRel_liveLevel_mono_on hle16 (withRootsC_closed H15 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU15
        refine castBDecOwned hl hext hfp0 hm16 hOS16 fun H17 m17 hle17 hOS17 hm17 => ?_
        have hdeb17 := liveExprIn_mono_on hle17 (withRootsC_closed H16 S0 _)
          (withRootsC_left hSeb) hdeb16
        have hrelF17 := listRel_liveExpr_mono_on hle17 (withRootsC_closed H16 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF16
        have hrelU17 := listRel_liveLevel_mono_on hle17 (withRootsC_closed H16 S0 _)
          (fun _ hp => withRootsC_mem (List.mem_append_left _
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
        have hfr' : ∀ p ∈ bs', lkExprNoFVar p.1 bodyE := fun p hp =>
          (List.mem_append.mp hp).elim (hfrB p) (fun h2 => by
            rw [List.mem_singleton.mp h2]; exact hfrNew.2)
        have hAUa : HasTypeCastB InBound bud env oc lps.length v
            (vLCtxToVCtx (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries)) A' (.sort u') := by
          simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAU
        have hpeel' : PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs' bodyE :=
          .snoc hpeel hdomOrig huEDb hlu hBu' hBu'S hAUa
        have hA' : vLCtxAnonOfBinders (piBsV bs') ++ Δ0.entries =
            (none, .vlam A') :: (vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries) := by
          simp [bs', piBsV, vLCtxAnonOfBinders, List.reverse_append]
        exact hNext H17 head' eb fd' fc' ud' uc' fCapB' uCapB' (fvPtrs ++ [fvRaw]) (uPtrs ++ [uP])
          bs' m17 hOS17 hnoneF2 hnoneU2 hdisjFU2 hSeb hm17
          hdeb17 (by simpa [bs'] using hbodyBvr) hnd' hfr' hrelF17 hrelU17 hpeel' (by rwa [hA'])

private theorem inferPiLoop_castB {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext Γc}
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
    (hE0Pi : ∃ nm d b bi, e0E = .forallE nm d b bi) :
    ∀ (n : Nat) (H : LkHeapMap) (head e fd fs fc ud usz uc : BitVec 64) (fCapB uCapB : Nat)
      (eE : LkExpr) (fvPtrs uPtrs : List (BitVec 64)) (bs : List PiB) (m : Mem 64),
      piDepth eE < n → OwnedStateC S0 H0 H (uPtrs ++ fvPtrs ++ [head]) →
      (fc ≠ 0#64 → hl.extOf Fr fd = none) →
      (uc ≠ 0#64 → allocMapAdd (hl.extOf Fr) fd fc fCapB ud = none) →
      (fc ≠ 0#64 → uc ≠ 0#64 → fd ≠ ud) → S0 e →
      let Δcur : VLCtx := ⟨vLCtxOfBinders (piBsV bs) ++ Δ0.entries⟩
      invH H (hl.frUpd Fr (allocMapAdd (allocMapAdd (hl.extOf Fr) fd fc fCapB) ud uc uCapB) head
        (u64VecMem fd fs fc fCapB fvPtrs ⋆ (u64VecMem ud usz uc uCapB uPtrs ⋆ emp)))
        Δcur lps k m →
      LiveExprIn H e eE → eE.structLooseBVarRange ≤ bs.length →
      (bs.map Prod.fst).Nodup → (∀ p ∈ bs, lkExprNoFVar p.1 eE) →
      ListRel (LiveExprIn H) fvPtrs (piFvs bs) → ListRel (LiveLevelIn H) uPtrs (piUsE bs) →
      PiPeelC InBound bud env oc lkenv lps v Δ0 e0E bs eE →
      TcInferPreCastB19 InBound bud env oc lkenv lps v
        ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ io eE →
      leanTcInferPiLoop Γc rt tc st (hl.headOf Fr) sn io Q n e fd fs fc ud usz uc m := by
  let ext0 := hl.extOf Fr; let sh := hl.headOf Fr
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H head e fd fs fc ud usz uc fCapB uCapB eE fvPtrs uPtrs bs m hlt hOS hnoneF hnoneU
      hdisjFU hSe Δcur hm hde hbvr hnd hfresh hrelF hrelU hpeel hpre
    dsimp only [leanTcInferPiLoop]
    have hCleanErr : ∀ H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m',
        OwnedStateC S0 H0 H' (up ++ fp ++ [head']) →
        (cf1 ≠ 0#64 → ext0 f1 = none) →
        (c1 ≠ 0#64 → allocMapAdd ext0 f1 cf1 fCB u1 = none) →
        invH H' (hl.frUpd Fr (allocMapAdd (allocMapAdd ext0 f1 cf1 fCB) u1 c1 uCB) head'
          (u64VecMem f1 sf1 cf1 fCB fp ⋆ (u64VecMem u1 s1 c1 uCB up ⋆ emp))) Δ' lps k m' →
        cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
            (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
      fun H' head' u1 s1 c1 uCB up f1 sf1 cf1 fCB fp Δ' ec m' hOS' hnf hnu hm' =>
        castBObjVecFreeOwned hl hext hfp0 hnu (frUpd_swap_vecs hl hm')
          (by simpa [List.append_assoc] using hOS') fun H1 m1 _ hOS1 hm1 =>
            castBObjVecFreeOwned hl hext hfp0 hnf hm1 hOS1 fun H2 m2 _ hOS2 hm2 =>
              castBLctxRestoreOwned hl hext hrest hfp0 hSh0 hm2 hOS2 fun H3 m3 _ hOS3 hm3 =>
                hQ false 0#64 ec H3 m3 (ownedStateC_to_borrow hOS3) (hl.invH_frUpd_id.mp hm3)
                  fun hc => by cases hc
    have hndV : ((piBsV bs).map Prod.fst).Nodup := by
      simpa [piBsV, List.map_map, Function.comp_def] using hnd
    have hfsLen : fvPtrs.length = fs.toNat := castB_vec_len hl hm
    ecallP hext hl.tag_ok H _ Δcur lps k e eE m _ hm hde fun tag m1 hm1 _ hT7 _ _ _ hpiT _ => ?_
    dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
      have hdomBvr : domE.structLooseBVarRange ≤ bs.length := hbvr.1
      have hbodyBvr : bodyE.structLooseBVarRange ≤ bs.length + 1 := by omega
      have hfrD : ∀ p ∈ bs, lkExprNoFVar p.1 domE := fun p hp => (hfresh p hp).1
      have hfrB : ∀ p ∈ bs, lkExprNoFVar p.1 bodyE := fun p hp => (hfresh p hp).2
      ecallP hext hl.ctorGet_ok H _ Δcur lps k e (.forallE nm domE bodyE bi) 1#32 m1 _ hm1 hde
        (Or.inr (Or.inl rfl)) fun domP m2 hm2 _ _ _ _ _ _ _ _ hdomP _ _ _ _ _ _ _ _ => ?_
      have hdDomP : LiveExprIn H domP domE := hdomP rfl nm domE bodyE bi rfl
      let loc0 := uPtrs ++ fvPtrs ++ [head]
      have hndH := (hl.invH_wf hm2).2.1
      have hheadL := hl.invH_frUpd_head_live hm2
      have hfpCur0 : LiveFootprint H (withRootsC H S0 loc0) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx => by
          simp only [loc0, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | h2) | rfl
          · exact listRel_liveLevel_liveObjAt hrelU x h1
          · exact listRel_liveExpr_liveObjAt hrelF x h2
          · exact hheadL
      refine castBInstRev0 hl hext hfpCur0 hm2 hdDomP hrelF hfsLen
        fun dRaw H3 m3 hb3 hm3 hdRaw => ?_
      have hOS3b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb3
      have hde3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 loc0) (withRootsC_left hSe) hde
      have hrelF3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H S0 loc0)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_right _ hp))) hrelF
      have hrelU3 := listRel_liveLevel_mono_on hb3.1 (withRootsC_closed H S0 loc0)
        (fun _ hp => withRootsC_mem (List.mem_append_left _ (List.mem_append_left _ hp))) hrelU
      refine castBAdoptExpr hl hext hm3
        (fun ec H4 m4 hext4 hm4 =>
          hCleanErr H4 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m4
            (ownedStateRetC_heapExt hOS3b hext4) hnoneF hnoneU hm4)
        fun hdRaw0 => ?_
      let dE := domE.instantiatePure 0 (piFvs bs) true
      obtain ⟨hfD3, hdD3⟩ := hdRaw hdRaw0
      have hOS3 : OwnedStateC S0 H0 H3 (dRaw :: loc0) :=
        ownedStateC_push_fresh (loc1 := []) (loc2 := loc0) hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) hfD3
      have hdBvr : dE.structLooseBVarRange = 0 := by
        have h := lkExpr_instantiatePure_fvars_bvr_le (ids := bs.map Prod.fst)
          (e := domE) (off := 0) (by simpa using hdomBvr)
        have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        rw [hf] at h; exact Nat.le_zero.mp h
      have hpreD : TcInferPreCastB19 InBound bud env oc lkenv lps v Δcur io dE := by
        have hf : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
          simp [piFvs, List.map_map, Function.comp_def]
        refine ⟨fun hio => ?_, fun hio => ?_⟩
        · simpa [dE, hf] using lkExprLevelsBound_instFVars (ids := bs.map Prod.fst) (hpre.1 hio).1
        · obtain ⟨⟨v', T, htrP, hvT⟩, hSB⟩ := hpre.2 hio
          cases htrP with | @forallE _ _ _ _ _ A' B' htrDom _ =>
          obtain ⟨uA, _, hAT⟩ := hmI.metaCast.pi_inv hvT
          have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
            (by simpa [piBsV] using hdomBvr) htrDom
          refine ⟨⟨A', .sort uA,
            by simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h,
            by simpa [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders] using hAT⟩, ?_⟩
          simpa [dE, hf] using lkExprSortBound_instFVars (ids := bs.map Prod.fst) hSB.1
      let loc1 := dRaw :: loc0
      have hnd3 := (hl.invH_wf hm3).2.1
      have hheadL3 := hl.invH_frUpd_head_live hm3
      have hfpCur1 : LiveFootprint H3 (withRootsC H3 S0 loc1) :=
        liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact liveExprIn_liveObjAtH hdD3
          · simp only [loc0, List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | h2) | rfl
            · exact listRel_liveLevel_liveObjAt hrelU3 x h1
            · exact listRel_liveExpr_liveObjAt hrelF3 x h2
            · exact hheadL3
      refine cCall_intro (hInferCore (S0 := withRootsC H3 S0 loc1) (fun _ hc => by cases hc)
        hm3 hfpCur1 (withRootsC_mem List.mem_cons_self) hdD3 (fun _ => hdBvr) hpreD
        fun okDt dt errDt H4 m4 hb4 hm4 hdt => ?_)
      have hOS4b := ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb4
      have hde4 :=
        liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1) (withRootsC_left hSe) hde3
      have hdD4 := liveExprIn_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
        (withRootsC_mem List.mem_cons_self) hdD3
      have hrelF4 := listRel_liveExpr_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hp)))) hrelF3
      have hrelU4 := listRel_liveLevel_mono_on hb4.1 (withRootsC_closed H3 S0 loc1)
        (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hp)))) hrelU3
      dsimp only
      by_cases hok : okDt = false
      · rw [ite_eq_left hok]
        exact castBDecOwned hl hext hfp0 hm4 hOS4b fun H5 m5 _ hOS5 hm5 =>
          hCleanErr H5 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur errDt m5 hOS5
            hnoneF hnoneU hm5
      · rw [ite_eq_right hok]
        obtain ⟨hfDt, dtE, Achk, dt', w, hddt, hdtBvr, _, htrDchk, htrDt, hADt, hBw, hdtW⟩ :=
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
              · simp only [loc0, List.mem_append, List.mem_singleton] at hx
                rcases hx with (h1 | h2) | rfl
                · exact listRel_liveLevel_liveObjAt hrelU4 x h1
                · exact listRel_liveExpr_liveObjAt hrelF4 x h2
                · exact hheadL4
        refine castBEnsureSort hl hext hEnsureSort (S := withRootsC H4 S0 loc2) hfpCur2
          (withRootsC_mem List.mem_cons_self)
          (Or.inr (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
          hm4 ⟨dtE, hddt, hdtBvr, htrDt⟩ hBw hdtW
          (fun ec H5 m5 hb5 hm5 => ?_) (fun s1 uE u' H5 m5 hfS1 hm5 hds1 hlu hBu' hdeq => ?_)
        · have hOS5 := ownedStateRetC_borrow hOS4 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb5
          refine castBDecOwned hl hext hfp0 hm5 hOS5 fun H6 m6 _ hOS6 hm6 =>
            castBDecOwned hl hext hfp0 hm6 hOS6 fun H7 m7 _ hOS7 hm7 =>
              hCleanErr H7 head ud usz uc uCapB uPtrs fd fs fc fCapB fvPtrs Δcur ec m7 hOS7
                hnoneF hnoneU hm7
        · have hOS5 : OwnedStateC S0 H0 H5 (s1 :: loc2) :=
            ownedStateC_push_fresh (loc1 := []) (loc2 := loc2) hOS4 (fun _ => withRootsC_left)
              (fun _ hx => withRootsC_mem hx) hfS1
          have hde5 := liveExprIn_mono_on hfS1.1.1 (withRootsC_closed H4 S0 loc2)
            (withRootsC_left hSe) hde4
          have hdD5 := liveExprIn_mono_on hfS1.1.1 (withRootsC_closed H4 S0 loc2)
            (withRootsC_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdD4
          have hddt5 := liveExprIn_mono_on hfS1.1.1 (withRootsC_closed H4 S0 loc2)
            (withRootsC_mem List.mem_cons_self) hddt
          have hrelF5 := listRel_liveExpr_mono_on hfS1.1.1 (withRootsC_closed H4 S0 loc2)
            (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ hp))))) hrelF4
          have hrelU5 := listRel_liveLevel_mono_on hfS1.1.1 (withRootsC_closed H4 S0 loc2)
            (fun _ hp => withRootsC_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ hp))))) hrelU4
          have hBu'S : InBound (u'.eval v + 1) := hmI.sort_inv (IsDefEqCastB.refl_r hdeq)
          have hAchkU : HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx Achk (.sort u') :=
            .defeq hBw hdeq hADt
          have ⟨A', htrD, hAU, hbodyPre⟩ : ∃ A',
              TrExprCastB InBound bud env oc lkenv lps v Δcur dE A' ∧
              HasTypeCastB InBound bud env oc lps.length v Δcur.toVCtx A' (.sort u') ∧
              TcInferPreCastB19 InBound bud env oc lkenv lps v
                ⟨(none, .vlam A') :: vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ io bodyE := by
            cases io
            · exact ⟨Achk, htrDchk, hAchkU, ⟨fun _ => (hpre.1 rfl).2, fun hc => by cases hc⟩⟩
            · obtain ⟨⟨v', T, htrP, hvT⟩, hSB⟩ := hpre.2 rfl
              cases htrP with | @forallE _ _ _ _ _ Apre Bpre htrDom htrBody =>
              obtain ⟨vB, _, hBT⟩ := hmI.metaCast.pi_inv_cod hvT
              have htrDpre : TrExprCastB InBound bud env oc lkenv lps v Δcur dE Apre := by
                have h := trExprCastB_instantiateRev_fvars hndV (fun p hp => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfrD q hq)
                  (by simpa [piBsV] using hdomBvr) htrDom
                simpa [Δcur, dE, piBsV, piFvs, List.map_map, Function.comp_def] using h
              have hEqA := hmI.tr_defeq_castB htrDchk htrDpre hAchkU
              exact ⟨Apre, htrDpre, IsDefEqCastB.refl_r hEqA,
                ⟨(fun hc => by cases hc), fun _ => ⟨⟨Bpre, .sort vB, htrBody, hBT⟩, hSB.2⟩⟩⟩
          have hdomOrig : TrExprCastB InBound bud env oc lkenv lps v
              ⟨vLCtxAnonOfBinders (piBsV bs) ++ Δ0.entries⟩ domE A' := by
            have habs := trExprCastB_abstract_fvars hndV hdBvr htrD
            have hrt := lkExpr_abstractPure_instantiatePure_rev hnd (e := domE) (off := 0)
              (by simpa using hdomBvr) (fun id hid => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid; exact hfrD p hp)
            have hf1 : (piBsV bs).map (fun p => LkExpr.fvar p.1) = piFvs bs := by
              simp [piBsV, piFvs, List.map_map, Function.comp_def]
            have hf2 : (bs.map Prod.fst).map LkExpr.fvar = piFvs bs := by
              simp [piFvs, List.map_map, Function.comp_def]
            rw [hf1] at habs; rw [hf2] at hrt; rwa [hrt] at habs
          exact inferPiAfterSort_castB hl hext hfp0 hSe hCleanErr hOS5 hnoneF hnoneU hm5 hde5
            hdD5 hddt5 hds1 hrelF5 hrelU5 hlu htrD hBu' hBu'S hAU hdomOrig hbodyBvr hnd hfrB
            hpeel hbodyPre
            fun H' head' eb fd' fc' ud' uc' fCB' uCB' fvPtrs' uPtrs' bs' m' hOS' hnf' hnu'
              hdisj' hSeb' hm' hdeb' hbvr' hnd' hfr' hrelF' hrelU' hpeel' hpre' =>
              ih H' head' eb fd' (fs + 1#64) fc' ud' (usz + 1#64) uc' fCB' uCB' bodyE fvPtrs'
                uPtrs' bs' m' (by simp [piDepth] at hlt; omega) hOS' hnf' hnu' hdisj' hSeb' hm'
                hdeb' hbvr' hnd' hfr' hrelF' hrelU' hpeel' hpre'
    · rw [ite_eq_right ht7]
      have hbsNe : bs ≠ [] := fun hnil => by
        subst hnil; have hEq := piPeelC_nil_eq hpeel
        obtain ⟨nm, d, b, bi, hpi⟩ := hE0Pi; rw [hpi] at hEq; subst hEq
        exact ht7 (hpiT nm d b bi rfl)
      exact inferPiExit_castB hl hmI hext hfp0 hSh0 hrest hInferCore hEnsureSort hQ hOS hnoneF
        hnoneU hdisjFU hm1 hde hbvr hnd hfresh hrelF hrelU hpeel hbsNe hpre

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_pi_realizes` (`SF-D4a`)**:
walks `leanTcInferPiSpec`, `leanTcInferPiLoop`, and `leanTcInferPiImaxLoop` directly over 19-rule
`IsDefEqCastB`, `TrExprCastB`, `TcCheckRuleCastB19`, `LkExprLevelsBound`/`LkExprSortBound`,
literal `LiveExprIn`/`LiveLevelIn` (ZERO `toLevelEquivHeapDen`!), and `SF-C2`-aligned RC ownership!
-/
theorem infer_pi_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e0 io nm dom body bi m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e0 (.forallE nm dom body bi))
    (hlc : lkExprLC (.forallE nm dom body bi))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.forallE nm dom body bi))
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none)
    (hEnsureSort : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferPiSpec]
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
  have hm1' : invH H1 (hl.frUpd Fr
      (allocMapAdd (allocMapAdd (hl.extOf Fr) 0#64 0#64 0) 0#64 0#64 0) (hl.headOf Fr)
      (u64VecMem 0#64 0#64 0#64 0 [] ⋆ (u64VecMem 0#64 0#64 0#64 0 [] ⋆ emp)))
      ⟨vLCtxOfBinders (piBsV []) ++ Δ.entries⟩ lps k m1 := by
    rw [allocMapAdd_zero, allocMapAdd_zero]
    have h1 := hl.invH_frUpd_id.mpr hm1
    have h2 := hl.invH_frUpd_congr
      (Q := u64VecMem 0#64 0#64 0#64 0 [] ⋆ (u64VecMem 0#64 0#64 0#64 0 [] ⋆ emp))
      (fun _ hP => by
        have t1 := u64VecMem_empty_intro hP; rw [sep_comm] at t1
        have t2 := u64VecMem_empty_intro t1; rw [sep_comm] at t2; exact t2) h1
    simpa [piBsV, vLCtxOfBinders] using h2
  have hOS1 : OwnedStateC S0 H H1 ([] ++ [] ++ [hl.headOf Fr]) :=
    ownedStateC_push_fresh (loc1 := []) (loc2 := []) (ownedStateC_refl S0 H)
      (fun _ hp => hp) (fun _ hx => by cases hx) hfr1
  have hde1 := liveExprIn_mono_on hb1.1 hfp0.1 hSe0 hde
  exact ⟨piDepth (.forallE nm dom body bi) + 1,
    inferPiLoop_castB hl hmI hext hfp0 hSh0 hrest hInferCore hEnsureSort
      (fun ok r err H' m' hb' hm' hok =>
        hQ ok r err H' m' (borrowStepH_anti (fun _ => withRootsC_left) hb') hm' fun h =>
          let ⟨hf, hp⟩ := hok h; ⟨freshOwnedH_anti (fun _ => withRootsC_left) hf, hp⟩)
      ⟨nm, dom, body, bi, rfl⟩ (piDepth (.forallE nm dom body bi) + 1) H1 (hl.headOf Fr) e0
      0#64 0#64 0#64 0#64 0#64 0#64 0 0 (.forallE nm dom body bi) [] [] [] m1 (Nat.lt_succ_self _)
      hOS1 (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h _ => (h rfl).elim) hSe0 hm1'
      hde1 (by simp [show (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0 from hlc]) .nil
      (fun _ h => by cases h) .nil .nil .nil (by simpa [piBsV, vLCtxAnonOfBinders] using hpre)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 infer_pi_castB_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpPi
