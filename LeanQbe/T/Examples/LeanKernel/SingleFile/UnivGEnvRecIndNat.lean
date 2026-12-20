/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete Recursive `Nat` `GEnvModel` Extension (`SingleFile/UnivGEnvRecIndNat`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) compositional `GEnvModelOn`,
`DefEqsSynInvB`, `DefEqsLamInvCastB`, and head-disjointness/injectivity (`pi_ind_disj`,
`sort_ind_disj`, `ind_inj`) extension for recursive `Nat` (`vNatDecl` with `zero`, `succ`,
dependent `Nat.rec.{u}` and BOTH iota rules) on `budNat7` (`Sort 0..8`) and `VBudget.top`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat

open scoped LeanQbe.T.BvHom
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvRecIndNat leaked arch imports: {arch.toList}"

public section

section GNatRecSpecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem natRecNeutSyn_isTmSyn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    {mot cz cs n : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v (gNatMotTy H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v (gNatSuccMinorTy H bud env U v mot)))
    (hn : H.mem n (gEffCar H bud env U v (gNatType H bud env U v))) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H mot n)))
      (natRecNeutSyn H bud env U v l mot cz cs n) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one (inBound_imax H hBl hBl)
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [hCarN, mem_gNatCar_iff]; exact .zero
  obtain ⟨hS0Mem, _, hAppMem, hSsMem, _⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  obtain ⟨_, _, _, synMn, _, _, _, _, hMneq, _, _, hTyMn, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hn)
  have hSynMn : gSyn H (gApp H mot n) = synMn := by rw [hMneq, gSyn_gType]
  refine ⟨fun Δ e ⟨_, _, _, _, T, _, _, _, _, hT, he⟩ => ⟨T, hT, IsDefEqB.refl_l he⟩,
    fun Δ pre e ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT, he⟩ =>
      ⟨em.liftN pre.length 0, ecz.liftN pre.length 0, ecs.liftN pre.length 0,
        en.liftN pre.length 0, T.liftN pre.length 0,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot (.refl _) hm,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hZ_mem) hcz (.refl _) hz,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimS (hSsMem hmot) hcs (.refl _) hs,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero)
          H.inBound_one hNT hn (.refl _) hn',
        hSynMn ▸ hTyMn.2.1 Δ pre T (hSynMn ▸ hT),
        by simpa [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl he⟩,
    fun Δ1 Δ2 e hcc ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT, he⟩ =>
      ⟨em, ecz, ecs, en, T,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot (pre := []) hcc hm,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hZ_mem) hcz (pre := [])
            hcc hz,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimS (hSsMem hmot) hcs (pre := []) hcc hs,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero)
            H.inBound_one hNT hn (pre := []) hcc hn',
        hSynMn ▸ hTyMn.2.2.1 _ _ _ hcc (hSynMn ▸ hT), isDefEqB_ctxConvB hcl hcc he⟩,
    fun Δ e1 e2 ⟨em1, ecz1, ecs1, en1, T1, hm1, hz1, hs1, hn1, hT1, he1⟩
        ⟨em2, ecz2, ecs2, en2, T2, hm2, hz2, hs2, hn2, hT2, he2⟩ A hA => by
      have he1A := (hTyMn.2.2.2.1 Δ T1 A (hSynMn ▸ hT1) (hSynMn ▸ hA)).transfer_isDefEqB hBl he1
      have he2A := (hTyMn.2.2.2.1 Δ T2 A (hSynMn ▸ hT2) (hSynMn ▸ hA)).transfer_isDefEqB hBl he2
      exact .trans he1A (.trans (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR
        hokN hokZ hokS hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcz hcs hn
        hm1 hm2 hz1 hz2 hs1 hs2 hn1 hn2 hA) (.symm he2A)),
    fun Δ e1 e2 ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT, he1⟩ ⟨A, hA, h12⟩ =>
      ⟨em, ecz, ecs, en, T, hm, hz, hs, hn', hT,
        .trans (.symm ((hTyMn.2.2.2.1 Δ A T (hSynMn ▸ hA) (hSynMn ▸ hT)).transfer_isDefEqB hBl h12))
          he1⟩⟩

private theorem gNatRecStep_mem (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    {mot cz cs : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v (gNatMotTy H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v (gNatSuccMinorTy H bud env U v mot)))
    {n : H.Val} (hvn : ValidGNat H bud env U v n) :
    H.mem (gNatRecStep H bud env U v l mot cz cs n) (gEffCar H bud env U v (gApp H mot n)) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBimL : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  obtain ⟨_, _, hAppMem, _, _⟩ := gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  induction hvn with
  | zero => rw [gNatRecStep_zero]; exact hcz
  | @succ x hvx ih =>
    rw [gNatRecStep_succ H bud env U v l mot cz cs hvx]
    have hxMem : H.mem x (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [hCarN, mem_gNatCar_iff]; exact hvx
    have hPiInner : ∀ k, H.mem k (gEffCar H bud env U v (gNatType H bud env U v)) →
        H.mem (gPi H bud env U v (gApp H mot k) fun _ => gApp H mot (gNatSuccNode H k))
          (gSortCar H bud env U v (.imax l l)) := fun k hk =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl (hAppMem hmot hk)
        fun _ _ => hAppMem hmot (by rw [hCarN, mem_gNatCar_iff] at hk ⊢; exact .succ hk)).2
    have hCsX := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBimL hNT hPiInner hcs hxMem
    exact gApp_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl (hAppMem hmot hxMem)
      (fun _ _ => hAppMem hmot (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvx)) hCsX ih
  | @neut φ hφ hTm =>
    rw [gNatRecStep_neut H bud env U v l mot cz cs hφ hTm]
    have hnMem : H.mem (gNatNeutNode H φ) (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [hCarN, mem_gNatCar_iff]; exact .neut hφ hTm
    have hMn := hAppMem hmot hnMem
    have hGT := mem_gSortCar_isGTypeAt H bud env U v hMn
    obtain ⟨_, _, _, _, carM, _, reflM, _, hMeq, _, _, _, _, _, _, _, hreflM⟩ := hGT
    have hIsM := isGType_of_mem_gSortCar H bud env U v hBl hMn
    rw [gEffRefl_of_isGType H bud env U v hIsM, gEffCar_of_isGType H bud env U v hIsM, hMeq,
      gReflMap_gType, gCar_gType]
    exact (hreflM _ (encKSet_mem_powerset H _)).1

private theorem isDefEqB_subst_tele (hcl : env.Closed) :
    ∀ {Δ tele : List VExpr} {e1 e2 T : VExpr} {es : List VExpr}
      (helen : es.length = tele.length),
      IsDefEqB InBound bud env U v (tele.reverse ++ Δ) e1 e2 T →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v Δ (es[i]'(by omega))
          (vExprInstSub (es.take i).reverse 0 (tele[i]'hi))) →
      IsDefEqB InBound bud env U v Δ
        (vExprInstSub es.reverse 0 e1) (vExprInstSub es.reverse 0 e2)
        (vExprInstSub es.reverse 0 T)
  | _, [], _, _, _, [], _, h, _ => by
    have hId : ∀ e, vExprInstSub [] 0 e = e := fun e => by
      simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 e
    simpa [hId] using h
  | Δ, A :: rest, e1, e2, T, a :: es', helen, h, hes => by
    have ha : HasTypeB InBound bud env U v Δ a A := by
      have h0 := hes 0 (Nat.zero_lt_succ _)
      have hId : vExprInstSub [] 0 A = A := by
        simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 A
      simpa [hId] using h0
    let rest' := rest.mapIdx fun i T => T.inst a i
    have hSub : IsDefEqB InBound bud env U v (rest'.reverse ++ Δ)
        (e1.inst a rest.length) (e2.inst a rest.length) (T.inst a rest.length) :=
      IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha rest)
        (by simpa [List.reverse_cons, List.append_assoc] using h)
    have hEsLen : es'.length = rest'.length := by simp [rest'] at helen ⊢; omega
    have hEs' : ∀ (i : Nat) (hi : i < rest'.length),
        HasTypeB InBound bud env U v Δ (es'[i]'(by omega))
          (vExprInstSub (es'.take i).reverse 0 (rest'[i]'hi)) := by
      intro i hi
      have hi0 : i < rest.length := by simpa [rest'] using hi
      have h1 := hes (i + 1) (Nat.succ_lt_succ hi0)
      simp only [List.take_succ_cons, List.reverse_cons, List.getElem_cons_succ] at h1
      have hLenE : (es'.take i).reverse.length = i := by
        rw [List.length_reverse, List.length_take_of_le]; simp at helen; omega
      have hSnoc := vExprInstSub_snoc (es'.take i).reverse a 0 (rest[i]'hi0)
      rw [Nat.zero_add, hLenE] at hSnoc
      simpa [rest', hSnoc] using h1
    have hIH := isDefEqB_subst_tele hcl hEsLen hSub hEs'
    have hLenEs : es'.reverse.length = rest.length := by
      rw [List.length_reverse]; simp at helen; omega
    have hS1 := vExprInstSub_snoc es'.reverse a 0 e1
    have hS2 := vExprInstSub_snoc es'.reverse a 0 e2
    have hS3 := vExprInstSub_snoc es'.reverse a 0 T
    rw [Nat.zero_add, hLenEs] at hS1 hS2 hS3
    simpa [List.reverse_cons, hS1, hS2, hS3] using hIH

private def natRecTele3 (l : VLevel) : List VExpr :=
  [ .forallE (.const vNameNat []) (.sort l),
    .app (.bvar 0) (.const vNameNatZero []),
    .forallE (.const vNameNat [])
      (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ]

private def natRecTele4 (l : VLevel) : List VExpr :=
  natRecTele3 l ++ [.const vNameNat []]

private def natRecUs3 (l : VLevel) : List VLevel :=
  [.imax (.succ .zero) (.succ l), l, .imax (.succ .zero) (.imax l l)]

private def natRecUs4 (l : VLevel) : List VLevel :=
  natRecUs3 l ++ [.succ .zero]

include H in
/-- Shared binder and body `HasTypeB` derivations for `Nat.rec` and both iota rules! -/
private theorem natRec_tele_typing
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v]) (Δ : List VExpr) :
    let t3 := natRecTele3 l
    let t4 := natRecTele4 l
    let u3 := natRecUs3 l
    let u4 := natRecUs4 l
    (∀ (i : Nat) (hi : i < t3.length),
      HasTypeB InBound bud env U v ((t3.take i).reverse ++ Δ) (t3[i]'hi)
        (.sort (u3[i]'(by simpa [t3, u3, natRecTele3, natRecUs3] using hi)))) ∧
    (∀ (i : Nat) (hi : i < t4.length),
      HasTypeB InBound bud env U v ((t4.take i).reverse ++ Δ) (t4[i]'hi)
        (.sort (u4[i]'(by simpa [t4, u4, natRecTele4, natRecTele3, natRecUs4,
          natRecUs3] using hi)))) ∧
    HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.app (.bvar 2) (.const vNameNatZero [])) (.sort l) ∧
    HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.const vNameNatZero [])) (.app (.bvar 2) (.const vNameNatZero [])) ∧
    HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.bvar 1) (.app (.bvar 2) (.const vNameNatZero [])) ∧
    HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.app (.bvar 3) (.bvar 0)) (.sort l) ∧
    HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) (.sort l) ∧
    HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.app (.const vNameNatSucc []) (.bvar 0)))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) ∧
    HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0)))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
  intro t3 t4 u3 u4
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBimL : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hNC : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
  have hZC : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSC : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  have hRC : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat.mkRec [l])
      (natRecTyB.instL [l]) := fun _ =>
    .constDF hcR rfl rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl)
      (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (VLevel.listEquiv_refl _)
      (by simpa using hokR)
  let mT := VExpr.forallE (.const vNameNat []) (.sort l)
  let zT := VExpr.app (.bvar 0) (.const vNameNatZero [])
  let sT := VExpr.forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hT0 : HasTypeB InBound bud env U v Δ mT (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallEDF H.inBound_one hBs (hNC Δ) (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
  have hT1 : HasTypeB InBound bud env U v (mT :: Δ) zT (.sort l) := by
    have hB0 : HasTypeB InBound bud env U v (mT :: Δ) (.bvar 0)
        (.forallE (.const vNameNat []) (.sort l)) := .bvar .zero
    simpa [HasTypeB, zT, VExpr.inst] using IsDefEqB.appDF hB0 (hZC _)
  have hT2 : HasTypeB InBound bud env U v (zT :: mT :: Δ) sT
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hB2 : HasTypeB InBound bud env U v (.const vNameNat [] :: zT :: mT :: Δ) (.bvar 2)
        (.forallE (.const vNameNat []) (.sort l)) := .bvar (.succ (.succ .zero))
    have hM0 : HasTypeB InBound bud env U v (.const vNameNat [] :: zT :: mT :: Δ)
        (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hB2 (.bvar .zero)
    have hS1 : HasTypeB InBound bud env U v
        (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] :: zT :: mT :: Δ)
        (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
      have hB1 : HasTypeB InBound bud env U v
          (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] :: zT :: mT :: Δ) (.bvar 1)
          (.const vNameNat []) := .bvar (.succ .zero)
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSC _) hB1
    have hMS1 : HasTypeB InBound bud env U v
        (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] :: zT :: mT :: Δ)
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
      have hB3 : HasTypeB InBound bud env U v
          (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] :: zT :: mT :: Δ) (.bvar 3)
          (.forallE (.const vNameNat []) (.sort l)) := .bvar (.succ (.succ (.succ .zero)))
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hB3 hS1
    exact .forallEDF H.inBound_one hBimL (hNC _) (.forallEDF hBl hBl hM0 hMS1)
  have hTele3 : ∀ (i : Nat) (hi : i < t3.length),
      HasTypeB InBound bud env U v ((t3.take i).reverse ++ Δ) (t3[i]'hi)
        (.sort (u3[i]'(by simpa [t3, u3, natRecTele3, natRecUs3] using hi))) := by
    intro i hi
    match i with
    | 0 => exact hT0
    | 1 => exact hT1
    | 2 => exact hT2
    | n + 3 => exact absurd hi (by simp [t3, natRecTele3])
  have hTele4 : ∀ (i : Nat) (hi : i < t4.length),
      HasTypeB InBound bud env U v ((t4.take i).reverse ++ Δ) (t4[i]'hi)
        (.sort (u4[i]'(by simpa [t4, u4, natRecTele4, natRecTele3, natRecUs4,
          natRecUs3] using hi))) := by
    intro i hi
    match i with
    | 0 => exact hT0
    | 1 => exact hT1
    | 2 => exact hT2
    | 3 => exact hNC _
    | n + 4 => exact absurd hi (by simp [t4, natRecTele4, natRecTele3])
  have hRet3 : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.app (.bvar 2) (.const vNameNatZero [])) (.sort l) := by
    have hB2 : HasTypeB InBound bud env U v (t3.reverse ++ Δ) (.bvar 2)
        (.forallE (.const vNameNat []) (.sort l)) := .bvar (.succ (.succ .zero))
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hB2 (hZC _)
  have hRec3App : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.const vNameNatZero [])) (.app (.bvar 2) (.const vNameNatZero [])) := by
    have hB2 : HasTypeB InBound bud env U v (t3.reverse ++ Δ) (.bvar 2)
        (.forallE (.const vNameNat []) (.sort l)) := .bvar (.succ (.succ .zero))
    have hB1 : HasTypeB InBound bud env U v (t3.reverse ++ Δ) (.bvar 1)
        (.app (.bvar 2) (.const vNameNatZero [])) := .bvar (.succ .zero)
    have hB0 : HasTypeB InBound bud env U v (t3.reverse ++ Δ) (.bvar 0)
        (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 3) (.bvar 0))
            (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1))))) := .bvar .zero
    have hR1 : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
        (.app (.const vNameNat.mkRec [l]) (.bvar 2))
        (.forallE (.app (.bvar 2) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 4) (.bvar 0))
                (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 5) (.bvar 0))))) :=
      IsDefEqB.appDF (hRC (t3.reverse ++ Δ)) hB2
    have hR2 : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
        (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 3) (.bvar 0))
              (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (.bvar 4) (.bvar 0)))) :=
      IsDefEqB.appDF hR1 hB1
    have hR3 : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
        (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) :=
      IsDefEqB.appDF hR2 hB0
    exact IsDefEqB.appDF hR3 (hZC _)
  have hRhs3 : HasTypeB InBound bud env U v (t3.reverse ++ Δ)
      (.bvar 1) (.app (.bvar 2) (.const vNameNatZero [])) := .bvar (.succ .zero)
  have hRec4App : ∀ arg, HasTypeB InBound bud env U v (t4.reverse ++ Δ) arg (.const vNameNat []) →
      HasTypeB InBound bud env U v (t4.reverse ++ Δ)
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) arg)
        (.app (.bvar 3) arg) := fun arg harg => by
    have hB3 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 3)
        (.forallE (.const vNameNat []) (.sort l)) := .bvar (.succ (.succ (.succ .zero)))
    have hB2 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 2)
        (.app (.bvar 3) (.const vNameNatZero [])) := .bvar (.succ (.succ .zero))
    have hB1 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 1)
        (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 4) (.bvar 0))
            (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := .bvar (.succ .zero)
    have hR1 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
        (.app (.const vNameNat.mkRec [l]) (.bvar 3))
        (.forallE (.app (.bvar 3) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 5) (.bvar 0))
                (.app (.bvar 6) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 6) (.bvar 0))))) :=
      IsDefEqB.appDF (hRC (t4.reverse ++ Δ)) hB3
    have hR2 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
        (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 4) (.bvar 0))
              (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (.bvar 5) (.bvar 0)))) :=
      IsDefEqB.appDF hR1 hB2
    have hR3 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
        (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.forallE (.const vNameNat []) (.app (.bvar 4) (.bvar 0))) :=
      IsDefEqB.appDF hR2 hB1
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hR3 harg
  have hB3_4 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 3) mT :=
    .bvar (.succ (.succ (.succ .zero)))
  have hN0_4 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 0) (.const vNameNat []) :=
    .bvar .zero
  have hS0_4 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.const vNameNatSucc []) (.bvar 0)) (.const vNameNat []) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSC _) hN0_4
  have hRet4N : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.bvar 3) (.bvar 0)) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hB3_4 hN0_4
  have hRet4S : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hB3_4 hS0_4
  have hRhs4 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0)))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
    have hB1 : HasTypeB InBound bud env U v (t4.reverse ++ Δ) (.bvar 1)
        (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 4) (.bvar 0))
            (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := .bvar (.succ .zero)
    have hS1 : HasTypeB InBound bud env U v (t4.reverse ++ Δ)
        (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0))
          (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1)))) :=
      IsDefEqB.appDF hB1 hN0_4
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqB.appDF hS1 (hRec4App (.bvar 0) hN0_4)
  exact ⟨hTele3, hTele4, hRet3, hRec3App, hRhs3, hRet4N, hRet4S, hRec4App _ hS0_4, hRhs4⟩

private theorem gNatRecStep_rel (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hdZ : env.defeqs natIotaZeroDfB) (hdS : env.defeqs natIotaSuccDfB)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfB [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfB [l.eval v])
    {mot cz cs : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v (gNatMotTy H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v (gNatSuccMinorTy H bud env U v mot)))
    {Δ : List VExpr} {em ecz ecs : VExpr}
    (hrm : gEffRel H bud env U v (gNatMotTy H bud env U v l) mot Δ em)
    (hrz : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz)
    (hrs : gEffRel H bud env U v (gNatSuccMinorTy H bud env U v mot) cs Δ ecs)
    {n : H.Val} (hvn : ValidGNat H bud env U v n) {en : VExpr}
    (hrn : gEffRel H bud env U v (gNatType H bud env U v) n Δ en) :
    gEffRel H bud env U v (gApp H mot n) (gNatRecStep H bud env U v l mot cz cs n) Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) en) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBimL : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBimL
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [hCarN, mem_gNatCar_iff]; exact .zero
  obtain ⟨_, _, hAppMem, hSsMem, hEmSpec⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  obtain ⟨hEmTy, _, hEmApp, hSsSyn⟩ := hEmSpec hmot hrm
  have hZrel : gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ
      (.const vNameNatZero []) := by
    rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS .zero, gNatRelVal_zero]
    unfold gNatZeroSyn; rw [decKSet_encKSet]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hCzTy : HasTypeB InBound bud env U v Δ ecz (.app em (.const vNameNatZero [])) :=
    isDefEqB_of_gEffRel_both H hBl (hAppMem hmot hZ_mem) hcz (hEmApp hZ_mem hZrel) hrz hrz
  have hCsTy : HasTypeB InBound bud env U v Δ ecs
      (.forallE (.const vNameNat [])
        (.forallE (.app (em.liftN 1 0) (.bvar 0))
          (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) :=
    isDefEqB_of_gEffRel_both H hBimS (hSsMem hmot) hcs hSsSyn hrs hrs
  have hSC : HasTypeB InBound bud env U v Δ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  obtain ⟨hTele3, hTele4, _, hLhs3, hRhs3, _, _, hLhs4, hRhs4⟩ :=
    natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ
  have hUs3B : ∀ u ∈ natRecUs3 l, InBound (u.eval v) := fun u hu => by
    simp only [natRecUs3, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl; exact hBim0; exact hBl; exact hBimS
  have hEs3Ty : ∀ (i : Nat) (hi : i < (natRecTele3 l).length),
      HasTypeB InBound bud env U v Δ ([em, ecz, ecs][i]'(by simpa [natRecTele3] using hi))
        (vExprInstSub ([em, ecz, ecs].take i).reverse 0 ((natRecTele3 l)[i]'hi)) := by
    intro i hi
    match i with
    | 0 => simpa [natRecTele3, vExprInstSub] using hEmTy
    | 1 => simpa [natRecTele3, vExprInstSub, VExpr.liftN_zero] using hCzTy
    | 2 => simpa [natRecTele3, vExprInstSub, VExpr.liftN_zero] using hCsTy
    | n + 3 => exact absurd hi (by simp [natRecTele3])
  induction hvn generalizing en with
  | zero =>
    rw [gNatRecStep_zero]
    have hRecEq := gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
      hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcz hcs hZ_mem
      hrm hrm hrz hrz hrs hrs hZrel hrn (hEmApp hZ_mem hZrel)
    have hEx : IsDefEqB InBound bud env U v Δ (natIotaZeroDfB.lhs.instL [l])
        (natIotaZeroDfB.rhs.instL [l]) (natIotaZeroDfB.type.instL [l]) :=
      .extra hdZ rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (by simpa using hokDZ)
    have hPeel := isDefEqB_peel_lams bud env U v hcl (tele := natRecTele3 l) (us := natRecUs3 l)
      (es := [em, ecz, ecs]) rfl rfl hUs3B hEx hTele3 hLhs3 hRhs3 hEs3Ty
    simp only [VExpr.instL, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, vExprInstSub, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
      List.getElem?_cons_zero, List.getElem?_cons_succ, VExpr.liftN_zero] at hPeel
    exact gEffRel_closed_isDefEqB H bud env U v hBl (hAppMem hmot hZ_mem) hcz hrz
      (hEmApp hZ_mem hZrel) (.trans (.symm hPeel) hRecEq)
  | @succ x hvx ih =>
    rw [gNatRecStep_succ H bud env U v l mot cz cs hvx]
    have hxMem : H.mem x (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [hCarN, mem_gNatCar_iff]; exact hvx
    have hSxMem : H.mem (gNatSuccNode H x) (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [hCarN, mem_gNatCar_iff]; exact .succ hvx
    have hSuccEn := (gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS (.succ hvx)).mp hrn
    rw [gNatRelVal_succ H bud env U v hvx] at hSuccEn
    unfold gNatSuccSyn at hSuccEn; rw [decKSet_encKSet] at hSuccEn
    obtain ⟨ex, hexRel, _⟩ := hSuccEn
    have hrx : gEffRel H bud env U v (gNatType H bud env U v) x Δ ex :=
      (gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS hvx).mpr hexRel
    have hIhRel := ih hrx
    have hRecXMem := gNatRecStep_mem H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
      hmot hcz hcs hvx
    have hPiInner : ∀ k, H.mem k (gEffCar H bud env U v (gNatType H bud env U v)) →
        H.mem (gPi H bud env U v (gApp H mot k) fun _ => gApp H mot (gNatSuccNode H k))
          (gSortCar H bud env U v (.imax l l)) := fun k hk =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl (hAppMem hmot hk)
        fun _ _ => hAppMem hmot (by rw [hCarN, mem_gNatCar_iff] at hk ⊢; exact .succ hk)).2
    have hCsXMem := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBimL hNT hPiInner hcs hxMem
    have hCsXRel := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBimL hNT hPiInner hcs hxMem hrs hrx
    have hCsAppRel := gEffRel_gPi_elim H bud env U v hcl hvPos hwl hwl hBl hBl
      (hAppMem hmot hxMem) (fun _ _ => hAppMem hmot hSxMem) hCsXMem hRecXMem hCsXRel hIhRel
    have hCsAppMem := gApp_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl
      (hAppMem hmot hxMem) (fun _ _ => hAppMem hmot hSxMem) hCsXMem hRecXMem
    have hExTy : HasTypeB InBound bud env U v Δ ex (.const vNameNat []) :=
      isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hxMem
        (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ) hrx hrx
    have hSexRel : gEffRel H bud env U v (gNatType H bud env U v) (gNatSuccNode H x) Δ
        (.app (.const vNameNatSucc []) ex) := by
      rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS (.succ hvx),
        gNatRelVal_succ H bud env U v hvx]
      unfold gNatSuccSyn; rw [decKSet_encKSet]
      exact ⟨ex, hexRel, by simpa [VExpr.inst] using IsDefEqB.appDF hSC hExTy⟩
    have hRecEq := gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
      hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcz hcs hSxMem
      hrm hrm hrz hrz hrs hrs hSexRel hrn (hEmApp hSxMem hSexRel)
    have hExIota : IsDefEqB InBound bud env U v Δ (natIotaSuccDfB.lhs.instL [l])
        (natIotaSuccDfB.rhs.instL [l]) (natIotaSuccDfB.type.instL [l]) :=
      .extra hdS rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (by simpa using hokDS)
    have hUs4B : ∀ u ∈ natRecUs4 l, InBound (u.eval v) := fun u hu => by
      simp only [natRecUs4, List.mem_append, List.mem_singleton] at hu
      rcases hu with h | rfl; exact hUs3B u h; exact H.inBound_one
    have hEs4Ty : ∀ (i : Nat) (hi : i < (natRecTele4 l).length),
        HasTypeB InBound bud env U v Δ
          ([em, ecz, ecs, ex][i]'(by simpa [natRecTele4, natRecTele3] using hi))
          (vExprInstSub ([em, ecz, ecs, ex].take i).reverse 0 ((natRecTele4 l)[i]'hi)) := by
      intro i hi
      match i with
      | 0 => simpa [natRecTele4, natRecTele3, vExprInstSub] using hEmTy
      | 1 => simpa [natRecTele4, natRecTele3, vExprInstSub, VExpr.liftN_zero] using hCzTy
      | 2 => simpa [natRecTele4, natRecTele3, vExprInstSub, VExpr.liftN_zero] using hCsTy
      | 3 => simpa [natRecTele4, natRecTele3, vExprInstSub] using hExTy
      | n + 4 => exact absurd hi (by simp [natRecTele4, natRecTele3])
    have hPeel := isDefEqB_peel_lams bud env U v hcl (tele := natRecTele4 l) (us := natRecUs4 l)
      (es := [em, ecz, ecs, ex]) rfl rfl hUs4B hExIota hTele4 hLhs4 hRhs4 hEs4Ty
    simp only [VExpr.instL, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, vExprInstSub, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
      List.getElem?_cons_zero, List.getElem?_cons_succ, VExpr.liftN_zero] at hPeel
    exact gEffRel_closed_isDefEqB H bud env U v hBl (hAppMem hmot hSxMem) hCsAppMem hCsAppRel
      (hEmApp hSxMem hSexRel) (.trans (.symm hPeel) hRecEq)
  | @neut φ hφ hTm =>
    rw [gNatRecStep_neut H bud env U v l mot cz cs hφ hTm]
    have hnMem : H.mem (gNatNeutNode H φ) (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [hCarN, mem_gNatCar_iff]; exact .neut hφ hTm
    have hMn := hAppMem hmot hnMem
    have hGT := mem_gSortCar_isGTypeAt H bud env U v hMn
    obtain ⟨_, _, _, synM, _, _, reflM, _, hMeq, _, _, _, _, _, _, _, hreflM⟩ := hGT
    have hIsM := isGType_of_mem_gSortCar H bud env U v hBl hMn
    rw [gEffRefl_of_isGType H bud env U v hIsM, gEffRel_of_isGType H bud env U v hIsM, hMeq,
      gReflMap_gType, gRelMap_gType]
    have hNeutTm : IsTmSyn InBound bud env U v (decKSet H synM)
        (decKSet H (encKSet H (natRecNeutSyn H bud env U v l mot cz cs (gNatNeutNode H φ)))) := by
      have hEq1 : decKSet H (encKSet H (natRecNeutSyn H bud env U v l mot cz cs
          (gNatNeutNode H φ))) = natRecNeutSyn H bud env U v l mot cz cs (gNatNeutNode H φ) := by
        funext Δ' e'; exact propext (decKSet_encKSet H _ Δ' e')
      rw [hEq1, ← gSyn_gType H _ _ _ synM _ _ _ _, ← hMeq]
      exact natRecNeutSyn_isTmSyn H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
        hwl hBs hokR hmot hcz hcs hnMem
    refine (hreflM _ (encKSet_mem_powerset H _)).2 hNeutTm Δ _ ?_
    rw [decKSet_encKSet]
    refine ⟨em, ecz, ecs, en, .app em en, hrm, hrz, hrs, hrn, hEmApp hnMem hrn, ?_⟩
    exact gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
      hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcz hcs hnMem
      hrm hrm hrz hrz hrs hrs hrn hrn (hEmApp hnMem hrn)

/-- Shared binder-level properties for `natRecTele3 l` and `natRecTele4 l` for `curriedGPi_*`! -/
private theorem natRec_tele_curried_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {M : VName → List VLevel → H.Val}
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let t3 := natRecTele3 l
    let t4 := natRecTele4 l
    let u3 := natRecUs3 l
    let u4 := natRecUs4 l
    (∀ u ∈ u3, u.WF U ∧ InBound (u.eval v)) ∧
    (∀ u ∈ u4, u.WF U ∧ InBound (u.eval v)) ∧
    (∀ (i : Nat) (hi : i < t3.length), (t3[i]'hi).ClosedN i) ∧
    (∀ (i : Nat) (hi : i < t4.length), (t4[i]'hi).ClosedN i) ∧
    (∀ (i : Nat) (hi : i < t3.length) (xs : List H.Val),
      GTeleMem H bud env U v M [] (t3.take i) xs →
      H.mem (gEval H bud env U v M xs.reverse (t3[i]'hi))
        (gSortCar H bud env U v (u3[i]'(by simpa [t3, u3, natRecTele3, natRecUs3] using hi)))) ∧
    (∀ (i : Nat) (hi : i < t4.length) (xs : List H.Val),
      GTeleMem H bud env U v M [] (t4.take i) xs →
      H.mem (gEval H bud env U v M xs.reverse (t4[i]'hi))
        (gSortCar H bud env U v (u4[i]'(by simpa [t4, u4, natRecTele4, natRecTele3,
          natRecUs4, natRecUs3] using hi)))) ∧
    (∀ (Δ' : List VExpr) (i : Nat) (hi : i < t3.length) (xs : List H.Val) (es : List VExpr),
      GTeleRel H bud env U v M [] (t3.take i) xs Δ' es →
      decKSet H (gSyn H (gEval H bud env U v M xs.reverse (t3[i]'hi))) Δ'
        (vExprInstSub es.reverse 0 (t3[i]'hi))) ∧
    (∀ (Δ' : List VExpr) (i : Nat) (hi : i < t4.length) (xs : List H.Val) (es : List VExpr),
      GTeleRel H bud env U v M [] (t4.take i) xs Δ' es →
      decKSet H (gSyn H (gEval H bud env U v M xs.reverse (t4[i]'hi))) Δ'
        (vExprInstSub es.reverse 0 (t4[i]'hi))) := by
  intro t3 t4 u3 u4
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBimL : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBimL
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [hCarN, mem_gNatCar_iff]; exact .zero
  obtain ⟨hS0Mem, hS0Syn, hAppMem, hSsMem, hEmSpec⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  have hSuccEq : ∀ mot,
      (gPi H bud env U v (gNatType H bud env U v) fun k =>
        gPi H bud env U v (gApp H mot k) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) k)) =
      gNatSuccMinorTy H bud env U v mot := fun mot => by
    unfold gNatSuccMinorTy gNatSuccVal
    exact gPi_congr H bud env U v fun k hk =>
      gPi_congr H bud env U v fun _ _ => by rw [gApp_gLam H bud env U v hk]
  have hu3 : ∀ u ∈ u3, u.WF U ∧ InBound (u.eval v) := fun u hu => by
    simp only [u3, natRecUs3, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨⟨trivial, hwl⟩, hBim0⟩
    · exact ⟨hwl, hBl⟩
    · exact ⟨⟨trivial, hwl, hwl⟩, hBimS⟩
  have hu4 : ∀ u ∈ u4, u.WF U ∧ InBound (u.eval v) := fun u hu => by
    simp only [u4, natRecUs4, List.mem_append, List.mem_singleton] at hu
    rcases hu with h | rfl; exact hu3 u h; exact ⟨trivial, H.inBound_one⟩
  have hCl3 : ∀ (i : Nat) (hi : i < t3.length), (t3[i]'hi).ClosedN i := by
    intro i hi; match i with
    | 0 => exact ⟨trivial, trivial⟩
    | 1 => exact ⟨Nat.zero_lt_one, trivial⟩
    | 2 => simp [t3, natRecTele3, VExpr.ClosedN]
    | n + 3 => exact absurd hi (by simp [t3, natRecTele3])
  have hCl4 : ∀ (i : Nat) (hi : i < t4.length), (t4[i]'hi).ClosedN i := by
    intro i hi; match i with
    | 0 => exact ⟨trivial, trivial⟩
    | 1 => exact ⟨Nat.zero_lt_one, trivial⟩
    | 2 => simp [t4, natRecTele4, natRecTele3, VExpr.ClosedN]
    | 3 => exact trivial
    | n + 4 => exact absurd hi (by simp [t4, natRecTele4, natRecTele3])
  have hSort3 : ∀ (i : Nat) (hi : i < t3.length) (xs : List H.Val),
      GTeleMem H bud env U v M [] (t3.take i) xs →
      H.mem (gEval H bud env U v M xs.reverse (t3[i]'hi))
        (gSortCar H bud env U v (u3[i]'(by simpa [t3, u3, natRecTele3, natRecUs3] using hi))) := by
    intro i hi xs hxs
    match i with
    | 0 =>
      cases hxs
      change H.mem (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)))
        (gSortCar H bud env U v (.imax (.succ .zero) (.succ l)))
      dsimp only [gEval]; rw [hMN]; exact hS0Mem
    | 1 =>
      cases hxs; rename_i hm htl; cases htl
      rename_i x
      change H.mem x (gEffCar H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)))) at hm
      change H.mem (gEval H bud env U v M [x] (.app (.bvar 0) (.const vNameNatZero [])))
        (gSortCar H bud env U v l)
      dsimp only [gEval, List.getD, List.getElem?_cons_zero, Option.getD_some] at hm ⊢
      rw [hMN] at hm; rw [hMZ]
      exact hAppMem hm hZ_mem
    | 2 =>
      cases hxs; rename_i x _ hm htl; cases htl; rename_i y _ _ htl2; cases htl2
      change H.mem x (gEffCar H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)))) at hm
      change H.mem (gEval H bud env U v M [y, x] (.forallE (.const vNameNat [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))))
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax l l)))
      dsimp only [gEval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hm ⊢
      rw [hMN] at hm; rw [hMN, hMS, hSuccEq]
      exact hSsMem hm
    | n + 3 => exact absurd hi (by simp [t3, natRecTele3])
  have hSort4 : ∀ (i : Nat) (hi : i < t4.length) (xs : List H.Val),
      GTeleMem H bud env U v M [] (t4.take i) xs →
      H.mem (gEval H bud env U v M xs.reverse (t4[i]'hi))
        (gSortCar H bud env U v
          (u4[i]'(by simpa [t4, u4, natRecTele4, natRecTele3, natRecUs4,
            natRecUs3] using hi))) := by
    intro i hi xs hxs
    match i with
    | 0 => exact hSort3 0 (by simp [t3, natRecTele3]) xs hxs
    | 1 => exact hSort3 1 (by simp [t3, natRecTele3]) xs hxs
    | 2 => exact hSort3 2 (by simp [t3, natRecTele3]) xs hxs
    | 3 =>
      change H.mem (gEval H bud env U v M xs.reverse (.const vNameNat []))
        (gSortCar H bud env U v (.succ .zero))
      dsimp only [gEval]; rw [hMN]; exact hNT
    | n + 4 => exact absurd hi (by simp [t4, natRecTele4, natRecTele3])
  have hSyn3 : ∀ (Δ' : List VExpr) (i : Nat) (hi : i < t3.length) (xs : List H.Val)
      (es : List VExpr), GTeleRel H bud env U v M [] (t3.take i) xs Δ' es →
      decKSet H (gSyn H (gEval H bud env U v M xs.reverse (t3[i]'hi))) Δ'
        (vExprInstSub es.reverse 0 (t3[i]'hi)) := by
    intro Δ' i hi xs es hrel
    match i with
    | 0 =>
      cases hrel
      change decKSet H (gSyn H (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l))))
        Δ' (vExprInstSub [] 0 (.forallE (.const vNameNat []) (.sort l)))
      dsimp only [gEval, vExprInstSub]; rw [hMN]; exact hS0Syn Δ'
    | 1 =>
      cases hrel; rename_i hm hrm htl; cases htl
      rename_i x em
      change H.mem x (gEffCar H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)))) at hm
      change gEffRel H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l))) x Δ' em at hrm
      change decKSet H
        (gSyn H (gEval H bud env U v M [x] (.app (.bvar 0) (.const vNameNatZero []))))
        Δ' (vExprInstSub [em] 0 (.app (.bvar 0) (.const vNameNatZero [])))
      dsimp only [gEval, List.getD, List.getElem?_cons_zero, Option.getD_some,
        vExprInstSub] at hm hrm ⊢
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.getElem?_cons_zero,
        VExpr.liftN_zero]
      rw [hMN] at hm hrm; rw [hMZ]
      have hZrel : gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ'
          (.const vNameNatZero []) := by
        rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS .zero, gNatRelVal_zero]
        unfold gNatZeroSyn; rw [decKSet_encKSet]
        exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
      exact (hEmSpec hm hrm).2.2.1 hZ_mem hZrel
    | 2 =>
      cases hrel; rename_i x _ em _ hm hrm htl; cases htl; rename_i y _ ecz _ _ _ htl2; cases htl2
      change H.mem x (gEffCar H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)))) at hm
      change gEffRel H bud env U v
        (gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l))) x Δ' em at hrm
      change decKSet H (gSyn H (gEval H bud env U v M [y, x] (.forallE (.const vNameNat [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))))) Δ'
        (vExprInstSub [ecz, em] 0 (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))))
      dsimp only [gEval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, vExprInstSub] at hm hrm ⊢
      simp only [show (0 : Nat) < 1 from by decide,
        show (1 : Nat) < 2 from by decide, show ¬ (2 : Nat) < 1 from by decide,
        show ¬ (3 : Nat) < 2 from by decide, ↓reduceIte]
      rw [hMN] at hm hrm; rw [hMN, hMS, hSuccEq]
      exact (hEmSpec hm hrm).2.2.2
    | n + 3 => exact absurd hi (by simp [t3, natRecTele3])
  have hSyn4 : ∀ (Δ' : List VExpr) (i : Nat) (hi : i < t4.length) (xs : List H.Val)
      (es : List VExpr), GTeleRel H bud env U v M [] (t4.take i) xs Δ' es →
      decKSet H (gSyn H (gEval H bud env U v M xs.reverse (t4[i]'hi))) Δ'
        (vExprInstSub es.reverse 0 (t4[i]'hi)) := by
    intro Δ' i hi xs es hrel
    match i with
    | 0 => exact hSyn3 Δ' 0 (by simp [t3, natRecTele3]) xs es hrel
    | 1 => exact hSyn3 Δ' 1 (by simp [t3, natRecTele3]) xs es hrel
    | 2 => exact hSyn3 Δ' 2 (by simp [t3, natRecTele3]) xs es hrel
    | 3 =>
      change decKSet H (gSyn H (gEval H bud env U v M xs.reverse (.const vNameNat []))) Δ'
        (vExprInstSub es.reverse 0 (.const vNameNat []))
      dsimp only [gEval, vExprInstSub]; rw [hMN]
      unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ'
    | n + 4 => exact absurd hi (by simp [t4, natRecTele4, natRecTele3])
  exact ⟨hu3, hu4, hCl3, hCl4, hSort3, hSort4, hSyn3, hSyn4⟩

/-- Helper: extract argument `HasTypeB` typings from `GTeleRel` on `tele.take k`! -/
private theorem gTeleRel_args_hasTypeB {M : VName → List VLevel → H.Val}
    {tele : List VExpr} {us : List VLevel} {xs : List H.Val} {Δ : List VExpr} {es : List VExpr}
    (hlen : tele.length = us.length)
    (hBus : ∀ u ∈ us, InBound (u.eval v))
    (hSort : ∀ (i : Nat) (hi : i < tele.length) (ys : List H.Val),
      GTeleMem H bud env U v M [] (tele.take i) ys →
      H.mem (gEval H bud env U v M ys.reverse (tele[i]'hi))
        (gSortCar H bud env U v (us[i]'(by omega))))
    (hSyn : ∀ (i : Nat) (hi : i < tele.length) (ys : List H.Val) (fs : List VExpr),
      GTeleRel H bud env U v M [] (tele.take i) ys Δ fs →
      decKSet H (gSyn H (gEval H bud env U v M ys.reverse (tele[i]'hi))) Δ
        (vExprInstSub fs.reverse 0 (tele[i]'hi)))
    {k : Nat} (hk : k ≤ tele.length)
    (hrel : GTeleRel H bud env U v M [] (tele.take k) xs Δ es) :
    es.length = k ∧
    ∀ (i : Nat) (hi : i < k),
      HasTypeB InBound bud env U v Δ (es[i]'(by have := hrel.length_eq; simp at this; omega))
        (vExprInstSub (es.take i).reverse 0 (tele[i]'(by omega))) := by
  have hTakeLen : (tele.take k).length = k := List.length_take_of_le hk
  have hLen := hrel.length_eq
  have hEsLen : es.length = k := by omega
  refine ⟨hEsLen, fun i hi => ?_⟩
  have haux : ∀ {ρ : List H.Val} {ts : List VExpr} {ys : List H.Val} {Δ0 : List VExpr}
      {fs : List VExpr}
      (hR : GTeleRel H bud env U v M ρ ts ys Δ0 fs) (j : Nat) (hj : j < ts.length),
      GTeleRel H bud env U v M ρ (ts.take j) (ys.take j) Δ0 (fs.take j) ∧
      H.mem (ys[j]'(by have := hR.length_eq; omega))
        (gEffCar H bud env U v (gEval H bud env U v M ((ys.take j).reverse ++ ρ) (ts[j]'hj))) ∧
      gEffRel H bud env U v (gEval H bud env U v M ((ys.take j).reverse ++ ρ) (ts[j]'hj))
        (ys[j]'(by have := hR.length_eq; omega)) Δ0 (fs[j]'(by have := hR.length_eq; omega)) := by
    intro ρ ts ys Δ0 fs hR; induction hR with
    | nil => intro j hj; cases hj
    | @cons ρ' A rest x xs' Δ' ea fs' hx hea htl ih =>
      intro j hj
      cases j with
      | zero => exact ⟨.nil, hx, hea⟩
      | succ j' =>
        obtain ⟨hR', hm', hr'⟩ := ih j' (Nat.lt_of_succ_lt_succ hj)
        refine ⟨.cons hx hea hR', ?_, ?_⟩
        · simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hm'
        · simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hr'
  obtain ⟨hRelI, hMemI, hEffI⟩ := haux hrel i (by rw [hTakeLen]; exact hi)
  have hTkEq : (tele.take k).take i = tele.take i := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [hTkEq] at hRelI
  simp only [List.append_nil, List.getElem_take] at hMemI hEffI
  have hiT : i < tele.length := Nat.lt_of_lt_of_le hi hk
  exact isDefEqB_of_gEffRel_both H (hBus _ (List.getElem_mem (by omega)))
    (hSort i hiT (xs.take i) hRelI.to_mem) hMemI (hSyn i hiT (xs.take i) (es.take i) hRelI)
    hEffI hEffI

/-- Shared `curriedGPi_gSpineSyn` typing discharge for `VExpr.foralls (tele.drop k) ret`. -/
private theorem gTele_drop_foralls_hasTypeB (hcl : env.Closed) {M : VName → List VLevel → H.Val}
    {tele : List VExpr} {us : List VLevel} {ret : VExpr} {w : VLevel}
    (hlen : tele.length = us.length) (hBus : ∀ u ∈ us, InBound (u.eval v))
    (hBw : InBound (w.eval v))
    (hSort : ∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
      GTeleMem H bud env U v M [] (tele.take i) xs →
      H.mem (gEval H bud env U v M xs.reverse (tele[i]'hi))
        (gSortCar H bud env U v (us[i]'(by omega))))
    {pre Δ' : List VExpr}
    (hSyn : ∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val) (es : List VExpr),
      GTeleRel H bud env U v M [] (tele.take i) xs Δ' es →
      decKSet H (gSyn H (gEval H bud env U v M xs.reverse (tele[i]'hi))) Δ'
        (vExprInstSub es.reverse 0 (tele[i]'hi)))
    (hTele : ∀ (i : Nat) (hi : i < tele.length),
      HasTypeB InBound bud env U v ((tele.take i).reverse ++ Δ') (tele[i]'hi)
        (.sort (us[i]'(by omega))))
    (hRet : HasTypeB InBound bud env U v (tele.reverse ++ Δ') ret (.sort w))
    {k : Nat} (hk : k ≤ tele.length) {xs : List H.Val} {es : List VExpr}
    (hrel : GTeleRel H bud env U v M [] (tele.take k) xs Δ' es) :
    HasTypeB InBound bud env U v Δ'
      (vExprInstSub (es.reverse ++ ([] : List VExpr).map (·.liftN pre.length 0)) 0
        (VExpr.foralls (tele.drop k) ret))
      (.sort (vLevelImaxList (us.drop k) w)) := by
  have hDropTy : HasTypeB InBound bud env U v ((tele.take k).reverse ++ Δ')
      (VExpr.foralls (tele.drop k) ret) (.sort (vLevelImaxList (us.drop k) w)) := by
    refine hasTypeB_foralls_of_tele H bud env U v (by simp [hlen])
      (fun u hu => hBus u (List.mem_of_mem_drop hu)) hBw ?_ ?_
    · intro i hi
      have hi' : k + i < tele.length := by simp at hi; omega
      have hCat : ((tele.drop k).take i).reverse ++ (tele.take k).reverse =
          (tele.take (k + i)).reverse := by
        rw [← List.reverse_append, List.take_drop,
          show tele.take k = (tele.take (k + i)).take k from by
            rw [List.take_take, Nat.min_eq_left (Nat.le_add_right k i)],
          List.take_append_drop]
      rw [← List.append_assoc, hCat]; simpa [List.getElem_drop] using hTele (k + i) hi'
    · rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop]; exact hRet
  obtain ⟨hEsLen, hArgs⟩ := gTeleRel_args_hasTypeB H bud env U v hlen hBus hSort hSyn hk hrel
  have hSub := isDefEqB_subst_tele bud env U v hcl (tele := tele.take k) (es := es)
    (by rw [List.length_take_of_le hk, hEsLen]) hDropTy (fun i hi => by
      have hi' : i < k := by rw [List.length_take_of_le hk] at hi; exact hi
      simpa [List.getElem_take] using hArgs i hi')
  simpa [HasTypeB, List.map_nil, List.append_nil, vExprInstSub] using hSub

private theorem gNat_succMinor_eq (mot : H.Val) :
    (gPi H bud env U v (gNatType H bud env U v) fun k =>
      gPi H bud env U v (gApp H mot k) fun _ =>
        gApp H mot (gApp H (gNatSuccVal H bud env U v) k)) =
      gNatSuccMinorTy H bud env U v mot := by
  unfold gNatSuccMinorTy gNatSuccVal
  exact gPi_congr H bud env U v fun k hk =>
    gPi_congr H bud env U v fun _ _ => by rw [gApp_gLam H bud env U v hk]

private theorem gNatRecVal_eq_curriedGLam {M : VName → List VLevel → H.Val}
    (hMN : M vNameNat [] = gNatType H bud env U v) (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v) (l : VLevel) :
    gNatRecVal H bud env U v l =
      curriedGLam H bud env U v M [] (natRecTele4 l) fun ρ =>
        gNatRecStep H bud env U v l (ρ.getD 3 H.empty) (ρ.getD 2 H.empty)
          (ρ.getD 1 H.empty) (ρ.getD 0 H.empty) := by
  unfold gNatRecVal
  change _ = curriedGLam H bud env U v M [] (natRecTele4 l) _
  dsimp only [natRecTele4, natRecTele3, curriedGLam, gEval, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons_append, List.nil_append]
  simp only [hMN, hMZ, hMS, gNatMotTy]
  exact gLam_congr H bud env U v fun mot _ =>
    gLam_congr H bud env U v fun _ _ => by rw [gNat_succMinor_eq]

private theorem gNatSucc_effRel (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokS : bud.okConst vNameNatSucc [])
    {n : H.Val} {Δ' : List VExpr} {en : VExpr}
    (hn : H.mem n (gEffCar H bud env U v (gNatType H bud env U v)))
    (hrn : gEffRel H bud env U v (gNatType H bud env U v) n Δ' en) :
    gEffRel H bud env U v (gNatType H bud env U v) (gNatSuccNode H n) Δ'
      (.app (.const vNameNatSucc []) en) := by
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hvn : ValidGNat H bud env U v n := by rwa [hCarN, mem_gNatCar_iff] at hn
  have hEnTy : HasTypeB InBound bud env U v Δ' en (.const vNameNat []) :=
    isDefEqB_of_gEffRel_both H (l := .succ .zero) H.inBound_one hNT hn
      (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ') hrn hrn
  rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS (.succ hvn),
    gNatRelVal_succ H bud env U v hvn]
  unfold gNatSuccSyn; rw [decKSet_encKSet]
  exact ⟨en, (gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS hvn).mp hrn,
    by simpa [HasTypeB, VExpr.instL, VExpr.inst] using IsDefEqB.appDF (.constDF hcS rfl rfl
      (fun _ h => by cases h) (fun _ h => by cases h) .nil hokS) hEnTy⟩

/-- Shared `hTopM` + `hGTT` + `hNoSort` helper for Pi-typed `Nat.rec` iota rules. -/
private theorem natRec_iota_ty_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} {A : VExpr} {rest : List VExpr} {u0 : VLevel}
    {usT : List VLevel} {ret : VExpr} {l : VLevel}
    (hlen : rest.length = usT.length) (hu0 : u0.WF U ∧ InBound (u0.eval v))
    (huT : ∀ u ∈ usT, u.WF U ∧ InBound (u.eval v)) (hwl : l.WF U) (hBl : InBound (l.eval v))
    (hSort : ∀ (i : Nat) (hi : i < (A :: rest).length) (xs : List H.Val),
      GTeleMem H bud env U v M [] ((A :: rest).take i) xs →
      H.mem (gEval H bud env U v M xs.reverse ((A :: rest)[i]'hi))
        (gSortCar H bud env U v ((u0 :: usT)[i]'(by simpa [hlen] using hi))))
    (hRetM : ∀ xs, GTeleMem H bud env U v M [] (A :: rest) xs →
      H.mem (gEval H bud env U v M xs.reverse ret) (gSortCar H bud env U v l))
    (hRetG : ∀ xs, GTeleMem H bud env U v M [] (A :: rest) xs →
      GTypeSem H bud env U v M (xs.reverse ++ []) ret) :
    H.mem (gEval H bud env U v M [] (VExpr.foralls (A :: rest) ret))
      (gSortCar H bud env U v (vLevelImaxList (u0 :: usT) l)) ∧
    GTypeSem H bud env U v M [] (VExpr.foralls (A :: rest) ret) ∧
    (∀ f l', H.mem f (gEffCar H bud env U v
        (gEval H bud env U v M [] (VExpr.foralls (A :: rest) ret))) →
      H.mem f (gSortCar H bud env U v l') → False) := by
  have huAll : ∀ u ∈ u0 :: usT, u.WF U ∧ InBound (u.eval v) := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | h; exact hu0; exact huT u h
  have hLenA : (A :: rest).length = (u0 :: usT).length := by simp [hlen]
  refine ⟨?_, ?_, ?_⟩
  · rw [gEval_foralls_eq_curriedGPi]
    exact curriedGPi_mem_gSortCar H bud env U v hcl hvPos hLenA huAll hwl hBl
      (fun i hi xs hxs => by simpa using hSort i hi xs hxs)
      (fun xs hxs => by simpa using hRetM xs hxs)
  · exact curriedGPi_gTypeSem H bud env U v hLenA huAll
      (fun i hi xs hxs => by simpa using hSort i hi xs hxs) hRetG
  · intro f l' hf hS
    have hA0 : H.mem (gEval H bud env U v M [] A) (gSortCar H bud env U v u0) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    have hTail : ∀ a, H.mem a (gEffCar H bud env U v (gEval H bud env U v M [] A)) →
        H.mem (gEval H bud env U v M [a] (VExpr.foralls rest ret))
          (gSortCar H bud env U v (vLevelImaxList usT l)) := fun a ha => by
      rw [gEval_foralls_eq_curriedGPi]
      exact curriedGPi_mem_gSortCar H bud env U v hcl hvPos hlen huT hwl hBl
        (fun i hi xs hxs => by
          have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (a :: xs) (.cons ha hxs)
          simpa [List.reverse_cons] using h1)
        (fun xs hxs => by
          have h1 := hRetM (a :: xs) (.cons ha hxs); simpa [List.reverse_cons] using h1)
    exact not_mem_gSortCar_of_mem_gPi H bud env U v hcl hvPos hu0.1
      (vLevelImaxList_wf U (fun u hu => (huT u hu).1) hwl) hu0.2
      (vLevelImaxList_inBound H v (fun u hu => (huT u hu).2) hBl) hA0 hTail hf hS

/-- Complete `const_ok` spec for `Nat.rec.{l}` (mem + GTypeSem + gSpineSyn + gEffRel)! -/
theorem gNatRecVal_spec (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hdZ : env.defeqs natIotaZeroDfB) (hdS : env.defeqs natIotaSuccDfB)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {M : VName → List VLevel → H.Val}
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfB [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfB [l.eval v]) :
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (natRecTyB.instL [l])) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (natRecTyB.instL [l]) ∧
    H.mem (gNatRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] (natRecTyB.instL [l]))) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (natRecTyB.instL [l]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (natRecTyB.instL [l]))
      (gNatRecVal H bud env U v l) Δ (.const vNameNat.mkRec [l])) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  obtain ⟨_, _, hAppMem, _, hEmSpec⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  obtain ⟨_, hu4, _, hCl4, _, hSort4, _, hSyn4⟩ :=
    natRec_tele_curried_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hMN hMZ hMS hwl hBs
  have hRetM : ∀ xs, GTeleMem H bud env U v M [] (natRecTele4 l) xs →
      H.mem (gEval H bud env U v M xs.reverse (.app (.bvar 3) (.bvar 0)))
        (gSortCar H bud env U v l) := by
    intro xs hxs
    cases hxs; rename_i hm h1; cases h1; rename_i _ h2
    cases h2; rename_i _ h3; cases h3; rename_i hn h4; cases h4
    simp only [gEval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMN] at hm hn ⊢
    exact hAppMem hm hn
  have hTopMem : H.mem (gEval H bud env U v M [] (natRecTyB.instL [l]))
      (gSortCar H bud env U v (vLevelImaxList (natRecUs4 l) l)) := by
    change H.mem (gEval H bud env U v M []
      (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0)))) _
    rw [gEval_foralls_eq_curriedGPi]
    exact curriedGPi_mem_gSortCar H bud env U v hcl hvPos rfl hu4 hwl hBl
      (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
      (fun xs hxs => by simpa using hRetM xs hxs)
  have hGTT : GTypeSem H bud env U v M [] (natRecTyB.instL [l]) := by
    change GTypeSem H bud env U v M [] (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0)))
    exact curriedGPi_gTypeSem H bud env U v rfl hu4
      (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
      (fun xs hxs => ⟨l, hwl, hBl, by simpa using hRetM xs hxs⟩)
  have hRecEqLam := gNatRecVal_eq_curriedGLam H bud env U v hMN hMZ hMS l
  have hRecMem : H.mem (gNatRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] (natRecTyB.instL [l]))) := by
    rw [hRecEqLam]
    change H.mem _ (gEffCar H bud env U v
      (gEval H bud env U v M [] (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0)))))
    rw [gEval_foralls_eq_curriedGPi]
    refine (curriedGLam_mem_curriedGPi H bud env U v hcl hvPos rfl hu4 hwl hBl
      (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs) fun xs hxs => ?_).2
    cases hxs; rename_i mot _ hm h1; cases h1; rename_i cz _ hcz h2
    cases h2; rename_i cs _ hcs h3; cases h3; rename_i n _ hn h4; cases h4
    simp only [gEval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      hMN, hMZ, hMS] at hm hcz hcs hn ⊢
    rw [gNat_succMinor_eq] at hcs
    exact ⟨hAppMem hm hn, gNatRecStep_mem H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
      hm hcz hcs (by rwa [hCarN, mem_gNatCar_iff] at hn)⟩
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (natRecTyB.instL [l]) Δ [] := by
    intro Δ
    change gSpineSyn H bud env U v M []
      (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0))) Δ []
    refine (curriedGPi_gSpineSyn H bud env U v hcl hvPos rfl rfl hu4 hwl hBl
      (fun i hi => by simpa using hCl4 i hi) (by simp [natRecTele4, natRecTele3, VExpr.ClosedN])
      (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
      (fun xs hxs => by simpa using hRetM xs hxs)
      (fun _ Δ' i hi xs es _ hrel => by simpa using hSyn4 Δ' i hi xs es hrel)
      (fun _ Δ' xs es _ hrel => by
        cases hrel; rename_i hm hrm h1; cases h1; rename_i _ _ h2
        cases h2; rename_i _ _ h3; cases h3; rename_i hn hrn h4; cases h4
        simp only [gSpineSyn, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.map_nil, List.append_nil, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hMN, vExprInstSub,
          Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, VExpr.liftN_zero] at hm hrm hn hrn ⊢
        exact (hEmSpec hm hrm).2.2.1 hn hrn)
      (fun _ Δ' k hk xs es _ hrel =>
        let hT := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ'
        gTele_drop_foralls_hasTypeB H bud env U v hcl rfl (fun u hu => (hu4 u hu).2) hBl hSort4
          (fun i hi ys fs hr => hSyn4 Δ' i hi ys fs hr) hT.2.1 hT.2.2.2.2.2.1 hk hrel)).1
  have hRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (natRecTyB.instL [l]))
      (gNatRecVal H bud env U v l) Δ (.const vNameNat.mkRec [l]) := by
    intro Δ
    change gEffRel H bud env U v
      (gEval H bud env U v M [] (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0)))) _ _ _
    have hRecTyB : HasTypeB InBound bud env U v Δ (.const vNameNat.mkRec [l])
        (vExprInstSub [] 0 (VExpr.foralls (natRecTele4 l) (.app (.bvar 3) (.bvar 0)))) := by
      have hId : vExprInstSub [] 0 (natRecTyB.instL [l]) = natRecTyB.instL [l] := by
        simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 (natRecTyB.instL [l])
      change HasTypeB InBound bud env U v Δ (.const vNameNat.mkRec [l])
        (vExprInstSub [] 0 (natRecTyB.instL [l]))
      rw [hId]
      exact .constDF hcR rfl rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl)
        (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (VLevel.listEquiv_refl _)
        (by simpa using hokR)
    refine gEffRel_curriedGPi_intro H bud env U v hcl hvPos rfl rfl hu4 hwl hBl
      (fun i hi => by simpa using hCl4 i hi) (by simp [natRecTele4, natRecTele3, VExpr.ClosedN])
      (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
      (fun xs hxs => by simpa using hRetM xs hxs) hRecMem (hSp Δ) hRecTyB ?_
    intro pre Δ' xs es _ hrel
    have hMem := hrel.to_mem
    cases hrel; rename_i mot _ _ _ hm hrm h1; cases h1; rename_i hcz hrz h2
    cases h2; rename_i hcs hrs h3; cases h3; rename_i hn hrn h4; cases h4
    rw [hRecEqLam, foldGApps_curriedGLam H bud env U v hMem]
    simp only [gEval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      hMN, hMZ, hMS, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN]
      at hm hrm hcz hrz hcs hrs hn hrn ⊢
    rw [gNat_succMinor_eq] at hcs hrs
    exact gNatRecStep_rel H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
      hwl hBs hokR hokDZ hokDS hm hcz hcs hrm hrz hrs
      (by rwa [hCarN, mem_gNatCar_iff] at hn) hrn
  exact ⟨⟨vLevelImaxList (natRecUs4 l) l,
      vLevelImaxList_wf U (fun u hu => (hu4 u hu).1) hwl,
      vLevelImaxList_inBound H v (fun u hu => (hu4 u hu).2) hBl, hTopMem⟩,
    hGTT, hRecMem, hSp, hRel⟩

/-- Full 10-conjunct `defeq_ok` verification for BOTH `natIotaZeroDfB` (`isSucc = false`) and
`natIotaSuccDfB` (`isSucc = true`)! -/
theorem gNat_iota_defeq_spec (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩)
    (hdZ : env.defeqs natIotaZeroDfB) (hdS : env.defeqs natIotaSuccDfB)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {M : VName → List VLevel → H.Val}
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hMR : ∀ l', M vNameNat.mkRec [l'] = gNatRecVal H bud env U v l')
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfB [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfB [l.eval v])
    (isSucc : Bool) {df : VDefEq}
    (hdf : df = if isSucc then natIotaSuccDfB else natIotaZeroDfB) :
    gEval H bud env U v M [] (df.lhs.instL [l]) = gEval H bud env U v M [] (df.rhs.instL [l]) ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (df.type.instL [l])) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (df.type.instL [l]) ∧
    H.mem (gEval H bud env U v M [] (df.lhs.instL [l]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))) ∧
    (∀ l', l'.WF U → InBound (l'.eval v) →
      H.mem (gEval H bud env U v M [] (df.lhs.instL [l])) (gSortCar H bud env U v l') →
      GTypeSem H bud env U v M [] (df.lhs.instL [l]) ∧
      GTypeSem H bud env U v M [] (df.rhs.instL [l])) ∧
    (∀ A B, df.lhs.instL [l] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.lhs.instL [l]) Δ []) ∧
    (∀ A B, df.rhs.instL [l] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.rhs.instL [l]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL [l]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.lhs.instL [l])) Δ (df.lhs.instL [l])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.rhs.instL [l])) Δ (df.rhs.instL [l])) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [hCarN, mem_gNatCar_iff]; exact .zero
  obtain ⟨_, _, hAppMem, _, hEmSpec⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs
  obtain ⟨hu3, hu4, hCl3, hCl4, hSort3, hSort4, hSyn3, hSyn4⟩ :=
    natRec_tele_curried_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS
      hMN hMZ hMS hwl hBs
  have hRecEq := gNatRecVal_eq_curriedGLam H bud env U v hMN hMZ hMS l
  have hZrel : ∀ Δ, gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ
      (.const vNameNatZero []) := fun Δ => by
    rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS .zero, gNatRelVal_zero]
    unfold gNatZeroSyn; rw [decKSet_encKSet]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  subst hdf; cases isSucc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let ret : VExpr := .app (.bvar 2) (.const vNameNatZero [])
    let lB : VExpr := .app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1))
      (.bvar 0)) (.const vNameNatZero [])
    have hRetM : ∀ xs, GTeleMem H bud env U v M [] (natRecTele3 l) xs →
        H.mem (gEval H bud env U v M xs.reverse ret) (gSortCar H bud env U v l) := by
      intro xs hxs; cases hxs; rename_i hm h1; cases h1; rename_i _ h2; cases h2; rename_i _ h3
      cases h3
      simp only [ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMZ] at hm ⊢; exact hAppMem hm hZ_mem
    obtain ⟨hTopM, hGTT, hNoS⟩ := natRec_iota_ty_aux H bud env U v hcl hvPos (M := M)
      (A := .forallE (.const vNameNat []) (.sort l)) (rest := (natRecTele3 l).tail)
      (u0 := .imax (.succ .zero) (.succ l)) (usT := (natRecUs3 l).tail) (ret := ret)
      rfl (hu3 _ (by simp [natRecUs3])) (fun u hu => hu3 u (List.mem_cons_of_mem _ hu)) hwl hBl
      hSort3 hRetM (fun xs hxs => ⟨l, hwl, hBl, by simpa using hRetM xs hxs⟩)
    have hEq : gEval H bud env U v M [] (natIotaZeroDfB.lhs.instL [l]) =
        gEval H bud env U v M [] (natIotaZeroDfB.rhs.instL [l]) := by
      change gEval H bud env U v M [] (VExpr.lams (natRecTele3 l) lB) =
        gEval H bud env U v M [] (VExpr.lams (natRecTele3 l) (.bvar 1))
      rw [gEval_lams_eq_curriedGLam, gEval_lams_eq_curriedGLam]
      refine curriedGLam_congr H bud env U v fun xs hxs => ?_
      have hM4 : GTeleMem H bud env U v M [] (natRecTele4 l) (xs ++ [gNatZero H]) := by
        refine GTeleMem.append H bud env U v hxs (.cons ?_ .nil)
        cases hxs; rename_i _ h1; cases h1; rename_i _ h2; cases h2; rename_i _ h3; cases h3
        simpa [gEval, hMN] using hZ_mem
      cases hxs; rename_i mot _ hm h1; cases h1; rename_i cz _ hcz h2
      cases h2; rename_i cs _ hcs h3; cases h3
      simp only [lB, gEval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        hMZ, hMR] at hM4 ⊢
      change foldGApps H (gNatRecVal H bud env U v l) [mot, cz, cs, gNatZero H] = cz
      rw [hRecEq, foldGApps_curriedGLam H bud env U v hM4]
      simpa using gNatRecStep_zero H bud env U v l mot cz cs
    have hMemL : H.mem (gEval H bud env U v M [] (natIotaZeroDfB.lhs.instL [l]))
        (gEffCar H bud env U v (gEval H bud env U v M [] (natIotaZeroDfB.type.instL [l]))) := by
      rw [hEq]
      change H.mem (gEval H bud env U v M [] (VExpr.lams (natRecTele3 l) (.bvar 1)))
        (gEffCar H bud env U v (gEval H bud env U v M [] (VExpr.foralls (natRecTele3 l) ret)))
      rw [gEval_lams_eq_curriedGLam, gEval_foralls_eq_curriedGPi]
      refine (curriedGLam_mem_curriedGPi H bud env U v hcl hvPos rfl hu3 hwl hBl
        (fun i hi xs hxs => by simpa using hSort3 i hi xs hxs) fun xs hxs => ?_).2
      cases hxs; rename_i hm h1; cases h1; rename_i hcz h2; cases h2; rename_i _ h3; cases h3
      simp only [ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMZ] at hm hcz ⊢; exact ⟨hAppMem hm hZ_mem, hcz⟩
    have hId : vExprInstSub [] 0 (VExpr.foralls (natRecTele3 l) ret) =
        natIotaZeroDfB.type.instL [l] := by
      change vExprInstSub [] 0 (natIotaZeroDfB.type.instL [l]) = natIotaZeroDfB.type.instL [l]
      simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 (natIotaZeroDfB.type.instL [l])
    have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (natIotaZeroDfB.type.instL [l]) Δ [] ∧
        decKSet H (gSyn H (gEval H bud env U v M [] (natIotaZeroDfB.type.instL [l]))) Δ
          (natIotaZeroDfB.type.instL [l]) := fun Δ => by
      rw [← hId]
      exact curriedGPi_gSpineSyn H bud env U v hcl hvPos rfl rfl hu3 hwl hBl
        (fun i hi => by simpa using hCl3 i hi) (by simp [natRecTele3, VExpr.ClosedN])
        (fun i hi xs hxs => by simpa using hSort3 i hi xs hxs)
        (fun xs hxs => by simpa using hRetM xs hxs)
        (fun _ Δ' i hi xs es _ hrel => by simpa using hSyn3 Δ' i hi xs es hrel)
        (fun _ Δ' xs es _ hrel => by
          cases hrel; rename_i hm hrm h1; cases h1; rename_i _ _ h2; cases h2; rename_i _ _ h3
          cases h3
          simp only [gSpineSyn, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.map_nil, List.append_nil, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, hMN, hMZ, vExprInstSub, Nat.not_lt_zero,
            ↓reduceIte, Nat.sub_zero, VExpr.liftN_zero] at hm hrm ⊢
          exact (hEmSpec hm hrm).2.2.1 hZ_mem (hZrel Δ'))
        (fun _ Δ' k hk xs es _ hrel =>
          let hT := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ'
          gTele_drop_foralls_hasTypeB H bud env U v hcl rfl (fun u hu => (hu3 u hu).2) hBl hSort3
            (fun i hi ys fs hr => hSyn3 Δ' i hi ys fs hr) hT.1 hT.2.2.1 hk hrel)
    have hRelR : ∀ Δ, gEffRel H bud env U v
        (gEval H bud env U v M [] (natIotaZeroDfB.type.instL [l]))
        (gEval H bud env U v M [] (natIotaZeroDfB.rhs.instL [l])) Δ
        (natIotaZeroDfB.rhs.instL [l]) := fun Δ => by
      have hT := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ
      have hTyR : HasTypeB InBound bud env U v Δ (VExpr.lams (natRecTele3 l) (.bvar 1))
          (vExprInstSub [] 0 (VExpr.foralls (natRecTele3 l) ret)) := by
        rw [hId]; exact hasTypeB_lams_of_tele bud env U v rfl (fun u hu => (hu3 u hu).2)
          hT.1 hT.2.2.2.2.1
      refine gEffRel_curriedGPi_intro H bud env U v hcl hvPos rfl rfl hu3 hwl hBl
        (fun i hi => by simpa using hCl3 i hi) (by simp [ret, natRecTele3, VExpr.ClosedN])
        (fun i hi xs hxs => by simpa using hSort3 i hi xs hxs)
        (fun xs hxs => by simpa using hRetM xs hxs) (hEq ▸ hMemL) (hSp Δ).1 hTyR ?_
      intro pre Δ' xs es _ hrel
      have hMem := hrel.to_mem
      have hT' := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ'
      obtain ⟨hEL, hArgs⟩ := gTeleRel_args_hasTypeB H bud env U v rfl (fun u hu => (hu3 u hu).2)
        hSort3 (fun i hi ys fs hr => hSyn3 Δ' i hi ys fs hr) (Nat.le_refl _) hrel
      have hBeta := isDefEqB_beta_lams bud env U v hcl (tele := natRecTele3 l) (us := natRecUs3 l)
        (es := es) rfl hEL (fun u hu => (hu3 u hu).2) hT'.1 hT'.2.2.2.2.1 (by simpa using hArgs)
      cases hrel; rename_i hm hrm h1; cases h1; rename_i hcz hrz h2; cases h2; rename_i _ _ h3
      cases h3
      change gEffRel H bud env U v _ (foldGApps H (gEval H bud env U v M []
        (VExpr.lams (natRecTele3 l) (.bvar 1))) _) Δ' _
      rw [gEval_lams_eq_curriedGLam, foldGApps_curriedGLam H bud env U v hMem]
      simp only [ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMZ, vExprInstSub, Nat.not_lt_zero, ↓reduceIte,
        Nat.sub_zero, VExpr.liftN_zero] at hm hrm hcz hrz hBeta ⊢
      exact gEffRel_closed_isDefEqB H bud env U v hBl (hAppMem hm hZ_mem) hcz hrz
        ((hEmSpec hm hrm).2.2.1 hZ_mem (hZrel Δ')) (.symm hBeta)
    have hRelL : ∀ Δ, gEffRel H bud env U v
        (gEval H bud env U v M [] (natIotaZeroDfB.type.instL [l]))
        (gEval H bud env U v M [] (natIotaZeroDfB.lhs.instL [l])) Δ
        (natIotaZeroDfB.lhs.instL [l]) := fun Δ => by
      rw [hEq]
      exact gEffRel_closed_isDefEqB H bud env U v
        (vLevelImaxList_inBound H v (fun u hu => (hu3 u hu).2) hBl) hTopM (hEq ▸ hMemL) (hRelR Δ)
        (hSp Δ).2 (.symm (.extra hdZ rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl)
          (by simpa using hokDZ)))
    exact ⟨hEq, ⟨vLevelImaxList (natRecUs3 l) l,
        vLevelImaxList_wf U (fun u hu => (hu3 u hu).1) hwl,
        vLevelImaxList_inBound H v (fun u hu => (hu3 u hu).2) hBl, hTopM⟩,
      hGTT, hMemL, fun l' _ _ hS => False.elim (hNoS _ l' hMemL hS),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun Δ => (hSp Δ).1, hRelL, hRelR⟩
  · simp only [↓reduceIte]
    let ret : VExpr := .app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))
    let lB : VExpr := .app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2))
      (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0))
    let rB : VExpr := .app (.app (.bvar 1) (.bvar 0))
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.bvar 0))
    have hRetM : ∀ xs, GTeleMem H bud env U v M [] (natRecTele4 l) xs →
        H.mem (gEval H bud env U v M xs.reverse ret) (gSortCar H bud env U v l) := by
      intro xs hxs; cases hxs; rename_i hm h1; cases h1; rename_i _ h2; cases h2; rename_i _ h3
      cases h3; rename_i hn h4; cases h4
      simp only [ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMS] at hm hn ⊢
      unfold gNatSuccVal; rw [gApp_gLam H bud env U v hn]
      exact hAppMem hm (by rw [hCarN, mem_gNatCar_iff] at hn ⊢; exact .succ hn)
    obtain ⟨hTopM, hGTT, hNoS⟩ := natRec_iota_ty_aux H bud env U v hcl hvPos (M := M)
      (A := .forallE (.const vNameNat []) (.sort l)) (rest := (natRecTele4 l).tail)
      (u0 := .imax (.succ .zero) (.succ l)) (usT := (natRecUs4 l).tail) (ret := ret)
      rfl (hu4 _ (by simp [natRecUs4, natRecUs3])) (fun u hu => hu4 u (List.mem_cons_of_mem _ hu))
      hwl hBl hSort4 hRetM (fun xs hxs => ⟨l, hwl, hBl, by simpa using hRetM xs hxs⟩)
    have hEq : gEval H bud env U v M [] (natIotaSuccDfB.lhs.instL [l]) =
        gEval H bud env U v M [] (natIotaSuccDfB.rhs.instL [l]) := by
      change gEval H bud env U v M [] (VExpr.lams (natRecTele4 l) lB) =
        gEval H bud env U v M [] (VExpr.lams (natRecTele4 l) rB)
      rw [gEval_lams_eq_curriedGLam, gEval_lams_eq_curriedGLam]
      refine curriedGLam_congr H bud env U v fun xs hxs => ?_
      have hxs0 := hxs
      cases hxs; rename_i mot _ hm h1; cases h1; rename_i cz _ hcz h2
      cases h2; rename_i cs _ hcs h3; cases h3; rename_i n _ hn h4; cases h4
      have hvn : ValidGNat H bud env U v n := by simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using hn
      have hSM : GTeleMem H bud env U v M [] (natRecTele4 l) [mot, cz, cs, gNatSuccNode H n] :=
        .cons hm (.cons hcz (.cons hcs (.cons (by
          simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using ValidGNat.succ hvn) .nil)))
      simp only [lB, rB, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMS, hMR] at hn ⊢
      rw [show gApp H (gNatSuccVal H bud env U v) n = gNatSuccNode H n from
        gApp_gLam H bud env U v hn]
      change foldGApps H (gNatRecVal H bud env U v l) [mot, cz, cs, gNatSuccNode H n] =
        gApp H (gApp H cs n) (foldGApps H (gNatRecVal H bud env U v l) [mot, cz, cs, n])
      rw [hRecEq, foldGApps_curriedGLam H bud env U v hSM, foldGApps_curriedGLam H bud env U v hxs0]
      simpa using gNatRecStep_succ H bud env U v l mot cz cs hvn
    have hMemL : H.mem (gEval H bud env U v M [] (natIotaSuccDfB.lhs.instL [l]))
        (gEffCar H bud env U v (gEval H bud env U v M [] (natIotaSuccDfB.type.instL [l]))) := by
      change H.mem (gEval H bud env U v M [] (VExpr.lams (natRecTele4 l) lB))
        (gEffCar H bud env U v (gEval H bud env U v M [] (VExpr.foralls (natRecTele4 l) ret)))
      rw [gEval_lams_eq_curriedGLam, gEval_foralls_eq_curriedGPi]
      refine (curriedGLam_mem_curriedGPi H bud env U v hcl hvPos rfl hu4 hwl hBl
        (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs) fun xs hxs => ?_).2
      cases hxs; rename_i mot _ hm h1; cases h1; rename_i cz _ hcz h2
      cases h2; rename_i cs _ hcs h3; cases h3; rename_i n _ hn h4; cases h4
      have hvn : ValidGNat H bud env U v n := by simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using hn
      have hSM : GTeleMem H bud env U v M [] (natRecTele4 l) [mot, cz, cs, gNatSuccNode H n] :=
        .cons hm (.cons hcz (.cons hcs (.cons (by
          simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using ValidGNat.succ hvn) .nil)))
      simp only [lB, ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMZ, hMS, hMR] at hm hcz hcs hn ⊢
      rw [gNat_succMinor_eq] at hcs
      rw [show gApp H (gNatSuccVal H bud env U v) n = gNatSuccNode H n from
        gApp_gLam H bud env U v hn]
      change H.mem (gApp H mot (gNatSuccNode H n)) (gSortCar H bud env U v l) ∧
        H.mem (foldGApps H (gNatRecVal H bud env U v l) [mot, cz, cs, gNatSuccNode H n])
          (gEffCar H bud env U v (gApp H mot (gNatSuccNode H n)))
      rw [hRecEq, foldGApps_curriedGLam H bud env U v hSM]
      exact ⟨hAppMem hm (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvn),
        gNatRecStep_mem H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs hm hcz hcs (.succ hvn)⟩
    have hId : vExprInstSub [] 0 (VExpr.foralls (natRecTele4 l) ret) =
        natIotaSuccDfB.type.instL [l] := by
      change vExprInstSub [] 0 (natIotaSuccDfB.type.instL [l]) = natIotaSuccDfB.type.instL [l]
      simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 (natIotaSuccDfB.type.instL [l])
    have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (natIotaSuccDfB.type.instL [l]) Δ [] ∧
        decKSet H (gSyn H (gEval H bud env U v M [] (natIotaSuccDfB.type.instL [l]))) Δ
          (natIotaSuccDfB.type.instL [l]) := fun Δ => by
      rw [← hId]
      exact curriedGPi_gSpineSyn H bud env U v hcl hvPos rfl rfl hu4 hwl hBl
        (fun i hi => by simpa using hCl4 i hi) (by simp [natRecTele4, natRecTele3, VExpr.ClosedN])
        (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
        (fun xs hxs => by simpa using hRetM xs hxs)
        (fun _ Δ' i hi xs es _ hrel => by simpa using hSyn4 Δ' i hi xs es hrel)
        (fun _ Δ' xs es _ hrel => by
          cases hrel; rename_i hm hrm h1; cases h1; rename_i _ _ h2; cases h2; rename_i _ _ h3
          cases h3; rename_i n _ en _ hn hrn h4; cases h4
          simp only [gSpineSyn, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.map_nil, List.append_nil, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, hMN, hMS, vExprInstSub, Nat.not_lt_zero,
            ↓reduceIte, Nat.sub_zero, VExpr.liftN_zero] at hm hrm hn hrn ⊢
          rw [show gApp H (gNatSuccVal H bud env U v) n = gNatSuccNode H n from
            gApp_gLam H bud env U v hn]
          exact (hEmSpec hm hrm).2.2.1 (by rw [hCarN, mem_gNatCar_iff] at hn ⊢; exact .succ hn)
            (gNatSucc_effRel H bud env U v hcl hcN hcS hokN hokS hn hrn))
        (fun _ Δ' k hk xs es _ hrel =>
          let hT := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ'
          gTele_drop_foralls_hasTypeB H bud env U v hcl rfl (fun u hu => (hu4 u hu).2) hBl hSort4
            (fun i hi ys fs hr => hSyn4 Δ' i hi ys fs hr) hT.2.1 hT.2.2.2.2.2.2.1 hk hrel)
    have hRelL : ∀ Δ, gEffRel H bud env U v
        (gEval H bud env U v M [] (natIotaSuccDfB.type.instL [l]))
        (gEval H bud env U v M [] (natIotaSuccDfB.lhs.instL [l])) Δ
        (natIotaSuccDfB.lhs.instL [l]) := fun Δ => by
      have hT := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ
      have hTyL : HasTypeB InBound bud env U v Δ (VExpr.lams (natRecTele4 l) lB)
          (vExprInstSub [] 0 (VExpr.foralls (natRecTele4 l) ret)) := by
        rw [hId]; exact hasTypeB_lams_of_tele bud env U v rfl (fun u hu => (hu4 u hu).2)
          hT.2.1 hT.2.2.2.2.2.2.2.1
      refine gEffRel_curriedGPi_intro H bud env U v hcl hvPos rfl rfl hu4 hwl hBl
        (fun i hi => by simpa using hCl4 i hi)
        (by simp [ret, natRecTele4, natRecTele3, VExpr.ClosedN])
        (fun i hi xs hxs => by simpa using hSort4 i hi xs hxs)
        (fun xs hxs => by simpa using hRetM xs hxs) hMemL (hSp Δ).1 hTyL ?_
      intro pre Δ' xs es _ hrel
      have hMem := hrel.to_mem
      have hT' := natRec_tele_typing H bud env U v hcN hcZ hcS hcR hokN hokZ hokS hwl hBs hokR Δ'
      obtain ⟨hEL, hArgs⟩ := gTeleRel_args_hasTypeB H bud env U v rfl (fun u hu => (hu4 u hu).2)
        hSort4 (fun i hi ys fs hr => hSyn4 Δ' i hi ys fs hr) (Nat.le_refl _) hrel
      have hBeta := isDefEqB_beta_lams bud env U v hcl (tele := natRecTele4 l) (us := natRecUs4 l)
        (es := es) rfl hEL (fun u hu => (hu4 u hu).2) hT'.2.1 hT'.2.2.2.2.2.2.2.1
        (by simpa using hArgs)
      cases hrel; rename_i mot _ _ _ hm hrm h1; cases h1; rename_i cz _ _ _ hcz hrz h2
      cases h2; rename_i cs _ _ _ hcs hrs h3; cases h3; rename_i n _ en _ hn hrn h4; cases h4
      have hvn : ValidGNat H bud env U v n := by simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using hn
      have hSM : GTeleMem H bud env U v M [] (natRecTele4 l) [mot, cz, cs, gNatSuccNode H n] :=
        .cons hm (.cons hcz (.cons hcs (.cons (by
          simpa [gEval, hMN, hCarN, mem_gNatCar_iff] using ValidGNat.succ hvn) .nil)))
      change gEffRel H bud env U v _ (foldGApps H (gEval H bud env U v M []
        (VExpr.lams (natRecTele4 l) lB)) _) Δ' _
      rw [gEval_lams_eq_curriedGLam, foldGApps_curriedGLam H bud env U v hMem]
      simp only [lB, ret, gEval, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, hMN, hMZ, hMS, hMR, vExprInstSub, Nat.not_lt_zero,
        ↓reduceIte, Nat.sub_zero, VExpr.liftN_zero] at hm hrm hcz hrz hcs hrs hn hrn hBeta ⊢
      rw [gNat_succMinor_eq] at hcs hrs
      rw [show gApp H (gNatSuccVal H bud env U v) n = gNatSuccNode H n from
        gApp_gLam H bud env U v hn]
      change gEffRel H bud env U v (gApp H mot (gNatSuccNode H n))
        (foldGApps H (gNatRecVal H bud env U v l) [mot, cz, cs, gNatSuccNode H n]) Δ' _
      rw [hRecEq, foldGApps_curriedGLam H bud env U v hSM]
      have hSrel := gNatSucc_effRel H bud env U v hcl hcN hcS hokN hokS hn hrn
      have hStepR := gNatRecStep_rel H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hwl hBs hokR hokDZ hokDS hm hcz hcs hrm hrz hrs (.succ hvn) hSrel
      exact gEffRel_closed_isDefEqB H bud env U v hBl
        (hAppMem hm (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvn))
        (gNatRecStep_mem H bud env U v hcl hvPos hcN hcS hokN hokS hwl hBs hm hcz hcs (.succ hvn))
        hStepR ((hEmSpec hm hrm).2.2.1 (by rw [hCarN, mem_gNatCar_iff]; exact .succ hvn) hSrel)
        (.symm hBeta)
    have hRelR : ∀ Δ, gEffRel H bud env U v
        (gEval H bud env U v M [] (natIotaSuccDfB.type.instL [l]))
        (gEval H bud env U v M [] (natIotaSuccDfB.rhs.instL [l])) Δ
        (natIotaSuccDfB.rhs.instL [l]) := fun Δ => by
      rw [← hEq]
      exact gEffRel_closed_isDefEqB H bud env U v
        (vLevelImaxList_inBound H v (fun u hu => (hu4 u hu).2) hBl) hTopM hMemL (hRelL Δ)
        (hSp Δ).2 (.extra hdS rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl)
          (by simpa using hokDS))
    exact ⟨hEq, ⟨vLevelImaxList (natRecUs4 l) l,
        vLevelImaxList_wf U (fun u hu => (hu4 u hu).1) hwl,
        vLevelImaxList_inBound H v (fun u hu => (hu4 u hu).2) hBl, hTopM⟩,
      hGTT, hMemL, fun l' _ _ hS => False.elim (hNoS _ l' hMemL hS),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun Δ => (hSp Δ).1, hRelL, hRelR⟩

end GNatRecSpecSec

/-! ## 5. Compositional `GEnvModelOn`, `DefEqsSynInvB`, & Head CR for Recursive `Nat` -/

section GNatModelExtSec

theorem vNat_names_ne :
    vNameNat ≠ vNameNatZero ∧ vNameNat ≠ vNameNatSucc ∧ vNameNat ≠ vNameNat.mkRec ∧
    vNameNatZero ≠ vNameNatSucc ∧ vNameNatZero ≠ vNameNat.mkRec ∧
    vNameNatSucc ≠ vNameNat.mkRec :=
  ⟨VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero",
   VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ",
   VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec",
   VName.mkStr2_ne_of_snd_ne (by decide),
   VName.mkStr2_ne_of_snd_ne (by decide),
   VName.mkStr2_ne_of_snd_ne (by decide)⟩

theorem vNatDecl_addInduct_const_eq (env0 : Spec.VEnv) (c : VName) :
    (vNatDecl.addInduct env0).constants c =
      if c = vNameNat.mkRec then some ⟨1, natRecTyB⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else env0.constants c := by
  have hRecEq := vNatDecl_recType_eq
  simp only [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs, VInductDecl.addRecs.go,
    VInductDecl.addCtors, VInductDecl.addIndTypes, VEnv.addConstRaw, List.foldl_cons,
    List.foldl_nil, vNatDecl, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
    VInductDecl.recUvars, VInductDecl.numParams, VInductDecl.indLvls, VExpr.foralls, VExpr.apps,
    VLevel.params, List.append_nil, List.nil_append]
  by_cases h1 : c = vNameNat.mkRec
  · simp only [h1, ↓reduceIte]; rw [← hRecEq]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c = vNameNatSucc
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c = vNameNatZero
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3, ↓reduceIte]
        by_cases h4 : c = vNameNat <;> simp [h4]

theorem vNatDecl_addInduct_defeqs_iff (env0 : Spec.VEnv) (df : VDefEq) :
    (vNatDecl.addInduct env0).defeqs df ↔
      env0.defeqs df ∨ df = natIotaZeroDfB ∨ df = natIotaSuccDfB := by
  rw [VInductDecl.addInduct, VEnv.addDefEqList, vNatDecl_allDefEqs_eq]
  simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
    VInductDecl.addIndTypes, VEnv.addConstRaw, vNatDecl]

/-- Extend ANY prior constant interpretation `M0` with the glued W-type interpretation of `Nat`. -/
@[expose] noncomputable def gNatExtendM {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M0 : VName → List VLevel → H.Val) : VName → List VLevel → H.Val := fun c ls =>
  if c = vNameNat then gNatType H bud env U v
  else if c = vNameNatZero then gNatZero H
  else if c = vNameNatSucc then gNatSuccVal H bud env U v
  else if c = vNameNat.mkRec then gNatRecVal H bud env U v (ls.getD 0 .zero)
  else M0 c ls

/-- **Compositional `GEnvModelOn` Extension for Recursive `Nat`:** extends ANY prior
`GEnvModelOn H bud env env0 bud0 U v M0` across `vNatDecl.addInduct env0` cleanly inside
ambient `(bud, env)` (works uniformly for `VEnv.empty`, `envBoolId`, OR `envQuot` from
`SF-E6-GEnvInd` under BOTH `budNat7`/`budNatOnly7` at `Sort 0..8` AND `VBudget.top`!). -/
theorem gEnvModelOn_addNat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud0 bud1 : VBudget} {env env0 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M0 : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hB2 : InBound 2)
    (hUses0 : EnvUsesOnlyDeclared env0)
    (hM0 : GEnvModelOn H bud env env0 bud0 U v M0)
    (hle : (vNatDecl.addInduct env0).LE env)
    (hfN : env0.constants vNameNat = none) (hfZ : env0.constants vNameNatZero = none)
    (hfS : env0.constants vNameNatSucc = none) (hfR : env0.constants vNameNat.mkRec = none)
    (hOldC : ∀ c us, c ≠ vNameNat → c ≠ vNameNatZero → c ≠ vNameNatSucc → c ≠ vNameNat.mkRec →
      bud1.okConst c us → bud0.okConst c us)
    (hOldD : ∀ df us, df ≠ natIotaZeroDfB → df ≠ natIotaSuccDfB →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hBRec : ∀ k, bud1.okConst vNameNat.mkRec [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧
      bud.okDefEq natIotaZeroDfB [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaZ : ∀ k, bud1.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧
      bud.okDefEq natIotaZeroDfB [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaS : ∀ k, bud1.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧
      bud.okDefEq natIotaZeroDfB [k] ∧ bud.okDefEq natIotaSuccDfB [k]) :
    GEnvModelOn H bud env (vNatDecl.addInduct env0) bud1 U v
      (gNatExtendM H bud env U v M0) := by
  let M := gNatExtendM H bud env U v M0
  change GEnvModelOn H bud env (vNatDecl.addInduct env0) bud1 U v M
  have hneNZ : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
  have hneNS : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  have hneNR : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hMN : M vNameNat [] = gNatType H bud env U v := by simp [M, gNatExtendM]
  have hMZ : M vNameNatZero [] = gNatZero H := by simp [M, gNatExtendM, hneNZ.symm]
  have hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v := by
    simp [M, gNatExtendM, hneNS.symm, hneZS.symm]
  have hMR : ∀ l, M vNameNat.mkRec [l] = gNatRecVal H bud env U v l := fun l => by
    simp [M, gNatExtendM, hneNR.symm, hneZR.symm, hneSR.symm]
  have hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := hle.1 _ _ (by
    rw [vNatDecl_addInduct_const_eq]; simp [hneNR, hneNS, hneNZ])
  have hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := hle.1 _ _ (by
    rw [vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS])
  have hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := hle.1 _ _ (by
    rw [vNatDecl_addInduct_const_eq]; simp [hneSR])
  have hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩ := hle.1 _ _ (by
    rw [vNatDecl_addInduct_const_eq]; simp)
  have hdZ : env.defeqs natIotaZeroDfB := hle.2 _ ((vNatDecl_addInduct_defeqs_iff env0 _).mpr
    (Or.inr (Or.inl rfl)))
  have hdS : env.defeqs natIotaSuccDfB := hle.2 _ ((vNatDecl_addInduct_defeqs_iff env0 _).mpr
    (Or.inr (Or.inr rfl)))
  have hM0' : GEnvModelOn H bud env env0 bud0 U v M :=
    hM0.extend_fresh hUses0 fun c ls hsome => by
      have h1 : c ≠ vNameNat := fun h => by subst h; simp [hfN] at hsome
      have h2 : c ≠ vNameNatZero := fun h => by subst h; simp [hfZ] at hsome
      have h3 : c ≠ vNameNatSucc := fun h => by subst h; simp [hfS] at hsome
      have h4 : c ≠ vNameNat.mkRec := fun h => by subst h; simp [hfR] at hsome
      simp [M, gNatExtendM, h1, h2, h3, h4]
  have hNT := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hCarN := gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS
  refine ⟨fun {c ci ls1 ls2} hc hl1 hl2 hw1 hw2 hleq hok => ?_,
    fun {c ci ls} hc hl hw hok => ?_, fun {df ls} hd hl hw hok => ?_⟩
  · rw [vNatDecl_addInduct_const_eq] at hc
    by_cases h1 : c = vNameNat.mkRec
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      match ls1, hl1, ls2, hl2, hleq with
      | [l1], _, [l2], _, .cons heq _ =>
      obtain ⟨hBs, hokR, _, _⟩ := hBRec (l1.eval v) (by simpa using hok)
      rw [hMR, hMR]
      exact gNatRecVal_congr H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
        (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs hokR
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameNatSucc
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases ls1 with | cons _ _ => cases hl1 | nil =>
        cases ls2 with | cons _ _ => cases hl2 | nil => rfl
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameNatZero
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases ls1 with | cons _ _ => cases hl1 | nil =>
          cases ls2 with | cons _ _ => cases hl2 | nil => rfl
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameNat
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases ls1 with | cons _ _ => cases hl1 | nil =>
            cases ls2 with | cons _ _ => cases hl2 | nil => rfl
          · simp only [h4, ↓reduceIte] at hc
            exact hM0'.const_congr hc hl1 hl2 hw1 hw2 hleq (hOldC _ _ h4 h3 h2 h1 hok)
  · rw [vNatDecl_addInduct_const_eq] at hc
    by_cases h1 : c = vNameNat.mkRec
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hBs, hokR, hokDZ, hokDS⟩ := hBRec (l.eval v) (by simpa using hok)
      rw [hMR]
      exact gNatRecVal_spec H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hMN hMZ hMS (hw l (by simp)) hBs hokR hokDZ hokDS
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameNatSucc
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases ls with | cons _ _ => cases hl | nil =>
        obtain ⟨hNNT, hSmem, hNNsyn, hSrel⟩ :=
          gNatSuccVal_spec H bud env U v hcl hvPos hcN hcS hokN hokS
        simp only [VExpr.instL, List.map_nil, gEval, hMN, hMS]
        refine ⟨⟨.imax (.succ .zero) (.succ .zero), ⟨trivial, trivial⟩, H.inBound_one, hNNT⟩,
          ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMN] using hNT,
            fun _ _ => ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMN] using hNT⟩⟩,
          hSmem, fun Δ => ?_, hSrel⟩
        refine ⟨fun _ => by simpa [gEval, hMN, vExprInstSub] using hNNsyn Δ,
          by simp only [gEval, hMN, vExprInstSub]; unfold gNatType; rw [gSyn_gType]
             exact gNatSyn_self H bud env U v hcN hokN Δ,
          fun _ Δ' _ _ _ _ _ => by
            simp only [gSpineSyn, gEval, hMN, vExprInstSub]
            unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ'⟩
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameNatZero
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases ls with | cons _ _ => cases hl | nil =>
          simp only [VExpr.instL, List.map_nil, gEval, hMN, hMZ, hCarN]
          refine ⟨⟨.succ .zero, trivial, H.inBound_one, hNT⟩,
            ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMN] using hNT⟩,
            (mem_gNatCar_iff H bud env U v).mpr .zero,
            fun Δ => by
              simp only [gSpineSyn, gEval, hMN, vExprInstSub]
              unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ,
            fun Δ => by
              rw [gEffRel_gNatType_iff H bud env U v hcl hcN hcS hokN hokS .zero, gNatRelVal_zero]
              unfold gNatZeroSyn; rw [decKSet_encKSet]
              exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameNat
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases ls with | cons _ _ => cases hl | nil =>
            have hSM := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .succ .zero) trivial hB2).2
            simp only [VExpr.instL, VLevel.inst, gEval, hMN,
              gEffCar_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one]
            refine ⟨⟨.succ (.succ .zero), trivial, hB2, hSM⟩, ⟨trivial, H.inBound_one⟩, hNT,
              fun Δ => by
                simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
                rw [gSyn_gType, decKSet_encKSet]
                exact gSortSyn_self InBound bud env U v (l := .succ .zero) trivial Δ,
              fun Δ => by
                rw [gEffRel_gSort H bud env U v (l := .succ .zero) trivial H.inBound_one hNT]
                unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ⟩
          · simp only [h4, ↓reduceIte] at hc
            exact hM0'.const_ok hc hl hw (hOldC _ _ h4 h3 h2 h1 hok)
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hd with hd0 | rfl | rfl
    · by_cases hZ : df = natIotaZeroDfB
      · subst hZ; match ls, hl with
        | [l], _ =>
        obtain ⟨hBs, hokR, hokDZ, hokDS⟩ := hBIotaZ (l.eval v) (by simpa using hok)
        exact gNat_iota_defeq_spec H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
          hMN hMZ hMS hMR (hw l (by simp)) hBs hokR hokDZ hokDS false rfl
      · by_cases hS : df = natIotaSuccDfB
        · subst hS; match ls, hl with
          | [l], _ =>
          obtain ⟨hBs, hokR, hokDZ, hokDS⟩ := hBIotaS (l.eval v) (by simpa using hok)
          exact gNat_iota_defeq_spec H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
            hMN hMZ hMS hMR (hw l (by simp)) hBs hokR hokDZ hokDS true rfl
        · exact hM0'.defeq_ok hd0 hl hw (hOldD _ _ hZ hS hok)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hBs, hokR, hokDZ, hokDS⟩ := hBIotaZ (l.eval v) (by simpa using hok)
      exact gNat_iota_defeq_spec H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hMN hMZ hMS hMR (hw l (by simp)) hBs hokR hokDZ hokDS false rfl
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      obtain ⟨hBs, hokR, hokDZ, hokDS⟩ := hBIotaS (l.eval v) (by simpa using hok)
      exact gNat_iota_defeq_spec H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hMN hMZ hMS hMR (hw l (by simp)) hBs hokR hokDZ hokDS true rfl

/-- Level-equiv congruence of `natRecTyB.instL [l1]` and `natRecTyB.instL [l2]`. -/
private theorem natRecTyB_instL_equiv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) :
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud env U v [] (natRecTyB.instL [l1]) (natRecTyB.instL [l2]) (.sort u) := by
  have hBl : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l1)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBimL : InBound ((VLevel.imax l1 l1).eval v) := inBound_imax H hBl hBl
  have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax l1 l1)).eval v) :=
    inBound_imax H H.inBound_one hBimL
  have hNC : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
  have hZC : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSC : ∀ Γ, HasTypeB InBound bud env U v Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  let mT1 := VExpr.forallE (.const vNameNat []) (.sort l1)
  let zT := VExpr.app (.bvar 0) (.const vNameNatZero [])
  let sT := VExpr.forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hM12 : IsDefEqB InBound bud env U v [] mT1 (.forallE (.const vNameNat []) (.sort l2))
      (.sort (.imax (.succ .zero) (.succ l1))) :=
    .forallEDF H.inBound_one hBs (hNC []) (.sortDF hw1 hw2 heq hBs)
  have hZT : HasTypeB InBound bud env U v [mT1] zT (.sort l1) := by
    have h0 : HasTypeB InBound bud env U v [mT1] (.bvar 0) (mT1.liftN 1 0) := .bvar .zero
    simpa [HasTypeB, mT1, zT, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h0 (hZC [mT1])
  have hST : HasTypeB InBound bud env U v [zT, mT1] sT
      (.sort (.imax (.succ .zero) (.imax l1 l1))) := by
    have hD1 : HasTypeB InBound bud env U v [.const vNameNat [], zT, mT1]
        (.app (.bvar 2) (.bvar 0)) (.sort l1) := by
      have hm2 : HasTypeB InBound bud env U v [.const vNameNat [], zT, mT1] (.bvar 2) mT1 := by
        simpa [HasTypeB, mT1, VExpr.liftN] using
          (IsDefEqB.bvar (.succ (.succ .zero)) :
            HasTypeB InBound bud env U v [.const vNameNat [], zT, mT1] (.bvar 2) _)
      have h0 : HasTypeB InBound bud env U v [.const vNameNat [], zT, mT1]
          (.bvar 0) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar .zero :
            HasTypeB InBound bud env U v [.const vNameNat [], zT, mT1] (.bvar 0) _)
      simpa [HasTypeB, mT1, VExpr.inst] using IsDefEqB.appDF hm2 h0
    have hD2 : HasTypeB InBound bud env U v
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], zT, mT1]
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l1) := by
      let Γ4 := [.app (.bvar 2) (.bvar 0), .const vNameNat [], zT, mT1]
      have hm3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) mT1 := by
        simpa [HasTypeB, Γ4, mT1, VExpr.liftN] using
          (IsDefEqB.bvar (.succ (.succ (.succ .zero))) :
            HasTypeB InBound bud env U v Γ4 (.bvar 3) _)
      have h1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) (.const vNameNat []) := by
        simpa [HasTypeB, Γ4, VExpr.liftN] using
          (IsDefEqB.bvar (.succ .zero) : HasTypeB InBound bud env U v Γ4 (.bvar 1) _)
      have hSn : HasTypeB InBound bud env U v Γ4
          (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSC Γ4) h1
      simpa [HasTypeB, mT1, VExpr.inst] using IsDefEqB.appDF hm3 hSn
    exact .forallEDF H.inBound_one hBimL (hNC _) (.forallEDF hBl hBl hD1 hD2)
  have hRet : HasTypeB InBound bud env U v [.const vNameNat [], sT, zT, mT1]
      (.app (.bvar 3) (.bvar 0)) (.sort l1) := by
    let Γ4 := [.const vNameNat [], sT, zT, mT1]
    have hm3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) mT1 := by
      simpa [HasTypeB, Γ4, mT1, VExpr.liftN] using
        (IsDefEqB.bvar (.succ (.succ (.succ .zero))) : HasTypeB InBound bud env U v Γ4 (.bvar 3) _)
    have h0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) (.const vNameNat []) := by
      simpa [HasTypeB, Γ4, VExpr.liftN] using
        (IsDefEqB.bvar .zero : HasTypeB InBound bud env U v Γ4 (.bvar 0) _)
    simpa [HasTypeB, mT1, VExpr.inst] using IsDefEqB.appDF hm3 h0
  have hBimN : InBound ((VLevel.imax (.succ .zero) l1).eval v) := inBound_imax H H.inBound_one hBl
  have hInner : HasTypeB InBound bud env U v [mT1]
      (.forallE zT (.forallE sT (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))
      (.sort (.imax l1 (.imax (.imax (.succ .zero) (.imax l1 l1)) (.imax (.succ .zero) l1)))) :=
    .forallEDF hBl (inBound_imax H hBimS hBimN) hZT
      (.forallEDF hBimS hBimN hST (.forallEDF H.inBound_one hBl (hNC _) hRet))
  refine ⟨_, inBound_imax H hBim0 (inBound_imax H hBl (inBound_imax H hBimS hBimN)), ?_⟩
  simpa only [natRecTyB, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] using
    IsDefEqB.forallEDF hBim0 (inBound_imax H hBl (inBound_imax H hBimS hBimN)) hM12 hInner

/-- **Compositional `DefEqsSynInvB` Preservation Across `vNatDecl.addInduct env0`!** -/
theorem defEqsSynInvB_addNat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud0 bud1 : VBudget} {env0 : Spec.VEnv}
    (hSyn0 : DefEqsSynInvB InBound bud0 env0)
    (hSubC : ∀ c us, bud0.okConst c us → bud1.okConst c us)
    (hSubD : ∀ df us, bud0.okDefEq df us → bud1.okDefEq df us)
    (hOldC : ∀ c us, c ≠ vNameNat → c ≠ vNameNatZero → c ≠ vNameNatSucc → c ≠ vNameNat.mkRec →
      bud1.okConst c us → bud0.okConst c us)
    (hOldD : ∀ df us, df ≠ natIotaZeroDfB → df ≠ natIotaSuccDfB →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hfN : env0.constants vNameNat = none) (hfZ : env0.constants vNameNatZero = none)
    (hfS : env0.constants vNameNatSucc = none) (hfR : env0.constants vNameNat.mkRec = none)
    (hB2 : InBound 2) (hokN : bud1.okConst vNameNat []) (hokZ : bud1.okConst vNameNatZero [])
    (hokS : bud1.okConst vNameNatSucc [])
    (hBRec : ∀ k, bud1.okConst vNameNat.mkRec [k] → InBound (k + 1))
    (hBIotaZ : ∀ k, bud1.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud1.okConst vNameNat.mkRec [k])
    (hBIotaS : ∀ k, bud1.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud1.okConst vNameNat.mkRec [k]) :
    DefEqsSynInvB InBound bud1 (vNatDecl.addInduct env0) := by
  let env1 := vNatDecl.addInduct env0
  have hneNZ : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
  have hneNS : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  have hneNR : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hle : env0.LE env1 :=
    ⟨fun c ci hc => by
       rw [vNatDecl_addInduct_const_eq]
       have h1 : c ≠ vNameNat := fun h => by subst h; rw [hfN] at hc; cases hc
       have h2 : c ≠ vNameNatZero := fun h => by subst h; rw [hfZ] at hc; cases hc
       have h3 : c ≠ vNameNatSucc := fun h => by subst h; rw [hfS] at hc; cases hc
       have h4 : c ≠ vNameNat.mkRec := fun h => by subst h; rw [hfR] at hc; cases hc
       simp [h1, h2, h3, h4, hc],
     fun df hd => (vNatDecl_addInduct_defeqs_iff env0 df).mpr (Or.inl hd)⟩
  have hcN : env1.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [vNatDecl_addInduct_const_eq]; simp [hneNR, hneNS, hneNZ]
  have hcZ : env1.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [vNatDecl_addInduct_const_eq]; simp [hneZR, hneZS]
  have hcS : env1.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [vNatDecl_addInduct_const_eq]; simp [hneSR]
  have hcR : env1.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩ := by
    rw [vNatDecl_addInduct_const_eq]; simp
  have hLift : ∀ {U v Γ e1 e2 T}, IsDefEqB InBound bud0 env0 U v Γ e1 e2 T →
      IsDefEqB InBound bud1 env1 U v Γ e1 e2 T := fun h => isDefEqB_lift_env hle hSubC hSubD h
  have hLamNat : ∀ (isSucc : Bool) (us : List Nat),
      let df := if isSucc then natIotaSuccDfB else natIotaZeroDfB
      us.length = 1 → bud1.okDefEq df us →
      let v0 := fun i => us.getD i 0
      (∀ A b, df.lhs = .lam A b →
        ∃ u B, u.WF 1 ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud1 env1 1 v0 [] A (.sort u) ∧
          HasTypeB InBound bud1 env1 1 v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b →
        ∃ u B, u.WF 1 ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud1 env1 1 v0 [] A (.sort u) ∧
          HasTypeB InBound bud1 env1 1 v0 [A] b B) := by
    intro isSucc us df hlen hok v0
    cases us with | nil => cases hlen | cons k t => cases t with | cons _ _ => cases hlen | nil =>
    cases isSucc
    · simp only [df, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hBs, hokR⟩ := hBIotaZ k hok
      have hBl : InBound k := H.inBound_down (Nat.le_succ _) hBs
      have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) :=
        inBound_imax H H.inBound_one (by simpa [v0, VLevel.eval] using hBs)
      have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax (.param 0) (.param 0))).eval v0) :=
        inBound_imax H H.inBound_one (inBound_imax H (by simpa [v0, VLevel.eval] using hBl)
          (by simpa [v0, VLevel.eval] using hBl))
      have hT := natRec_tele_typing H bud1 env1 1 v0 hcN hcZ hcS hcR hokN hokZ hokS
        (l := .param 0) (by simp [VLevel.WF]) (by simpa [v0, VLevel.eval] using hBs)
        (by simpa [v0, VLevel.eval] using hokR) []
      have hUsTail : ∀ u ∈ (natRecUs3 (.param 0)).tail, InBound (u.eval v0) := fun u hu => by
        simp only [natRecUs3, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; simpa [v0, VLevel.eval] using hBl; exact hBimS
      have hDom := hT.1 0 (by simp [natRecTele3])
      have hTailT : ∀ (i : Nat) (hi : i < (natRecTele3 (.param 0)).tail.length),
          HasTypeB InBound bud1 env1 1 v0
            (((natRecTele3 (.param 0)).tail.take i).reverse ++
              [.forallE (.const vNameNat []) (.sort (.param 0))])
            ((natRecTele3 (.param 0)).tail[i]'hi)
            (.sort ((natRecUs3 (.param 0)).tail[i]'(by simpa [natRecTele3, natRecUs3] using hi))) :=
        fun i hi => by
          have h1 := hT.1 (i + 1) (by simp [natRecTele3] at hi ⊢; omega)
          simpa [natRecTele3, natRecUs3, List.take_succ_cons, List.reverse_cons] using h1
      have hL := hasTypeB_lams_of_tele bud1 env1 1 v0 (tele := (natRecTele3 (.param 0)).tail)
        (us := (natRecUs3 (.param 0)).tail) rfl hUsTail hTailT
        (by simpa [natRecTele3, List.reverse_cons] using hT.2.2.2.1)
      have hR := hasTypeB_lams_of_tele bud1 env1 1 v0 (tele := (natRecTele3 (.param 0)).tail)
        (us := (natRecUs3 (.param 0)).tail) rfl hUsTail hTailT
        (by simpa [natRecTele3, List.reverse_cons] using hT.2.2.2.2.1)
      exact ⟨fun A b h => by
          injection h with hA hb; subst hA; subst hb
          exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
            hL⟩,
        fun A b h => by
          injection h with hA hb; subst hA; subst hb
          exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
            hR⟩⟩
    · simp only [df, ↓reduceIte] at hok ⊢
      obtain ⟨hBs, hokR⟩ := hBIotaS k hok
      have hBl : InBound k := H.inBound_down (Nat.le_succ _) hBs
      have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) :=
        inBound_imax H H.inBound_one (by simpa [v0, VLevel.eval] using hBs)
      have hBimS : InBound ((VLevel.imax (.succ .zero) (.imax (.param 0) (.param 0))).eval v0) :=
        inBound_imax H H.inBound_one (inBound_imax H (by simpa [v0, VLevel.eval] using hBl)
          (by simpa [v0, VLevel.eval] using hBl))
      have hT := natRec_tele_typing H bud1 env1 1 v0 hcN hcZ hcS hcR hokN hokZ hokS
        (l := .param 0) (by simp [VLevel.WF]) (by simpa [v0, VLevel.eval] using hBs)
        (by simpa [v0, VLevel.eval] using hokR) []
      have hUsTail : ∀ u ∈ (natRecUs4 (.param 0)).tail, InBound (u.eval v0) := fun u hu => by
        simp only [natRecUs4, natRecUs3, List.cons_append, List.nil_append, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simpa [v0, VLevel.eval] using hBl
        · exact hBimS
        · exact H.inBound_one
      have hDom := hT.2.1 0 (by simp [natRecTele4, natRecTele3])
      have hTailT : ∀ (i : Nat) (hi : i < (natRecTele4 (.param 0)).tail.length),
          HasTypeB InBound bud1 env1 1 v0
            (((natRecTele4 (.param 0)).tail.take i).reverse ++
              [.forallE (.const vNameNat []) (.sort (.param 0))])
            ((natRecTele4 (.param 0)).tail[i]'hi)
            (.sort ((natRecUs4 (.param 0)).tail[i]'(by
              simpa [natRecTele4, natRecTele3, natRecUs4, natRecUs3] using hi))) :=
        fun i hi => by
          have h1 := hT.2.1 (i + 1) (by simp [natRecTele4, natRecTele3] at hi ⊢; omega)
          simpa [natRecTele4, natRecTele3, natRecUs4, natRecUs3, List.take_succ_cons,
            List.reverse_cons] using h1
      have hL := hasTypeB_lams_of_tele bud1 env1 1 v0 (tele := (natRecTele4 (.param 0)).tail)
        (us := (natRecUs4 (.param 0)).tail) rfl hUsTail hTailT
        (by simpa [natRecTele4, natRecTele3, List.reverse_cons] using hT.2.2.2.2.2.2.2.1)
      have hR := hasTypeB_lams_of_tele bud1 env1 1 v0 (tele := (natRecTele4 (.param 0)).tail)
        (us := (natRecUs4 (.param 0)).tail) rfl hUsTail hTailT
        (by simpa [natRecTele4, natRecTele3, List.reverse_cons] using hT.2.2.2.2.2.2.2.2)
      exact ⟨fun A b h => by
          injection h with hA hb; subst hA; subst hb
          exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
            hL⟩,
        fun A b h => by
          injection h with hA hb; subst hA; subst hb
          exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
            hR⟩⟩
  refine ⟨fun df us hdf hlen hok => ?_, fun df hdf => ?_, fun df hdf => ?_, fun df hdf => ?_,
    fun df us hdf hlen hok => ?_, fun df us hdf hlen hok => ?_,
    fun {c ci ls1 ls2 U v} hc hl1 hl2 hw1 hw2 hleq hok => ?_⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · by_cases hZ : df = natIotaZeroDfB
      · subst hZ; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · by_cases hS : df = natIotaSuccDfB
        · subst hS; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · obtain ⟨h1, h2⟩ := hSyn0.pi_inv df us hd0 hlen (hOldD _ _ hZ hS hok)
          exact ⟨fun A B h => let ⟨uA, uB, b1, b2, t1, t2⟩ := h1 A B h
              ⟨uA, uB, b1, b2, hLift t1, hLift t2⟩,
            fun A B h => let ⟨uA, uB, b1, b2, t1, t2⟩ := h2 A B h
              ⟨uA, uB, b1, b2, hLift t1, hLift t2⟩⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · exact hSyn0.no_sort df hd0
    · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · exact hSyn0.no_forallE df hd0
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · exact hSyn0.no_app df hd0
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · by_cases hZ : df = natIotaZeroDfB
      · subst hZ; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · by_cases hS : df = natIotaSuccDfB
        · subst hS; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · obtain ⟨h1, h2⟩ := hSyn0.const_ty df us hd0 hlen (hOldD _ _ hZ hS hok)
          exact ⟨fun c ls h => let ⟨ci, hc, r⟩ := h1 c ls h; ⟨ci, hle.1 _ _ hc, r⟩,
            fun c ls h => let ⟨ci, hc, r⟩ := h2 c ls h; ⟨ci, hle.1 _ _ hc, r⟩⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hdf with hd0 | rfl | rfl
    · by_cases hZ : df = natIotaZeroDfB
      · subst hZ; exact hLamNat false us hlen hok
      · by_cases hS : df = natIotaSuccDfB
        · subst hS; exact hLamNat true us hlen hok
        · obtain ⟨h1, h2⟩ := hSyn0.lam_ty df us hd0 hlen (hOldD _ _ hZ hS hok)
          exact ⟨fun A b h => let ⟨u, B, w, b0, e, t1, t2⟩ := h1 A b h
              ⟨u, B, w, b0, e, hLift t1, hLift t2⟩,
            fun A b h => let ⟨u, B, w, b0, e, t1, t2⟩ := h2 A b h
              ⟨u, B, w, b0, e, hLift t1, hLift t2⟩⟩
    · exact hLamNat false us hlen hok
    · exact hLamNat true us hlen hok
  · rw [vNatDecl_addInduct_const_eq] at hc
    by_cases h1 : c = vNameNat.mkRec
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      match ls1, hl1, ls2, hl2, hleq with
      | [l1], _, [l2], _, .cons heq _ =>
      exact natRecTyB_instL_equiv H hcN hcZ hcS hokN hokZ hokS (hw1 l1 (by simp)) (hw2 l2 (by simp))
        heq (hBRec (l1.eval v) (by simpa using hok))
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameNatSucc
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        refine ⟨.imax (.succ .zero) (.succ .zero), H.inBound_one,
          .forallEDF H.inBound_one H.inBound_one
            (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)
            (.constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN)⟩
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameNatZero
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          exact ⟨.succ .zero, H.inBound_one,
            .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameNat
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            exact ⟨.succ (.succ .zero), hB2, .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
          · simp only [h4, ↓reduceIte] at hc
            obtain ⟨u, hBu, hd⟩ := hSyn0.const_ty_equiv hc hl1 hl2 hw1 hw2 hleq
              (hOldC _ _ h4 h3 h2 h1 hok)
            exact ⟨u, hBu, hLift hd⟩

/-- Lift ANY `DefEqsSynInvB` to `DefEqsLamInvCastB` in 5 lines via `isDefEqB_to_isDefEqCastB`! -/
theorem defEqsLamInvCastB_of_synInvB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hSyn : DefEqsSynInvB InBound bud env) :
    DefEqsLamInvCastB InBound bud env oc := fun df us hdf hlen hok =>
  let hL := hSyn.to_lamInvB df us hdf hlen hok
  ⟨fun A b h => let ⟨u, B, hBu, hA, hb⟩ := hL.1 A b h
      ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
   fun A b h => let ⟨u, B, hBu, hA, hb⟩ := hL.2 A b h
      ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

/-- In ANY `DefEqsSynInvB` env, every well-typed `.const c ls` has `ls.length = ci.uvars`. -/
theorem const_ls_length_of_isDefEqB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hSyn : DefEqsSynInvB InBound bud env)
    {c : VName} {ci : VConstant} (hc : env.constants c = some ci) {ls : List VLevel} :
    ∀ {Γ e1 e2 A}, IsDefEqB InBound bud env U v Γ e1 e2 A →
      (e1 = .const c ls → ls.length = ci.uvars) ∧ (e2 = .const c ls → ls.length = ci.uvars) := by
  intro Γ e1 e2 A hd
  induction hd with
  | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 _ _ _ _ =>
    exact ⟨fun h => by
        injection h with h1 h2; subst h1; subst h2; rw [hc] at hc'
        injection hc' with hci; subst hci; exact hl1,
      fun h => by
        injection h with h1 h2; subst h1; subst h2; rw [hc] at hc'
        injection hc' with hci; subst hci; exact hl2⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ _ b _ _ _ _ _ _ _ _ ihb iha =>
    refine ⟨(fun h => by cases h), fun h => ?_⟩
    cases b with
    | bvar j => cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h; exact iha.1 h
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at h; cases h
    | const _ _ => simp only [VExpr.inst] at h; exact ihb.1 h
    | sort _ | app _ _ | lam _ _ | forallE _ _ => cases h
  | eta _ _ _ ihf _ => exact ⟨(fun h => by cases h), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra _ df ls' hdf hlen _ hok =>
    have hCT := hSyn.const_ty df (ls'.map (VLevel.eval v)) hdf (by simp [hlen]) hok
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hL : df.lhs with
      | const c0 ls0 =>
        simp only [hL, VExpr.instL] at h
        injection h with hc0 hls0; subst hc0
        obtain ⟨ci', hc', hlen0, _, _⟩ := hCT.1 c0 ls0 hL
        rw [hc] at hc'; injection hc' with hci; subst hci; rw [← hls0, List.length_map]; exact hlen0
      | _ => simp only [hL, VExpr.instL] at h; cases h
    · cases hR : df.rhs with
      | const c0 ls0 =>
        simp only [hR, VExpr.instL] at h
        injection h with hc0 hls0; subst hc0
        obtain ⟨ci', hc', hlen0, _, _⟩ := hCT.2 c0 ls0 hR
        rw [hc] at hc'; injection hc' with hci; subst hci; rw [← hls0, List.length_map]; exact hlen0
      | _ => simp only [hR, VExpr.instL] at h; cases h

/-- A constant whose declared type is `.sort w` can NEVER be applied to non-empty arguments in a
well-typed `HasTypeCastB` derivation! -/
theorem apps_sort_args_nil {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {c : VName} {uv : Nat} {w : VLevel} (hc : env.constants c = some ⟨uv, .sort w⟩)
    {Γ : List VExpr} {e : VExpr} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const c ls) args)) : args = [] := by
  cases args with
  | nil => rfl
  | cons a rest =>
    exfalso
    have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
    obtain ⟨_, _, hS⟩ :=
      (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hI).hasTypeB_l
    have hStep : ∀ (hd : VExpr) (xs : List VExpr) (y : VExpr),
        ∃ f x, VExpr.apps hd (y :: xs) = .app f x := by
      intro hd xs; induction xs generalizing hd with
      | nil => intro y; exact ⟨hd, y, rfl⟩
      | cons z zs ih => intro y; exact ih (.app hd y) z
    obtain ⟨f0, x0, hEqA⟩ := hStep (.const c ls) rest a
    rw [hEqA] at hS
    cases hS with
    | ofTy _ ht =>
      obtain ⟨u, _, _, hTyApp⟩ := ht.symm.hasType_l
      rw [← hEqA] at hTyApp
      have hPeel : ∀ (xs : List VExpr) (hd T : VExpr),
          HasTypeB InBound bud env U v Γ (VExpr.apps hd xs) T → xs ≠ [] →
          ∃ A B, HasTypeB InBound bud env U v Γ hd (.forallE A B) := by
        intro xs; induction xs with
        | nil => intro _ _ _ hne; exact absurd rfl hne
        | cons y ys ih =>
          intro hd T hT _
          cases ys with
          | nil =>
            obtain ⟨A, B, hf, _, _⟩ :=
              (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hT hS0.to_envRel).1 hd y rfl
            exact ⟨A, B, hf⟩
          | cons z zs =>
            obtain ⟨_, _, h1⟩ := ih (.app hd y) T hT (by simp)
            obtain ⟨A, B, hf, _, _⟩ :=
              (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1 hd y rfl
            exact ⟨A, B, hf⟩
      obtain ⟨A, B, hPi⟩ := hPeel (a :: rest) (.const c ls) (.sort u) hTyApp (by simp)
      obtain ⟨ci, hc', hEv⟩ :=
        (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hPi hS0.to_envRel).1.2.2.1 c ls rfl
      rw [hc] at hc'; injection hc' with hci; subst hci
      simp only [VExpr.instL, gEval] at hEv
      exact gPi_ne_gSort H bud env U v _ _ (w.inst ls) hEv

/-- Uniform `pi_ind_disj` for `Nat` in ANY `GEnvModel` assigning `gNatType` to `vNameNat`! -/
theorem pi_ind_disj_nat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hMN : ∀ ls, M vNameNat ls = gNatType H bud env U v)
    {Γ : List VExpr} {e A B : VExpr} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const vNameNat ls) args)) : False := by
  have hNil := apps_sort_args_nil H hcl hvPos hM hSyn hcN hwf hI
  subst hNil
  exact pi_ind_disj_of_gTag3 H hcl hvPos hM hSyn hwf
    (fun _ _ => ⟨gIndTagPayload H vNameNat [] [] [],
      by simp only [VExpr.apps, List.foldl_nil, gEval, hMN, gTag_gNatType, gIndTag]⟩) hPi hI

/-- Uniform `sort_ind_disj` for `Nat` in ANY `GEnvModel` assigning `gNatType` to `vNameNat`! -/
theorem sort_ind_disj_nat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hMN : ∀ ls, M vNameNat ls = gNatType H bud env U v)
    {Γ : List VExpr} {u' : VLevel} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const vNameNat ls) args)) : False := by
  have hNil := apps_sort_args_nil H hcl hvPos hM hSyn hcN hwf hI
  subst hNil
  exact sort_ind_disj_of_gTag3 H hcl hvPos hM hSyn hwf
    (fun _ _ => ⟨gIndTagPayload H vNameNat [] [] [],
      by simp only [VExpr.apps, List.foldl_nil, gEval, hMN, gTag_gNatType, gIndTag]⟩) hI

/-- Uniform `ind_inj` for `Nat` in ANY `GEnvModel` + `DefEqsSynInvB` environment! -/
theorem ind_inj_nat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    {Γ : List VExpr} {x : VExpr} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hNm : (decl.types[d]'hd).name = vNameNat)
    (hc : env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  rw [hNm] at hc hx1 hx2
  rw [hcN] at hc; injection hc with hci
  have hUv0 : decl.uvars = 0 := congrArg VConstant.uvars hci.symm
  have hTyEq : decl.indTypeExpr (decl.types[d]'hd) = .sort (.succ .zero) :=
    congrArg VConstant.type hci.symm
  have hAppendNil : decl.params ++ (decl.types[d]'hd).indices = [] := by
    unfold VInductDecl.indTypeExpr at hTyEq
    cases h : decl.params ++ (decl.types[d]'hd).indices with
    | nil => rfl
    | cons _ _ => rw [h] at hTyEq; simp [VExpr.foralls] at hTyEq
  have hNp0 : decl.numParams = 0 := by
    have := (List.append_eq_nil_iff.mp hAppendNil).1; simp [VInductDecl.numParams, this]
  have hIdx0 : (decl.types[d]'hd).indices = [] := (List.append_eq_nil_iff.mp hAppendNil).2
  have hps1 : ps1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hps2 : ps2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hidx1 : idxs1 = [] := List.eq_nil_of_length_eq_zero (by rw [hIdx0] at hI1; exact hI1)
  have hidx2 : idxs2 = [] := List.eq_nil_of_length_eq_zero (by rw [hIdx0] at hI2; exact hI2)
  subst hps1; subst hps2; subst hidx1; subst hidx2
  simp only [List.append_nil, VExpr.apps, List.foldl_nil] at hx1 hx2
  have hLen0 : ∀ ls, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (.const vNameNat ls) → ls = [] := fun ls hx => by
    obtain ⟨_, _, hS⟩ :=
      (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx).hasTypeB_l
    cases hS with
    | ofTy _ ht =>
      obtain ⟨_, _, _, hNTy⟩ := ht.symm.hasType_l
      exact List.eq_nil_of_length_eq_zero
        ((const_ls_length_of_isDefEqB hSyn hcN hNTy).1 rfl)
  rw [hLen0 us1 hx1, hLen0 us2 hx2]
  exact ⟨.nil, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

/-- Standalone recursive `Nat` environment (`vNatDecl.addInduct VEnv.empty`). -/
@[expose] def envNatOnly : Spec.VEnv := vNatDecl.addInduct Spec.VEnv.empty

/-- Headroom-7 budget for `envNatOnly` (`Sort 0..8` via `fun k => k ≤ 7`). -/
@[expose] def budNatOnly7 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 7) VBudget.empty vNatDecl (fun _ => True)

theorem envNatOnly_closed : envNatOnly.Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [envNatOnly, vNatDecl_addInduct_const_eq] at hc
    by_cases h1 : c = vNameNat.mkRec
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hc; subst hc
      exact ⟨by simp [natRecTyB, VExpr.LevelWF, VLevel.WF], by simp [natRecTyB, VExpr.ClosedN]⟩
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameNatSucc
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hc; subst hc
        exact ⟨by simp [VExpr.LevelWF], by simp [VExpr.ClosedN]⟩
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameNatZero
        · simp only [h3, ↓reduceIte, Option.some.injEq] at hc; subst hc
          exact ⟨by simp [VExpr.LevelWF], by simp [VExpr.ClosedN]⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameNat
          · simp only [h4, ↓reduceIte, Option.some.injEq] at hc; subst hc
            exact ⟨by simp [VExpr.LevelWF, VLevel.WF], by simp [VExpr.ClosedN]⟩
          · simp only [h4, ↓reduceIte] at hc; cases hc
  · rcases (vNatDecl_addInduct_defeqs_iff Spec.VEnv.empty df).mp hd with h0 | rfl | rfl
    · cases h0
    · exact ⟨⟨by simp [natIotaZeroDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaZeroDfB, VExpr.ClosedN]⟩,
        ⟨by simp [natIotaZeroDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaZeroDfB, VExpr.ClosedN]⟩,
        ⟨by simp [natIotaZeroDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaZeroDfB, VExpr.ClosedN]⟩⟩
    · exact ⟨⟨by simp [natIotaSuccDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaSuccDfB, VExpr.ClosedN]⟩,
        ⟨by simp [natIotaSuccDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaSuccDfB, VExpr.ClosedN]⟩,
        ⟨by simp [natIotaSuccDfB, VExpr.LevelWF, VLevel.WF],
          by simp [natIotaSuccDfB, VExpr.ClosedN]⟩⟩

/-- Standalone `GEnvModel` on `envNatOnly` under ANY valid budget `bud` (works for `budNat7`,
`budNatOnly7`, AND `VBudget.top`!). -/
theorem gEnvModel_natOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) (hB2 : InBound 2)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hBRec : ∀ k, bud.okConst vNameNat.mkRec [k] →
      InBound (k + 1) ∧ bud.okDefEq natIotaZeroDfB [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaZ : ∀ k, bud.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧ bud.okDefEq natIotaSuccDfB [k])
    (hBIotaS : ∀ k, bud.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k] ∧ bud.okDefEq natIotaZeroDfB [k]) :
    GEnvModel H bud envNatOnly U v
      (gNatExtendM H bud envNatOnly U v fun _ _ => H.empty) :=
  (gEnvModelOn_addNat H envNatOnly_closed hvPos hB2 envUsesOnlyDeclared_empty
    (⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun hd => False.elim hd)⟩ :
      GEnvModelOn H bud envNatOnly Spec.VEnv.empty bud U v _)
    ⟨fun _ _ h => h, fun _ h => h⟩ rfl rfl rfl rfl
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    hokN hokZ hokS
    (fun k h => let ⟨b, z, s⟩ := hBRec k h; ⟨b, h, z, s⟩)
    (fun k h => let ⟨b, r, s⟩ := hBIotaZ k h; ⟨b, r, h, s⟩)
    (fun k h => let ⟨b, r, z⟩ := hBIotaS k h; ⟨b, r, z, h⟩)).to_gEnvModel

/-- Standalone `DefEqsSynInvB` on `envNatOnly` under ANY valid budget `bud`! -/
theorem defEqsSynInvB_natOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} (hB2 : InBound 2)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hBRec : ∀ k, bud.okConst vNameNat.mkRec [k] → InBound (k + 1))
    (hBIotaZ : ∀ k, bud.okDefEq natIotaZeroDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k])
    (hBIotaS : ∀ k, bud.okDefEq natIotaSuccDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameNat.mkRec [k]) :
    DefEqsSynInvB InBound bud envNatOnly :=
  defEqsSynInvB_addNat H (defEqsSynInvB_empty InBound bud)
    (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    rfl rfl rfl rfl hB2 hokN hokZ hokS hBRec hBIotaZ hBIotaS

/-- Concrete `budNat7` (`Sort 0..8`, `<= std3`) budget-obligation bundle for `vNatDecl`! -/
theorem budNat7_nat_obligations :
    InBound8 2 ∧ budNat7.okConst vNameNat [] ∧ budNat7.okConst vNameNatZero [] ∧
    budNat7.okConst vNameNatSucc [] ∧
    (∀ k, budNat7.okConst vNameNat.mkRec [k] →
      InBound8 (k + 1) ∧ budNat7.okDefEq natIotaZeroDfB [k] ∧
      budNat7.okDefEq natIotaSuccDfB [k]) ∧
    (∀ k, budNat7.okDefEq natIotaZeroDfB [k] →
      InBound8 (k + 1) ∧ budNat7.okConst vNameNat.mkRec [k] ∧
      budNat7.okDefEq natIotaSuccDfB [k]) ∧
    (∀ k, budNat7.okDefEq natIotaSuccDfB [k] →
      InBound8 (k + 1) ∧ budNat7.okConst vNameNat.mkRec [k] ∧
      budNat7.okDefEq natIotaZeroDfB [k]) := by
  have hneRN : vNameNat.mkRec ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec").symm
  have hneRZ : vNameNat.mkRec ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneRS : vNameNat.mkRec ≠ vNameNatSucc := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hIota : vNatDecl.iotaDefEqs = [natIotaZeroDfB, natIotaSuccDfB] := by
    have hE : vNatDecl.structEtaDefEq? = none := by simp [VInductDecl.structEtaDefEq?, vNatDecl]
    have hP : vNatDecl.projRedDefEqs = [] := by simp [VInductDecl.projRedDefEqs, vNatDecl]
    have hU : vNatDecl.unitEqDefEq? = none := by
      simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl]
    simpa only [VInductDecl.allDefEqs, hE, hP, hU, show vNatDecl.kDefEq? = none from rfl,
      Option.toList_none, List.append_nil] using vNatDecl_allDefEqs_eq
  have hR_iff : ∀ k, budNat7.okConst vNameNat.mkRec [k] ↔ k ≤ 7 := fun k => by
    simp [budNat7, addInductBudget, VInductDecl.indNames, elimUnivOfRec, vNatDecl,
      hneRN, hneRZ, hneRS]
  have hZ_iff : ∀ k, budNat7.okDefEq natIotaZeroDfB [k] ↔ k ≤ 7 := fun k => by
    rw [budNat7, addInductBudget]; dsimp only; rw [hIota]; simp [elimUnivOfRec, vNatDecl]
  have hS_iff : ∀ k, budNat7.okDefEq natIotaSuccDfB [k] ↔ k ≤ 7 := fun k => by
    rw [budNat7, addInductBudget]; dsimp only; rw [hIota]; simp [elimUnivOfRec, vNatDecl]
  refine ⟨by simp [InBound8],
    by simp [budNat7, addInductBudget, VInductDecl.indNames, vNatDecl],
    by simp [budNat7, addInductBudget, VInductDecl.indNames, vNatDecl],
    by simp [budNat7, addInductBudget, VInductDecl.indNames, vNatDecl],
    fun k h => let hk := (hR_iff k).mp h; ⟨by simp [InBound8]; omega, (hZ_iff k).mpr hk,
      (hS_iff k).mpr hk⟩,
    fun k h => let hk := (hZ_iff k).mp h; ⟨by simp [InBound8]; omega, (hR_iff k).mpr hk,
      (hS_iff k).mpr hk⟩,
    fun k h => let hk := (hS_iff k).mp h; ⟨by simp [InBound8]; omega, (hR_iff k).mpr hk,
      (hZ_iff k).mpr hk⟩⟩

/-- Concrete `GEnvModel` + `DefEqsSynInvB` on `envNatOnly` under **`budNat7`** at `Sort 0..8`! -/
theorem gEnvModel_and_synInvB_natOnly_budNat7 {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) :
    GEnvModel boundedHierarchy8 budNat7 envNatOnly U v
      (gNatExtendM boundedHierarchy8 budNat7 envNatOnly U v fun _ _ => boundedHierarchy8.empty) ∧
    DefEqsSynInvB InBound8 budNat7 envNatOnly := by
  obtain ⟨hB2, hokN, hokZ, hokS, hR, hZ, hS⟩ := budNat7_nat_obligations
  exact ⟨gEnvModel_natOnly boundedHierarchy8 hvPos hB2 hokN hokZ hokS hR hZ hS,
    defEqsSynInvB_natOnly boundedHierarchy8 hB2 hokN hokZ hokS
      (fun k h => (hR k h).1) (fun k h => ⟨(hZ k h).1, (hZ k h).2.1⟩)
      (fun k h => ⟨(hS k h).1, (hS k h).2.1⟩)⟩

/-- Helper: every inductive constant in `envNatOnly` is `vNameNat`! -/
theorem envNatOnly_indConst_eq_nat {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {I : VName} (_hNm : (decl.types[d]'hd).name = I)
    (hc : envNatOnly.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) :
    I = vNameNat := by
  rw [envNatOnly, vNatDecl_addInduct_const_eq] at hc
  have hNotConst : ∀ n ls, decl.indTypeExpr (decl.types[d]'hd) ≠ .const n ls := by
    intro n ls; unfold VInductDecl.indTypeExpr
    cases decl.params ++ (decl.types[d]'hd).indices <;> simp [VExpr.foralls]
  have hNotRec : decl.indTypeExpr (decl.types[d]'hd) ≠ natRecTyB := by
    unfold VInductDecl.indTypeExpr natRecTyB
    intro h
    have hEnd : ∀ tele (w : VLevel), VExpr.foralls tele (.sort w) ≠
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      intro tele w; cases tele with
      | nil => simp [VExpr.foralls]
      | cons _ t1 => cases t1 with
        | nil => simp [VExpr.foralls]
        | cons _ t2 => cases t2 with
          | nil => simp [VExpr.foralls]
          | cons _ t3 => cases t3 with
            | nil => simp [VExpr.foralls]
            | cons _ t4 => cases t4 with
              | nil => simp [VExpr.foralls]
              | cons _ _ => simp [VExpr.foralls]
    exact hEnd _ _ h
  have hNotSucc : decl.indTypeExpr (decl.types[d]'hd) ≠
      .forallE (.const vNameNat []) (.const vNameNat []) := by
    unfold VInductDecl.indTypeExpr
    cases h : decl.params ++ (decl.types[d]'hd).indices with
    | nil => simp [VExpr.foralls]
    | cons _ t1 => cases t1 <;> simp [VExpr.foralls]
  by_cases h1 : I = vNameNat.mkRec
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hc
    exact absurd (congrArg VConstant.type hc).symm hNotRec
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : I = vNameNatSucc
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hc
      exact absurd (congrArg VConstant.type hc).symm hNotSucc
    · simp only [h2, ↓reduceIte] at hc
      by_cases h3 : I = vNameNatZero
      · simp only [h3, ↓reduceIte, Option.some.injEq] at hc
        exact absurd (congrArg VConstant.type hc).symm (hNotConst _ _)
      · simp only [h3, ↓reduceIte] at hc
        by_cases h4 : I = vNameNat
        · exact h4
        · simp only [h4, ↓reduceIte] at hc; cases hc

end GNatModelExtSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 natRecNeutSyn_isTmSyn
#assert_std3 gNatRecVal_spec
#assert_std3 gNat_iota_defeq_spec
#assert_std3 vNat_names_ne
#assert_std3 vNatDecl_addInduct_const_eq
#assert_std3 vNatDecl_addInduct_defeqs_iff
#assert_std3 gNatExtendM
#assert_std3 gEnvModelOn_addNat
#assert_std3 defEqsSynInvB_addNat
#assert_std3 defEqsLamInvCastB_of_synInvB
#assert_std3 const_ls_length_of_isDefEqB
#assert_std3 apps_sort_args_nil
#assert_std3 pi_ind_disj_nat
#assert_std3 sort_ind_disj_nat
#assert_std3 ind_inj_nat
#assert_std3 envNatOnly
#assert_std3 budNatOnly7
#assert_std3 envNatOnly_closed
#assert_std3 gEnvModel_natOnly
#assert_std3 defEqsSynInvB_natOnly
#assert_std3 budNat7_nat_obligations
#assert_std3 gEnvModel_and_synInvB_natOnly_budNat7
#assert_std3 envNatOnly_indConst_eq_nat

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat
