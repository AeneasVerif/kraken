/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Ideal-Reduction Helpers (`29`)

Pure math & separation-logic array helpers (`<= std3`, `0` `sorry`) supporting
`fmpz_mpoly_divrem_ideal_monic` (`29`):
* `mpolyIdealSum` coefficient homomorphism and hit/miss reduction steps preserving
  `mpolyDivremIdealSpec` and strictly decreasing `mpolyLeadMeasure`.
* `FmpzMpolyArrayAt` focusing, monotonicity, and `40 * Gs.length < 2 ^ 64` bound.
* `FmpzMpolyArrAtCap` / `FmpzMpolyArrSlots` list-indexed domain-tracked array predicates
  and `kept_arena` steal/release helpers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Ideal-Reduction Math Helpers -/

@[expose] def mpolyIdealSum (qs gens : List FmpzMpoly) (init : FmpzMpoly) : FmpzMpoly :=
  (qs.zip gens).foldl (fun acc p => mpolyAdd acc (mpolyMul p.1 p.2)) init

theorem mpolyIdealSum_nil (init : FmpzMpoly) : mpolyIdealSum [] [] init = init := rfl

theorem mpolyIdealSum_cons (q g : FmpzMpoly) (qs gens : List FmpzMpoly) (init : FmpzMpoly) :
    mpolyIdealSum (q :: qs) (g :: gens) init =
      mpolyIdealSum qs gens (mpolyAdd init (mpolyMul q g)) := rfl

theorem mpolyIdealSum_coeffAt : ∀ (qs gens : List FmpzMpoly) (init : FmpzMpoly) (e : MpolyExp),
    mpolyCoeffAt (mpolyIdealSum qs gens init) e =
      mpolyCoeffAt init e +
      (qs.zip gens).foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0
  | [], _, init, e => by simp [mpolyIdealSum]
  | _ :: _, [], init, e => by simp [mpolyIdealSum]
  | q :: qs, g :: gens, init, e => by
    rw [mpolyIdealSum_cons, mpolyIdealSum_coeffAt qs gens _ e, mpolyCoeffAt_add]
    have hshift : ∀ (l : List (FmpzMpoly × FmpzMpoly)) (a : Int),
        l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) a =
          a + l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, Int.zero_add]
        rw [ih (a + _), ih (mpolyCoeffAt _ e)]; omega
    simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
    rw [hshift (qs.zip gens) (mpolyCoeffAt (mpolyMul q g) e)]; omega

theorem mpolyIdealSum_nvars : ∀ (qs gens : List FmpzMpoly) (init : FmpzMpoly),
    (mpolyIdealSum qs gens init).nvars = init.nvars
  | [], _, init => rfl
  | _ :: _, [], init => rfl
  | q :: qs, g :: gens, init => by
    rw [mpolyIdealSum_cons, mpolyIdealSum_nvars]; rfl

theorem mpolyIdealSum_isCanonical : ∀ (qs gens : List FmpzMpoly) (init : FmpzMpoly),
    mpolyIsCanonical init →
    (∀ q ∈ qs, mpolyExpLenOk q ∧ q.nvars = init.nvars) →
    (∀ g ∈ gens, mpolyExpLenOk g ∧ g.nvars = init.nvars) →
    mpolyIsCanonical (mpolyIdealSum qs gens init)
  | [], _, init, hI, _, _ => hI
  | _ :: _, [], init, hI, _, _ => hI
  | q :: qs, g :: gens, init, hI, hQs, hGs => by
    rw [mpolyIdealSum_cons]
    have hq := hQs q (List.mem_cons_self ..)
    have hg := hGs g (List.mem_cons_self ..)
    have hmulCan := mpolyMul_isCanonical hq.1 hg.1 (hq.2.trans hg.2.symm)
    have haddCan := mpolyAdd_isCanonical (fun t ht => (hI.1 t ht).2)
      (fun t ht => (hmulCan.1 t ht).2) (by dsimp [mpolyMul, mpolyCanon]; exact hq.2.symm)
    exact mpolyIdealSum_isCanonical qs gens _ haddCan
      (fun x hx => hQs x (List.mem_cons_of_mem q hx))
      (fun x hx => hGs x (List.mem_cons_of_mem g hx))

theorem mpolyIdealSum_zeros : ∀ (nv : Nat) (gens : List FmpzMpoly) (init : FmpzMpoly),
    mpolyIsCanonical init → init.nvars = nv →
    (∀ g ∈ gens, mpolyExpLenOk g ∧ g.nvars = nv) →
    mpolyIdealSum (List.replicate gens.length (mpolyZero nv)) gens init = init
  | _, [], init, _, _, _ => rfl
  | nv, g :: gens, init, hI, hInv, hGs => by
    subst hInv
    simp only [List.length_cons, List.replicate_succ, mpolyIdealSum_cons]
    have hg := hGs g (List.mem_cons_self ..)
    have hzm : mpolyMul (mpolyZero init.nvars) g = mpolyZero init.nvars := by
      rw [← hg.2]; exact mpolyZero_mul hg.1
    rw [hzm, mpolyAdd_zero hI]
    exact mpolyIdealSum_zeros init.nvars gens init hI rfl (fun x hx =>
          hGs x (List.mem_cons_of_mem g hx))

theorem mpolyIdealSum_set_coeffAt : ∀ (qs gens : List FmpzMpoly) (k : Nat) (q' : FmpzMpoly)
    (hk : k < qs.length) (hEq : qs.length = gens.length) (e : MpolyExp),
    ((qs.set k q').zip gens).foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 =
      (qs.zip gens).foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 -
      mpolyCoeffAt (mpolyMul (qs[k]'hk) (gens[k]'(by omega))) e +
      mpolyCoeffAt (mpolyMul q' (gens[k]'(by omega))) e
  | [], _, _, _, hk, _, _ => by simp at hk
  | _ :: _, [], _, _, _, hEq, _ => by simp at hEq
  | q :: qs, g :: gens, 0, q', _, _, e => by
    have hshift : ∀ (l : List (FmpzMpoly × FmpzMpoly)) (a : Int),
        l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) a =
          a + l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, Int.zero_add]
        rw [ih (a + _), ih (mpolyCoeffAt _ e)]; omega
    simp only [List.set_cons_zero, List.zip_cons_cons, List.foldl_cons, List.getElem_cons_zero]
    rw [Int.zero_add, Int.zero_add,
      hshift (qs.zip gens) (mpolyCoeffAt (mpolyMul q' g) e),
      hshift (qs.zip gens) (mpolyCoeffAt (mpolyMul q g) e)]; omega
  | q :: qs, g :: gens, k + 1, q', hk, hEq, e => by
    have hshift : ∀ (l : List (FmpzMpoly × FmpzMpoly)) (a : Int),
        l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) a =
          a + l.foldl (fun acc p => acc + mpolyCoeffAt (mpolyMul p.1 p.2) e) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, Int.zero_add]
        rw [ih (a + _), ih (mpolyCoeffAt _ e)]; omega
    simp only [List.set_cons_succ, List.zip_cons_cons, List.foldl_cons, List.getElem_cons_succ,
      Int.zero_add]
    rw [hshift ((qs.set k q').zip gens) (mpolyCoeffAt (mpolyMul q g) e),
      hshift (qs.zip gens) (mpolyCoeffAt (mpolyMul q g) e),
      mpolyIdealSum_set_coeffAt qs gens k q' (Nat.lt_of_succ_lt_succ hk) (Nat.succ.inj hEq) e]
    omega

theorem mpolyIdeal_step_hit {F P Rem : FmpzMpoly} {Qs Gs : List FmpzMpoly}
    {hit : Nat} {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm} {qexp : MpolyExp}
    (hQsLen : Qs.length = Gs.length) (hhit : hit < Gs.length)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g ∧ mpolyIsMonic g)
    (hu32P : mpolyExpsU32 P.terms)
    (hP : P.terms = p0 :: pRest) (hG : (Gs[hit]'hhit).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true)
    (hqexp : qexp = mpolyExpSub p0.exp g0.exp)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F)
    (hOrderQ : ∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by omega)).terms,
      ∀ r ∈ P.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt) :
    let Qhit := Qs[hit]'(by omega)
    let Qhit' : FmpzMpoly := ⟨F.nvars, Qhit.terms ++ [⟨p0.coeff, qexp⟩]⟩
    let Qs' := Qs.set hit Qhit'
    let Prod := mpolyMulTermSpec (Gs[hit]'hhit) p0.coeff qexp
    let P' := mpolySub P Prod
    mpolyIsCanonical Qhit' ∧
    (∀ q ∈ Qs', q.nvars = F.nvars ∧ mpolyIsCanonical q) ∧
    mpolyIdealSum Qs' Gs (mpolyAdd Rem P') = F ∧
    (∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs'[k]'(by simp [Qs', hQsLen, hk])).terms,
      ∀ r ∈ P'.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt) ∧
    (∀ t ∈ Rem.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    (mpolyExpsU32 Prod.terms → mpolyLeadMeasure P' < mpolyLeadMeasure P) := by
  have hp0Mem : p0 ∈ P.terms := by rw [hP]; exact List.mem_cons_self ..
  have hgMem : Gs[hit]'hhit ∈ Gs := List.getElem_mem hhit
  obtain ⟨hGnv, hcanG, hmonG⟩ := hcanGs (Gs[hit]'hhit) hgMem
  have hg0Mem : g0 ∈ (Gs[hit]'hhit).terms := by rw [hG]; exact List.mem_cons_self ..
  have hg0Coeff : g0.coeff = 1 := by
    have hm := hmonG.2; rw [hG] at hm; exact hm
  have hp0Nz : p0.coeff ≠ 0 := (hcanP.1 p0 hp0Mem).1
  have hp0Len : p0.exp.length = F.nvars := (hcanP.1 p0 hp0Mem).2.trans hPNv
  have hg0Len : g0.exp.length = F.nvars := (hcanG.1 g0 hg0Mem).2.trans hGnv
  have hqeLen : qexp.length = F.nvars := by rw [hqexp, mpolyExpSub_length _ _ (by omega), hp0Len]
  have haddCancel : mpolyExpAdd qexp g0.exp = p0.exp := by
    rw [hqexp]; exact mpolyExpAdd_sub_cancel hdiv
  have haddCancel' : mpolyExpAdd g0.exp qexp = p0.exp := by rw [mpolyExpAdd_comm]; exact haddCancel
  let Qhit := Qs[hit]'(by omega)
  obtain ⟨hQhitNv, hcanQhit⟩ := hcanQs Qhit (List.getElem_mem (by omega))
  let Qhit' : FmpzMpoly := ⟨F.nvars, Qhit.terms ++ [⟨p0.coeff, qexp⟩]⟩
  have hcanQhit' : mpolyIsCanonical Qhit' := by
    have hEq : Qhit = ⟨F.nvars, Qhit.terms⟩ := by
      cases hQ : Qhit; simp only [hQ] at hQhitNv; subst hQhitNv; rfl
    have h0 : mpolyIsCanonical ⟨F.nvars, Qhit.terms⟩ := by rwa [← hEq]
    refine mpolyIsCanonical_append_term h0 hp0Nz hqeLen (fun hne => ?_)
    have hlastMem : Qhit.terms[Qhit.terms.length - 1]'(by
        have := list_length_pos_of_ne_nil hne; omega) ∈ Qhit.terms := List.getElem_mem _
    have hgt := hOrderQ hit hhit _ hlastMem p0 hp0Mem g0 (by simp [hG])
    rw [← haddCancel] at hgt
    have hlastLen : (Qhit.terms[Qhit.terms.length - 1]'(by
        have := list_length_pos_of_ne_nil hne; omega)).exp.length = g0.exp.length := by
      have h1 := (h0.1 _ hlastMem).2; dsimp only at h1; omega
    rwa [mpolyExpCmp_add_right hlastLen (by omega)] at hgt
  let Qs' := Qs.set hit Qhit'
  have hcanQs' : ∀ q ∈ Qs', q.nvars = F.nvars ∧ mpolyIsCanonical q := by
    have hmemSet : ∀ {α : Type} {l : List α} {i : Nat} {x y : α},
      y ∈ l.set i x → y ∈ l ∨ y = x := by
      intro α l; induction l with
      | nil => intro _ _ _ h; cases h
      | cons a as ih =>
        intro i x y hy; cases i with
        | zero => simp only [List.set_cons_zero, List.mem_cons] at hy
                  exact hy.elim Or.inr (fun h => Or.inl (List.mem_cons_of_mem a h))
        | succ i' => simp only [List.set_cons_succ, List.mem_cons] at hy
                     exact hy.elim (fun h => Or.inl (h ▸ List.mem_cons_self ..))
                       (fun h => (ih h).elim (fun h' => Or.inl (List.mem_cons_of_mem a h')) Or.inr)
    intro q hq; rcases hmemSet hq with hOld | rfl
    · exact hcanQs q hOld
    · exact ⟨rfl, hcanQhit'⟩
  let Prod := mpolyMulTermSpec (Gs[hit]'hhit) p0.coeff qexp
  have hProdCan : mpolyIsCanonical Prod :=
    mpolyMulTerm_isCanonical p0.coeff (fun t ht => (hcanG.1 t ht).2) (by omega)
  have hProdLead : Prod.terms = p0 :: (gRest.map fun t => ⟨t.coeff * p0.coeff,
        mpolyExpAdd t.exp qexp⟩) := by
    have h := mpolyMulTerm_direct hcanG hp0Nz (by omega : qexp.length = (Gs[hit]'hhit).nvars)
    change (mpolyMulTerm (Gs[hit]'hhit) p0.coeff qexp).terms = _
    rw [h, hG]; simp only [List.map_cons, hg0Coeff, Int.one_mul, haddCancel']
  let P' := mpolySub P Prod
  have hSubLt : ∀ r ∈ P'.terms, mpolyExpCmp r.exp p0.exp = .lt :=
    mpolySub_cancel_lead hcanP hProdCan (by dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; omega)
      hP hProdLead
  have hQhit'Eq : Qhit' = mpolyAdd Qhit (mpolyMonomial F.nvars p0.coeff qexp) := by
    have hcanM := mpolyMonomial_isCanonical p0.coeff hqeLen
    have hMonNv : (mpolyMonomial F.nvars p0.coeff qexp).nvars = F.nvars := by
      simp [mpolyMonomial, hp0Nz]
    apply mpolyIsCanonical_ext hcanQhit'
      (mpolyAdd_isCanonical (fun t ht => (hcanQhit.1 t ht).2) (fun t ht => (hcanM.1 t ht).2)
        (by rw [hQhitNv, hMonNv])) hQhitNv.symm
    intro e
    rw [mpolyCoeffAt_add, mpolyCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_append_singleton]
    simp [mpolyMonomial, hp0Nz, mpolyCoeffAt, mpolyTermsCoeffAt]
  have hProdEq : Prod = mpolyMul (mpolyMonomial F.nvars p0.coeff qexp) (Gs[hit]'hhit) := by
    have hlenG : mpolyExpLenOk (Gs[hit]'hhit) := fun t ht => (hcanG.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial (Gs[hit]'hhit).nvars p0.coeff qexp) :=
      fun t ht =>
        ((mpolyMonomial_isCanonical p0.coeff
          (by omega : qexp.length = (Gs[hit]'hhit).nvars)).1 t ht).2
    have h1 := mpolyMulTerm_eq_mul (p := Gs[hit]'hhit) p0.coeff (e := qexp) hlenG (by omega)
    have h2 := mpolyMul_comm hlenG hlenM (by simp [mpolyMonomial, hp0Nz])
    change mpolyMulTerm (Gs[hit]'hhit) p0.coeff qexp = _; rw [h1, h2, hGnv]
  have hInvEq' : mpolyIdealSum Qs' Gs (mpolyAdd Rem P') = F := by
    have hP'Can : mpolyIsCanonical P' :=
      mpolySub_isCanonical (fun t ht => (hcanP.1 t ht).2) (fun t ht => (hProdCan.1 t ht).2)
        (by dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; omega)
    have hAddCan : mpolyIsCanonical (mpolyAdd Rem P') :=
      mpolyAdd_isCanonical (fun t ht => (hcanRem.1 t ht).2) (fun t ht => (hP'Can.1 t ht).2)
        (by dsimp [P', mpolySub, mpolyCanon]; omega)
    have hSumCan : mpolyIsCanonical (mpolyIdealSum Qs' Gs (mpolyAdd Rem P')) :=
      mpolyIdealSum_isCanonical Qs' Gs _ hAddCan
        (fun q hq => let h := hcanQs' q hq;
          ⟨fun t ht => (h.2.1 t ht).2, by dsimp [mpolyAdd, mpolyCanon]; omega⟩)
        (fun g hg => let h := hcanGs g hg;
          ⟨fun t ht => (h.2.1.1 t ht).2, by dsimp [mpolyAdd, mpolyCanon]; omega⟩)
    apply mpolyIsCanonical_ext hSumCan hcanF
      (by rw [mpolyIdealSum_nvars]; dsimp [mpolyAdd, mpolyCanon]; exact hRemNv)
    intro e
    have hmulAdd : mpolyMul Qhit' (Gs[hit]'hhit) = mpolyAdd (mpolyMul Qhit (Gs[hit]'hhit)) Prod :=
      by
      have hMonNv : (mpolyMonomial F.nvars p0.coeff qexp).nvars = F.nvars := by
        simp [mpolyMonomial, hp0Nz]
      rw [hQhit'Eq, mpolyAdd_mul (fun t ht => (hcanQhit.1 t ht).2)
        (fun t ht => ((mpolyMonomial_isCanonical p0.coeff hqeLen).1 t ht).2)
        (fun t ht => (hcanG.1 t ht).2) (by rw [hQhitNv, hMonNv]) (by rw [hMonNv, hGnv]), ← hProdEq]
    rw [mpolyIdealSum_coeffAt, mpolyIdealSum_set_coeffAt Qs Gs hit Qhit' (by omega) hQsLen e,
      hmulAdd, mpolyCoeffAt_add, mpolyCoeffAt_add, mpolyCoeffAt_sub, ← hInvEq,
      mpolyIdealSum_coeffAt, mpolyCoeffAt_add]
    dsimp only [Qhit]; omega
  refine ⟨hcanQhit', hcanQs', hInvEq', ?_, ?_, fun hu32Prod => ?_⟩
  · intro k hk t ht r hr gl hgl
    have hrGt : mpolyExpCmp p0.exp r.exp = .gt := (mpolyExpCmp_gt_iff_lt _ _).mpr (hSubLt r hr)
    by_cases hkeq : k = hit
    · subst hkeq
      simp only [List.getElem_set_self, List.mem_append, List.mem_singleton] at ht
      have hglEq : gl = g0 := by simp [hG] at hgl; exact hgl.symm
      subst hglEq
      rcases ht with hOld | rfl
      · exact mpolyExpCmp_gt_trans (hOrderQ k hk t hOld p0 hp0Mem gl hgl) hrGt
      · rw [haddCancel]; exact hrGt
    · simp only [List.getElem_set_ne (Ne.symm hkeq)] at ht
      exact mpolyExpCmp_gt_trans (hOrderQ k hk t ht p0 hp0Mem gl hgl) hrGt
  · intro t ht r hr
    have hrGt : mpolyExpCmp p0.exp r.exp = .gt := (mpolyExpCmp_gt_iff_lt _ _).mpr (hSubLt r hr)
    exact mpolyExpCmp_gt_trans (hOrderR t ht p0 hp0Mem) hrGt
  · exact mpolySub_cancel_lead_measure hcanP hProdCan
      (by dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; omega) hu32P hu32Prod hP hProdLead

theorem mpolyIdeal_step_miss {F P Rem : FmpzMpoly} {Qs Gs : List FmpzMpoly}
    {p0 : MpolyTerm} {pRest : List MpolyTerm}
    (hQsLen : Qs.length = Gs.length)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars)
    (hcanF : mpolyIsCanonical F) (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g ∧ mpolyIsMonic g)
    (hu32P : mpolyExpsU32 P.terms) (hP : P.terms = p0 :: pRest)
    (hIndivP0 : ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides p0.exp lt.exp = false | [] => True)
    (hIndivR : ∀ t ∈ Rem.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F)
    (hOrderQ : ∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by omega)).terms,
      ∀ r ∈ P.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt) :
    let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩
    let P' : FmpzMpoly := ⟨F.nvars, pRest⟩
    mpolyIsCanonical Rem' ∧ mpolyIsCanonical P' ∧
    (∀ t ∈ Rem'.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True) ∧
    mpolyIdealSum Qs Gs (mpolyAdd Rem' P') = F ∧
    (∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by omega)).terms,
      ∀ r ∈ P'.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt) ∧
    (∀ t ∈ Rem'.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    mpolyLeadMeasure P' < mpolyLeadMeasure P := by
  have hp0Mem : p0 ∈ P.terms := by rw [hP]; exact List.mem_cons_self ..
  have hp0Nz : p0.coeff ≠ 0 := (hcanP.1 p0 hp0Mem).1
  have hp0Len : p0.exp.length = F.nvars := (hcanP.1 p0 hp0Mem).2.trans hPNv
  let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩
  let P' : FmpzMpoly := ⟨F.nvars, pRest⟩
  have hcanRem' : mpolyIsCanonical Rem' := by
    have hEq : Rem = ⟨F.nvars, Rem.terms⟩ := by cases Rem; simp at hRemNv; subst hRemNv; rfl
    have h0 : mpolyIsCanonical ⟨F.nvars, Rem.terms⟩ := by rwa [← hEq]
    refine mpolyIsCanonical_append_term h0 hp0Nz hp0Len (fun hne => ?_)
    have hlastMem : Rem.terms[Rem.terms.length - 1]'(by
        have := list_length_pos_of_ne_nil hne; omega) ∈ Rem.terms := List.getElem_mem _
    exact hOrderR _ hlastMem p0 hp0Mem
  have hcanP' : mpolyIsCanonical P' :=
    ⟨fun r hr => let h := hcanP.1 r (by rw [hP]; exact List.mem_cons_of_mem p0 hr); ⟨h.1,
      h.2.trans hPNv⟩,
     mpolyTermsSorted_tail (hP ▸ hcanP.2)⟩
  have hIndivR' : ∀ t ∈ Rem'.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True := by
    intro t ht g hg; simp only [Rem', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl
    · exact hIndivR t hOld g hg
    · exact hIndivP0 g hg
  have hInvEq' : mpolyIdealSum Qs Gs (mpolyAdd Rem' P') = F := by
    have hAddCan := mpolyAdd_isCanonical (fun t ht => (hcanRem'.1 t ht).2)
      (fun t ht => (hcanP'.1 t ht).2) rfl
    have hSumCan := mpolyIdealSum_isCanonical Qs Gs _ hAddCan
      (fun q hq => let h := hcanQs q hq; ⟨fun t ht => (h.2.1 t ht).2, h.1⟩)
      (fun g hg => let h := hcanGs g hg; ⟨fun t ht => (h.2.1.1 t ht).2, h.1⟩)
    apply mpolyIsCanonical_ext hSumCan hcanF (by rw [mpolyIdealSum_nvars]; rfl)
    intro e
    rw [mpolyIdealSum_coeffAt, ← hInvEq, mpolyIdealSum_coeffAt, mpolyCoeffAt_add, mpolyCoeffAt_add,
      mpolyCoeffAt, mpolyCoeffAt, mpolyCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_append_singleton,
      hP, mpolyTermsCoeffAt_cons]
    dsimp only [Rem', P']; omega
  have hOrderR' : ∀ t ∈ Rem'.terms, ∀ r ∈ P'.terms, mpolyExpCmp t.exp r.exp = .gt := by
    intro t ht r hr
    have hrMem : r ∈ P.terms := by rw [hP]; exact List.mem_cons_of_mem p0 hr
    simp only [Rem', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl
    · exact hOrderR t hOld r hrMem
    · exact mpolyTermsSorted_head_gt (hP ▸ hcanP.2) r hr
  have hMeasDec : mpolyLeadMeasure P' < mpolyLeadMeasure P := by
    unfold mpolyLeadMeasure; rw [hP]
    cases hpR : pRest with
    | nil => dsimp only [P']; rw [hpR]; dsimp only; omega
    | cons p1 ps =>
      dsimp only [P']; rw [hpR]; dsimp only
      have hgt : mpolyExpCmp p0.exp p1.exp = .gt :=
        mpolyTermsSorted_head_gt (hP ▸ hcanP.2) p1 (by rw [hpR]; exact List.mem_cons_self ..)
      have hlt : mpolyExpCmp p1.exp p0.exp = .lt := (mpolyExpCmp_gt_iff_lt _ _).mp hgt
      have hp1Mem : p1 ∈ P.terms := by
        rw [hP, hpR]; exact List.mem_cons_of_mem p0 (List.mem_cons_self ..)
      have hlen : p1.exp.length = p0.exp.length := by
        have h1 := (hcanP.1 p1 hp1Mem).2; have h2 := (hcanP.1 p0 hp0Mem).2; omega
      have h := (mpolyExpCmp_lt_iff_lexRank hlen (hu32P p1 hp1Mem) (hu32P p0 hp0Mem)).mp hlt
      omega
  refine ⟨hcanRem', hcanP', hIndivR', hInvEq', ?_, hOrderR', hMeasDec⟩
  intro k hk t ht r hr gl hgl
  exact hOrderQ k hk t ht r (by rw [hP]; exact List.mem_cons_of_mem p0 hr) gl hgl

/-! ## 2. `FmpzMpolyArrayAt` & `FmpzMpolyArrAtCap` Separation-Logic Helpers -/

theorem fmpzMpolyArrayAt_mono {st st' : PoolState} {p : BitVec 64} :
    ∀ {Gs : List FmpzMpoly} {m : Mem 64}, st.Extends st' →
      FmpzMpolyArrayAt st p Gs m → FmpzMpolyArrayAt st' p Gs m
  | [], _, _, hm => hm
  | _ :: _, _, hExt, hm =>
    sep_mono2_mp (fun _ h => FmpzMpolyAt.mono hExt h)
      (fun _ h => fmpzMpolyArrayAt_mono hExt h) hm

theorem fmpzMpolyArrayAt_split {st : PoolState} :
    ∀ (Gs : List FmpzMpoly) (p : BitVec 64) (k : Nat) (hk : k < Gs.length),
      FmpzMpolyArrayAt st p Gs =
        (FmpzMpolyArrayAt st p (Gs.take k) ⋆
         FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆
         FmpzMpolyArrayAt st (p + BitVec.ofNat 64 (40 * (k + 1))) (Gs.drop (k + 1)))
  | [], _, _, hk => by simp at hk
  | g :: gs, p, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
      Nat.mul_zero, BitVec.add_zero, FmpzMpolyArrayAt, emp_sep]
  | g :: gs, p, k + 1, hk => by
    have ih := fmpzMpolyArrayAt_split (st := st) gs (p + 40#64) k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, FmpzMpolyArrayAt]
    rw [ih]
    have ha1 : p + 40#64 + BitVec.ofNat 64 (40 * k) = p + BitVec.ofNat 64 (40 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    have ha2 : p + 40#64 + BitVec.ofNat 64 (40 * (k + 1)) =
      p + BitVec.ofNat 64 (40 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    rw [ha1, ha2]; simp only [sep_assoc]

theorem fmpzMpolyAt_to_cap_withDom {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : P.nvars < 2 ^ 64)
    (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    ∃ (al : Nat) (d : BitVec 64 → Prop), (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hAt, hR⟩
  obtain ⟨al, hCap⟩ := fmpzMpolyAt_to_atCap hnv hAt
  exact ⟨al, fun k => k ∈ m1, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hCap, fun _ => Iff.rfl⟩, hR⟩⟩

/-- Any memory holding `FmpzMpolyArrayAt st p Gs` satisfies `40 * Gs.length < 2 ^ 64` (since element
`461168601842738790` at offset `+16` wraps mod `2^64` onto element `0` at offset `+0`). -/
theorem fmpzMpolyArrayAt_len_bound {st : PoolState} {p : BitVec 64} {Gs : List FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) : 40 * Gs.length < 2 ^ 64 := by
  by_cases h : 40 * Gs.length < 2 ^ 64
  · exact h
  · exfalso
    let q0 : Nat := 461168601842738790
    have hq0Lt : q0 < Gs.length := by dsimp [q0]; omega
    have h0Lt : 0 < Gs.length := by omega
    have hsp0 := fmpzMpolyArrayAt_split (st := st) Gs p 0 h0Lt
    have hm0 := hm; rw [hsp0] at hm0
    have htail : (FmpzMpolyArrayAt st (p + 40#64) (Gs.drop 1) ⋆
          (FmpzMpolyAt st p (Gs[0]'h0Lt) ⋆ R)) m := by
      simp only [List.take_zero, FmpzMpolyArrayAt, emp_sep, Nat.mul_zero, BitVec.add_zero] at hm0
      framecalc using hm0
    have hq1Lt : q0 - 1 < (Gs.drop 1).length := by simp [q0]; omega
    have hsp1 := fmpzMpolyArrayAt_split (st := st) (Gs.drop 1) (p + 40#64) (q0 - 1) hq1Lt
    rw [hsp1] at htail
    have hwrap : p + 40#64 + BitVec.ofNat 64 (40 * (q0 - 1)) + 16#64 = p := by
      have h1 : (40#64 : BitVec 64) + (BitVec.ofNat 64 (40 * (q0 - 1)) + 16#64) = 0#64 := by decide
      rw [BitVec.add_assoc, BitVec.add_assoc, h1, BitVec.add_zero]
    have h0cell : ∃ (c0 : BitVec 64) (R0 : Mem 64 → Prop), (cell64 p c0 ⋆
        FmpzMpolyAt st (p + 40#64 + BitVec.ofNat 64 (40 * (q0 - 1))) ((Gs.drop 1)[q0 - 1]'hq1Lt) ⋆
        R0) m := by
      rcases sep_iff.mp (by framecalc using htail : (FmpzMpolyAt st p (Gs[0]'h0Lt) ⋆ _) m)
        with ⟨m1, m2, hu, hd, ⟨c0, _, _, _, _, _, _, _, _, _, _, hmA⟩, h2⟩
      have hA := sep_iff.mpr ⟨m1, m2, hu, hd, hmA, h2⟩
      exact ⟨c0, _, by framecalc using hA⟩
    obtain ⟨c0, R0, hfl0⟩ := h0cell
    rcases sep_iff.mp (by framecalc using hfl0 :
        (FmpzMpolyAt st (p + 40#64 + BitVec.ofNat 64 (40 * (q0 - 1))) ((Gs.drop 1)[q0 - 1]'hq1Lt) ⋆
          (cell64 p c0 ⋆ R0)) m)
      with ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, _, _, _, _, _, _, hmB⟩, h2⟩
    have hB := sep_iff.mpr ⟨m1, m2, hu, hd, hmB, h2⟩
    rw [hwrap] at hB
    exact cell64_sep_ne (m := m) (by framecalc using hB : (cell64 p c0 ⋆ cell64 p _ ⋆ _) m) rfl

/-! ## 3. List-Indexed `ArrAtCap`, `ArrSlots` & Live-Steal Helpers -/

@[expose] def arrCapDom (items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) : BitVec 64 → Prop :=
  fun k => ∃ e ∈ items, e.2.2 k

@[expose] def FmpzMpolyArrAtCap (st : PoolState) (p : BitVec 64) :
    List (FmpzMpoly × Nat × (BitVec 64 → Prop)) → Mem 64 → Prop
  | [] => emp
  | (Q, al, d) :: rest =>
    WithDom (FmpzMpolyAtCap st p Q al) d ⋆ FmpzMpolyArrAtCap st (p + 40#64) rest

theorem fmpzMpolyArrAtCap_mono {st st' : PoolState} {p : BitVec 64} :
    ∀ {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {m : Mem 64}, st.Extends st' →
      FmpzMpolyArrAtCap st p items m → FmpzMpolyArrAtCap st' p items m
  | [], _, _, hm => hm
  | (_, _, _) :: _, _, hExt, hm =>
    sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt hw.1, hw.2⟩)
      (fun _ h => fmpzMpolyArrAtCap_mono hExt h) hm

theorem fmpzMpolyArrAtCap_split {st : PoolState} :
    ∀ (items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) (p : BitVec 64) (k : Nat)
      (hk : k < items.length),
      FmpzMpolyArrAtCap st p items =
        (FmpzMpolyArrAtCap st p (items.take k) ⋆
         WithDom (FmpzMpolyAtCap st (p +
               BitVec.ofNat 64 (40 * k)) (items[k]'hk).1 (items[k]'hk).2.1)
           (items[k]'hk).2.2 ⋆
         FmpzMpolyArrAtCap st (p + BitVec.ofNat 64 (40 * (k + 1))) (items.drop (k + 1)))
  | [], _, _, hk => by simp at hk
  | (_, _, _) :: _, p, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
      Nat.mul_zero, BitVec.add_zero, FmpzMpolyArrAtCap, emp_sep]
  | (Q, al, d) :: rest, p, k + 1, hk => by
    have ih := fmpzMpolyArrAtCap_split (st := st) rest (p + 40#64) k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, FmpzMpolyArrAtCap]
    rw [ih]
    have ha1 : p + 40#64 + BitVec.ofNat 64 (40 * k) = p + BitVec.ofNat 64 (40 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    have ha2 : p + 40#64 + BitVec.ofNat 64 (40 * (k + 1)) =
      p + BitVec.ofNat 64 (40 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    rw [ha1, ha2]; simp only [sep_assoc]

theorem fmpzMpolyArrAtCap_to_memDom {st : PoolState} :
    ∀ {p : BitVec 64} {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {m : Mem 64},
      FmpzMpolyArrAtCap st p items m → MemDom (arrCapDom items) m
  | _, [], m, hm => by
    have he : MemDom (fun _ => False) m := by rw [memDom_empty]; exact hm
    rw [memDom_congr (D1 := fun _ => False) (D2 :=
          arrCapDom []) (fun _ => by simp [arrCapDom])] at he
    exact he
  | p, (Q, al, d) :: rest, m, hm => by
    have h1 := sep_mono2_mp (fun _ (hw : WithDom (FmpzMpolyAtCap st p Q al) d _) => hw.2)
      (fun _ h => fmpzMpolyArrAtCap_to_memDom h) hm
    have h2 : MemDom (fun k => d k ∨ arrCapDom rest k) m := memDom_sep_merge h1
    rw [memDom_congr (D1 := fun k => d k ∨ arrCapDom rest k) (D2 := arrCapDom ((Q, al, d) :: rest))
      (fun _ => by simp [arrCapDom])] at h2
    exact h2

theorem fmpzMpolyArrAtCap_to_arrayAt_withDom {st : PoolState} :
    ∀ {p : BitVec 64} {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {m : Mem 64},
      FmpzMpolyArrAtCap st p items m →
      WithDom (FmpzMpolyArrayAt st p (items.map Prod.fst)) (arrCapDom items) m
  | _, [], m, hm => ⟨hm, fun k => by
      have he : MemDom (fun _ => False) m := by rw [memDom_empty]; exact hm
      simpa [arrCapDom] using he k⟩
  | p, (Q, al, d) :: rest, m, hm => by
    have h1 : (WithDom (FmpzMpolyAt st p Q) d ⋆
        WithDom (FmpzMpolyArrayAt st (p + 40#64) (rest.map Prod.fst)) (arrCapDom rest)) m :=
      sep_mono2_mp (fun _ (hw : WithDom (FmpzMpolyAtCap st p Q al) d _) =>
          ⟨fmpzMpolyAtCap_to_at hw.1, hw.2⟩)
        (fun _ h => fmpzMpolyArrAtCap_to_arrayAt_withDom h) hm
    rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, ⟨hA1, hd1⟩, ⟨hA2, hd2⟩⟩
    refine ⟨sep_iff.mpr ⟨m1, m2, hu, hd, hA1, hA2⟩, fun k => ?_⟩
    rw [← hu, union_eq, mem_union_iff, hd1 k, hd2 k]; simp [arrCapDom]

theorem arrCapDom_split {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {k : Nat}
    (hk : k < items.length) (addr : BitVec 64) :
    arrCapDom items addr ↔
      (items[k]'hk).2.2 addr ∨
      arrCapDom (items.take k) addr ∨ arrCapDom (items.drop (k + 1)) addr := by
  have hsp : items = items.take k ++ [items[k]'hk] ++ items.drop (k + 1) := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  constructor
  · rintro ⟨e, he, haddr⟩; rw [hsp] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (h1 | rfl) | h2
    · exact Or.inr (Or.inl ⟨e, h1, haddr⟩)
    · exact Or.inl haddr
    · exact Or.inr (Or.inr ⟨e, h2, haddr⟩)
  · rintro (h | ⟨e, he, ha⟩ | ⟨e, he, ha⟩)
    · exact ⟨items[k]'hk, List.getElem_mem hk, h⟩
    · exact ⟨e, List.mem_of_mem_take he, ha⟩
    · exact ⟨e, List.mem_of_mem_drop he, ha⟩

@[expose] def arrSlotsDom (items : List (Nat × Nat × (BitVec 64 → Prop))) : BitVec 64 → Prop :=
  fun k => ∃ e ∈ items, e.2.2 k

@[expose] def FmpzMpolyArrSlots (p : BitVec 64) :
    List (Nat × Nat × (BitVec 64 → Prop)) → Mem 64 → Prop
  | [] => emp
  | (nv, al, d) :: rest =>
    WithDom (FmpzMpolySlotCapNv p nv al) d ⋆ FmpzMpolyArrSlots (p + 40#64) rest

theorem fmpzMpolySlot_withDom_to_cap {p : BitVec 64} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (WithDom (FmpzMpolySlot p) d ⋆ R) m) :
    ∃ alloc : Nat, (WithDom (FmpzMpolySlotCap p alloc) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨alloc, hCap⟩, hdom⟩, hR⟩
  exact ⟨alloc, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hCap, hdom⟩, hR⟩⟩

theorem fmpzMpolySlotCap_withDom_to_nv {p : BitVec 64} {alloc : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpzMpolySlotCap p alloc) d ⋆ R) m) :
    ∃ nv : Nat, (WithDom (FmpzMpolySlotCapNv p nv alloc) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hCap, hdom⟩, hR⟩
  obtain ⟨nv, hNv⟩ := fmpzMpolySlotCap_to_nv hCap
  exact ⟨nv, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hNv, hdom⟩, hR⟩⟩

theorem fmpzMpolySlotsAt_withDom_to_arrSlots :
    ∀ {n : Nat} {p : BitVec 64} {dQ : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64},
      (WithDom (FmpzMpolySlotsAt p n) dQ ⋆ R) m →
      ∃ items : List (Nat × Nat × (BitVec 64 → Prop)),
        items.length = n ∧ (∀ k, dQ k ↔ arrSlotsDom items k) ∧
        (FmpzMpolyArrSlots p items ⋆ R) m
  | 0, p, dQ, R, m, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hemp, hdom⟩, hR⟩
    have hD0 : ∀ k, dQ k ↔ False := fun k => by
      have he : MemDom (fun _ => False) m1 := by rw [memDom_empty]; exact hemp
      rw [← hdom k]; exact he k
    refine ⟨[], rfl, fun k => by simp [arrSlotsDom, hD0 k],
      sep_iff.mpr ⟨m1, m2, hu, hd, hemp, hR⟩⟩
  | n + 1, p, dQ, R, m, hm => by
    unfold FmpzMpolySlotsAt at hm
    rcases sep_iff.mp hm with ⟨m12, mR, hu, hd, ⟨h12, hdom⟩, hR⟩
    rcases sep_iff.mp h12 with ⟨m1, m2, hu12, hd12, hSl, hRest⟩
    have hA : ((WithDom (FmpzMpolySlot p) (fun k => k ∈ m1) ⋆
        WithDom (FmpzMpolySlotsAt (p + 40#64) n) (fun k => k ∈ m2)) ⋆ R) m :=
      sep_iff.mpr ⟨m12, mR, hu, hd,
        sep_iff.mpr ⟨m1, m2, hu12, hd12, ⟨hSl, fun _ => Iff.rfl⟩, ⟨hRest, fun _ => Iff.rfl⟩⟩, hR⟩
    have hmSp : (WithDom (FmpzMpolySlot p) (fun k => k ∈ m1) ⋆
        (WithDom (FmpzMpolySlotsAt (p + 40#64) n) (fun k => k ∈ m2) ⋆ R)) m := by framecalc using hA
    obtain ⟨al, hm1⟩ := fmpzMpolySlot_withDom_to_cap hmSp
    obtain ⟨nv, hm2⟩ := fmpzMpolySlotCap_withDom_to_nv hm1
    obtain ⟨rest, hlen, hdomR, hm3⟩ := fmpzMpolySlotsAt_withDom_to_arrSlots
      (by framecalc using hm2 : (WithDom (FmpzMpolySlotsAt (p + 40#64) n) (fun k => k ∈ m2) ⋆ _) m)
    refine ⟨(nv, al, fun k => k ∈ m1) :: rest, by simp [hlen], fun k => ?_, ?_⟩
    · rw [← hdom k, ← hu12, union_eq, mem_union_iff, hdomR k]; simp [arrSlotsDom]
    · unfold FmpzMpolyArrSlots; framecalc using hm3

theorem fmpzMpolyArrSlots_to_slotsAt_withDom :
    ∀ {p : BitVec 64} {items : List (Nat × Nat × (BitVec 64 → Prop))} {m : Mem 64},
      FmpzMpolyArrSlots p items m →
      WithDom (FmpzMpolySlotsAt p items.length) (arrSlotsDom items) m
  | _, [], m, hm => ⟨hm, fun k => by
      have he : MemDom (fun _ => False) m := by rw [memDom_empty]; exact hm
      simpa [arrSlotsDom] using he k⟩
  | p, (nv, al, d) :: rest, m, hm => by
    have h1 : (WithDom (FmpzMpolySlot p) d ⋆
        WithDom (FmpzMpolySlotsAt (p + 40#64) rest.length) (arrSlotsDom rest)) m :=
      sep_mono2_mp (fun _ (hw : WithDom (FmpzMpolySlotCapNv p nv al) d _) =>
          ⟨fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1), hw.2⟩)
        (fun _ h => fmpzMpolyArrSlots_to_slotsAt_withDom h) hm
    rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, ⟨hS1, hd1⟩, ⟨hS2, hd2⟩⟩
    refine ⟨sep_iff.mpr ⟨m1, m2, hu, hd, hS1, hS2⟩, fun k => ?_⟩
    rw [← hu, union_eq, mem_union_iff, hd1 k, hd2 k]; simp [arrSlotsDom]

theorem fmpzMpolyArrSlots_split :
    ∀ (items : List (Nat × Nat × (BitVec 64 → Prop))) (p : BitVec 64) (k : Nat)
      (hk : k < items.length),
      FmpzMpolyArrSlots p items =
        (FmpzMpolyArrSlots p (items.take k) ⋆
         WithDom (FmpzMpolySlotCapNv (p +
               BitVec.ofNat 64 (40 * k)) (items[k]'hk).1 (items[k]'hk).2.1)
           (items[k]'hk).2.2 ⋆
         FmpzMpolyArrSlots (p + BitVec.ofNat 64 (40 * (k + 1))) (items.drop (k + 1)))
  | [], _, _, hk => by simp at hk
  | (_, _, _) :: _, p, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
      Nat.mul_zero, BitVec.add_zero, FmpzMpolyArrSlots, emp_sep]
  | (nv, al, d) :: rest, p, k + 1, hk => by
    have ih := fmpzMpolyArrSlots_split rest (p + 40#64) k (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, FmpzMpolyArrSlots]
    rw [ih]
    have ha1 : p + 40#64 + BitVec.ofNat 64 (40 * k) = p + BitVec.ofNat 64 (40 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    have ha2 : p + 40#64 + BitVec.ofNat 64 (40 * (k + 1)) =
      p + BitVec.ofNat 64 (40 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    rw [ha1, ha2]; simp only [sep_assoc]

/-- Live single-slot steal: steals `srcPtr`'s arrays into `dstPtr`, retiring `srcPtr`'s 40B header
and `dstPtr`'s old `coeffs`/`exps` into `ar'` with `ar.Conserves ar' (dDst ∨ dSrc) dDst'`. -/
theorem fmpzMpolySlotCapNv_steal_live {arena dstPtr srcPtr : BitVec 64}
    {st' : PoolState} {ar : ArenaState} {Res : FmpzMpoly}
    {nvDst alDst alSrc : Nat} {dDst dSrc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf)
    (hm : (FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyAtCap st' srcPtr Res alSrc) dSrc ⋆
      WithDom (FmpzMpolySlotCapNv dstPtr nvDst alDst) dDst ⋆ R) m) :
    ∃ (cT eT : BitVec 64) (ar' : ArenaState) (dDst' : BitVec 64 → Prop),
      let m1 := storeMem m i64 dstPtr cT
      let m2 := storeMem m1 i64 (dstPtr + 8#64) eT
      let m3 := storeMem m2 i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length)
      let m4 := storeMem m3 i64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc)
      let m5 := storeMem m4 i64 (dstPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
      loadVal m i64 srcPtr = some cT ∧
      loadVal m1 i64 (srcPtr + 8#64) = some eT ∧
      loadVal m2 i64 (srcPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) ∧
      loadVal m3 i64 (srcPtr + 24#64) = some (BitVec.ofNat 64 alSrc) ∧
      loadVal m4 i64 (srcPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) ∧
      storeOk m i64 dstPtr ∧ storeOk m1 i64 (dstPtr + 8#64) ∧
      storeOk m2 i64 (dstPtr + 16#64) ∧ storeOk m3 i64 (dstPtr + 24#64) ∧
      storeOk m4 i64 (dstPtr + 32#64) ∧
      ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' (fun k => dDst k ∨ dSrc k) dDst' ∧
      (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAtCap st' dstPtr Res alSrc) dDst' ⋆ R) m5 := by
  have hcanT : mpolyIsCanonical Res := by
    rcases sep_iff.mp (by framecalc using hm : (WithDom (FmpzMpolyAtCap st' srcPtr Res alSrc) dSrc ⋆
          _) m)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cT, eT, hsT, cTailT, eTailT, _, hu32T, hnvTLt, hlenT, halT, hltT, hetT, _, hdenT,
      hDT, hflatT⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
    (by framecalc using hm : (WithDom (FmpzMpolyAtCap st' srcPtr Res alSrc) dSrc ⋆ _) m))
  have hBufR : ∃ nR csR esR, csR.length = alDst ∧
      (WithDom (FmpzMpolyBufAt dstPtr nvDst nR csR esR) dDst ⋆
       (cell64 srcPtr cT ⋆ cell64 (srcPtr + 8#64) eT ⋆
        cell64 (srcPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (srcPtr + 24#64) (BitVec.ofNat 64 alSrc) ⋆
        cell64 (srcPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
        array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
        FlintArenaAt arena ar ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hflatT :
        (WithDom (FmpzMpolySlotCapNv dstPtr nvDst alDst) dDst ⋆
         (cell64 srcPtr cT ⋆ cell64 (srcPtr + 8#64) eT ⋆
          cell64 (srcPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
          cell64 (srcPtr + 24#64) (BitVec.ofNat 64 alSrc) ⋆
          cell64 (srcPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
          array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
          FlintArenaAt arena ar ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, hr⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbR, hdR⟩, hr⟩⟩
  obtain ⟨nR, csR, esR, _, hmBufR⟩ := hBufR
  obtain ⟨cR, eR, _, hcsRLt, _, hesRLen, hesRBytesLt, hDR, hflatAll⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufR
  have hld0 : loadVal m i64 srcPtr = some cT := loadVal_cell64 (by framecalc using hflatAll)
  obtain ⟨hs0, hm1⟩ :=
    store_cell64 (m := m) cT (by framecalc using hflatAll : (cell64 dstPtr cR ⋆ _) m)
  have hld1 : loadVal (storeMem m i64 dstPtr cT) i64 (srcPtr + 8#64) = some eT :=
    loadVal_cell64 (by framecalc using hm1)
  obtain ⟨hs1, hm2⟩ := store_cell64 (m := storeMem m i64 dstPtr cT) eT
    (by framecalc using hm1 : (cell64 (dstPtr + 8#64) eR ⋆ _) _)
  have hld2 : loadVal (storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
      i64 (srcPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) :=
    loadVal_cell64 (by framecalc using hm2)
  obtain ⟨hs2, hm3⟩ :=
    store_cell64 (m := storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
    (BitVec.ofNat 64 Res.terms.length)
    (by framecalc using hm2 : (cell64 (dstPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ _) _)
  have hld3 : loadVal (storeMem (storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
      i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (srcPtr + 24#64) = some (BitVec.ofNat 64 alSrc) :=
    loadVal_cell64 (by framecalc using hm3)
  obtain ⟨hs3, hm4⟩ := store_cell64
    (m := storeMem (storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
      i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    (BitVec.ofNat 64 alSrc)
    (by framecalc using hm3 : (cell64 (dstPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) _)
  have hld4 :
    loadVal (storeMem (storeMem (storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
      i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc))
      i64 (srcPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) :=
    loadVal_cell64 (by framecalc using hm4)
  obtain ⟨hs4, hm5⟩ := store_cell64
    (m := storeMem (storeMem (storeMem (storeMem m i64 dstPtr cT) i64 (dstPtr + 8#64) eT)
      i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc))
    (BitVec.ofNat 64 Res.nvars)
    (by framecalc using hm4 : (cell64 (dstPtr + 32#64) (BitVec.ofNat 64 nvDst) ⋆ _) _)
  let m5 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 dstPtr cT)
    i64 (dstPtr + 8#64) eT) i64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    i64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc)) i64 (dstPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
  have hTmpReg : (region srcPtr 40 ⋆
      (FlintArenaAt arena ar ⋆ array64 cR csR ⋆ array (t := i32) eR esR ⋆
       cell64 dstPtr cT ⋆ cell64 (dstPtr + 8#64) eT ⋆
       cell64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
       cell64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc) ⋆
       cell64 (dstPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
       array64 cT (hsT ++ cTailT) ⋆ array (t :=
             i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆ R)) m5 := by
    have hHdr0 : ((cell64 srcPtr cT ⋆ cell64 (srcPtr + 8#64) eT ⋆
        cell64 (srcPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (srcPtr + 24#64) (BitVec.ofNat 64 alSrc) ⋆
        cell64 (srcPtr + 32#64) (BitVec.ofNat 64 Res.nvars)) ⋆
        (FlintArenaAt arena ar ⋆ array64 cR csR ⋆ array (t := i32) eR esR ⋆
         cell64 dstPtr cT ⋆ cell64 (dstPtr + 8#64) eT ⋆
         cell64 (dstPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
         cell64 (dstPtr + 24#64) (BitVec.ofNat 64 alSrc) ⋆
         cell64 (dstPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
         array64 cT (hsT ++ cTailT) ⋆ array (t :=
               i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆ R)) m5 := by
      dsimp only [m5]; framecalc using hm5
    exact sep_mono (fun _ hh => fmpzMpolyHdr_to_region hh) hHdr0
  have hAbs0 := arena_absorb_region (by decide : 40 ≤ 2 ^ 64)
    (by framecalc using hTmpReg : (FlintArenaAt arena ar ⋆ region srcPtr 40 ⋆ _) m5)
  have hAbs1 := arena_absorb_array64 (by omega : 8 * csR.length ≤ 2 ^ 64)
    (by framecalc using hAbs0 : (FlintArenaAt arena _ ⋆ array64 cR csR ⋆ _) m5)
  have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt)
    (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) m5)
  let ar' := ((ar.retire (inRange srcPtr 40)).retire (inRange cR (8 * csR.length))).retire
    (inRange eR (4 * esR.length))
  let dDst' : BitVec 64 → Prop :=
    fun k => inRange dstPtr 40 k ∨ inRange cT (8 * alSrc) k ∨ inRange eT (4 * (alSrc * Res.nvars)) k
  have hwf' : ar'.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire hwf))
  have hExt' : ar.Extends ar' :=
    ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))
  have hCons' : ar.Conserves ar' (fun k => dDst k ∨ dSrc k) dDst' := by
    intro k; have hdT := hDT k; have hdR := hDR k
    dsimp only [ar', dDst', ArenaState.retire, ArenaState.Delta]
    simp only [Nat.sub_self, inRange_zero]; rw [hesRLen] at hdR ⊢; grind
  have hpack : (WithDom (FmpzMpolyAtCap st' dstPtr Res alSrc) dDst' ⋆
      (FlintArenaAt arena ar' ⋆ R)) m5 :=
    fmpzMpolyAtCap_withDom_pack (p := dstPtr) (cPtr := cT) (ePtr := eT)
      (hs := hsT) (cTail := cTailT) (eTail := eTailT) hcanT hu32T hnvTLt hlenT halT hltT hetT
      hdenT (fun _ => Iff.rfl) (by framecalc using hAbs2)
  refine ⟨cT, eT, ar', dDst', hld0, hld1, hld2, hld3, hld4, hs0, hs1, hs2, hs3, hs4,
    hwf', hExt', hCons', ?_⟩
  dsimp only [m5] at hpack; framecalc using hpack

/-! ## 4. Ideal-Reduction `RF` Unification, Retired-Restore & `qtmp` Region Helpers -/

theorem arena_restore_retired {arenaPtr : BitVec 64} {ar arF : ArenaState}
    {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExt : ar.clearRetired.Extends arF)
    (hCons : ar.clearRetired.Conserves arF (fun _ => False) dDead)
    (hm : (FlintArenaAt arenaPtr arF ⋆ MemDom ar.retired ⋆ R) m) :
    let arFull := arF.retire ar.retired
    arFull.Wf ∧ ar.Extends arFull ∧ ar.Conserves arFull (fun _ => False) dDead ∧
    (FlintArenaAt arenaPtr arFull ⋆ R) m := by
  refine ⟨ArenaState.Wf.retire hwfF,
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, fun _ hr => Or.inr hr⟩, ?_,
    arena_absorb_memDom hm⟩
  intro k; have hc := hCons k
  dsimp only [ArenaState.retire, ArenaState.clearRetired, ArenaState.Delta] at hc ⊢
  exact ⟨fun h => by rcases h with hd | (hrF | hr)
                     · rcases hc.mp (Or.inl hd) with hF | hF | hD
                       · exact False.elim hF
                       · exact False.elim hF
                       · exact Or.inr (Or.inr hD)
                     · rcases hc.mp (Or.inr hrF) with hF | hF | hD
                       · exact False.elim hF
                       · exact False.elim hF
                       · exact Or.inr (Or.inr hD)
                     · exact Or.inr (Or.inl hr),
         fun h => by rcases h with hF | hr | hD
                     · exact False.elim hF
                     · exact Or.inr (Or.inr hr)
                     · rcases hc.mpr (Or.inr (Or.inr hD)) with hd | hrF
                       · exact Or.inl hd
                       · exact Or.inr (Or.inl hrF)⟩

theorem arena_conserves_retire_dom {ar0 ar1 : ArenaState} {dOld dDead dNew : BitVec 64 → Prop}
    (hCons : ar0.Conserves ar1 dOld (fun k => dDead k ∨ dNew k)) :
    ar0.Conserves (ar1.retire dDead) dOld dNew := by
  intro k; have hc := hCons k
  dsimp only [ArenaState.retire, ArenaState.Delta] at hc ⊢
  exact ⟨fun h => hc.mp (by
      rcases h with hn | (hr | hd)
      · exact Or.inl (Or.inr hn)
      · exact Or.inr hr
      · exact Or.inl (Or.inl hd)),
    fun h => by
      rcases hc.mpr h with (hd | hn) | hr
      · exact Or.inr (Or.inr hd)
      · exact Or.inl hn
      · exact Or.inr (Or.inl hr)⟩

/-- Unified `(r, f)` precondition for `fmpz_mpoly_divrem_ideal_monic`: either disjoint (`r ≠ f`)
or in-place (`r = f`, `nvR = F.nvars`). -/
@[expose] def FmpzMpolyIdealRF (st : PoolState) (rPtr fPtr : BitVec 64) (F : FmpzMpoly)
    (nvR alR : Nat) (dR : BitVec 64 → Prop) : Mem 64 → Prop :=
  fun m =>
    (rPtr ≠ fPtr ∧ (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ FmpzMpolyAt st fPtr F) m) ∨
    (rPtr = fPtr ∧ nvR = F.nvars ∧ WithDom (FmpzMpolyAtCap st fPtr F alR) dR m)

@[expose] def FmpzMpolyIdealOutRF (st : PoolState) (rPtr fPtr : BitVec 64) (F Rem : FmpzMpoly)
    (alR' : Nat) (dR' : BitVec 64 → Prop) : Mem 64 → Prop :=
  fun m =>
    (rPtr ≠ fPtr ∧ (WithDom (FmpzMpolyAtCap st rPtr Rem alR') dR' ⋆ FmpzMpolyAt st fPtr F) m) ∨
    (rPtr = fPtr ∧ WithDom (FmpzMpolyAtCap st fPtr Rem alR') dR' m)

@[expose] def FmpzMpolyIdealFailRF (st : PoolState) (rPtr fPtr : BitVec 64) (F : FmpzMpoly)
    (dR' : BitVec 64 → Prop) : Mem 64 → Prop :=
  fun m =>
    (rPtr ≠ fPtr ∧ (WithDom (FmpzMpolySlot rPtr) dR' ⋆ FmpzMpolyAt st fPtr F) m) ∨
    (rPtr = fPtr ∧ WithDom (FmpzMpolySlot fPtr) dR' m)

@[expose] def optFmpzMpolyRest (st : PoolState) (rPtr fPtr : BitVec 64) (F : FmpzMpoly) :
    Mem 64 → Prop :=
  if rPtr = fPtr then emp else FmpzMpolyAt st fPtr F

theorem optFmpzMpolyRest_mono {st st' : PoolState} {rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {m : Mem 64} (hExt : st.Extends st')
    (hm : optFmpzMpolyRest st rPtr fPtr F m) : optFmpzMpolyRest st' rPtr fPtr F m := by
  unfold optFmpzMpolyRest at hm ⊢
  by_cases h : rPtr = fPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact FmpzMpolyAt.mono hExt hm

theorem fmpzMpolyIdealRF_to_slot_rest {st : PoolState} {rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {nvR alR : Nat} {dR : BitVec 64 → Prop} {m : Mem 64}
    (hm : FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR m) :
    (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ optFmpzMpolyRest st rPtr fPtr F) m := by
  rcases hm with ⟨hne, h⟩ | ⟨rfl, rfl, h⟩
  · unfold optFmpzMpolyRest; simp only [hne, ↓reduceIte]; exact h
  · unfold optFmpzMpolyRest; simp only [↓reduceIte, sep_emp]
    exact ⟨fmpzMpolyAtCap_to_slotCapNv h.1, h.2⟩

theorem fmpzMpolyIdealOutRF_of_at_rest {st : PoolState} {rPtr fPtr : BitVec 64} {F Rem : FmpzMpoly}
    {alR' : Nat} {dR' : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st rPtr Rem alR') dR' ⋆ optFmpzMpolyRest st rPtr fPtr F) m) :
    FmpzMpolyIdealOutRF st rPtr fPtr F Rem alR' dR' m := by
  unfold optFmpzMpolyRest at hm
  by_cases h : rPtr = fPtr
  · subst h; simp only [↓reduceIte, sep_emp] at hm; exact Or.inr ⟨rfl, hm⟩
  · simp only [h, ↓reduceIte] at hm; exact Or.inl ⟨h, hm⟩

theorem fmpzMpolyIdealFailRF_of_slot_rest {st : PoolState} {rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {dR' : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlot rPtr) dR' ⋆ optFmpzMpolyRest st rPtr fPtr F) m) :
    FmpzMpolyIdealFailRF st rPtr fPtr F dR' m := by
  unfold optFmpzMpolyRest at hm
  by_cases h : rPtr = fPtr
  · subst h; simp only [↓reduceIte, sep_emp] at hm; exact Or.inr ⟨rfl, hm⟩
  · simp only [h, ↓reduceIte] at hm; exact Or.inl ⟨h, hm⟩

theorem fmpzMpolyIdealRF_read_f {st : PoolState} {rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {nvR alR : Nat} {dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvF : F.nvars < 2 ^ 64)
    (hm : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ R) m) :
    mpolyIsCanonical F ∧ F.terms.length < 2 ^ 64 ∧
    loadVal m i64 (fPtr + 16#64) = some (BitVec.ofNat 64 F.terms.length) ∧
    loadVal m i64 (fPtr + 32#64) = some (BitVec.ofNat 64 F.nvars) := by
  have hAt : ∃ R', (FmpzMpolyAt st fPtr F ⋆ R') m := by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hrf, hR⟩
    rcases hrf with ⟨_, h⟩ | ⟨rfl, _, h⟩
    · have h0 : ((WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ FmpzMpolyAt st fPtr F) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, h, hR⟩
      exact ⟨WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ R, by framecalc using h0⟩
    · exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAtCap_to_at h.1, hR⟩⟩
  obtain ⟨R', hF⟩ := hAt
  obtain ⟨alF, dF, hCap⟩ := fmpzMpolyAt_to_cap_withDom hnvF hF
  have hcan : mpolyIsCanonical F := by
    rcases sep_iff.mp hCap with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨_, _, _, _, _, _, _, _, hlen, hal, hlt, _, _, _, _, hfl⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCap)
  exact ⟨hcan, by omega, loadVal_cell64 (by framecalc using hfl),
        loadVal_cell64 (by framecalc using hfl)⟩

theorem fmpzMpolyUnaryCapPre_disj_pub {st : PoolState} {r a : BitVec 64} {A : FmpzMpoly}
    {nvR alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (WithDom (FmpzMpolySlotCapNv r nvR alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
          R) m) :
    (FmpzMpolyUnaryCapPre st r a A nvR alR alA dR dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem fmpzMpolyUnaryCapPost_disj_pub {st : PoolState} {r a : BitVec 64} {A Res : FmpzMpoly}
    {alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (FmpzMpolyUnaryCapPost st r a A Res alR alA dR dA ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st r Res alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm; simp only [hne, ↓reduceIte] at hm;
  framecalc using hm

theorem fmpzMpolyUnaryCapFail_disj_pub {st : PoolState} {r a : BitVec 64} {A : FmpzMpoly}
    {alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (FmpzMpolyUnaryCapFail st r a A alR alA dR dA ⋆ R) m) :
    (WithDom (FmpzMpolySlotCap r alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm; simp only [hne, ↓reduceIte] at hm;
  framecalc using hm

theorem fmpzMpolyIdealRF_focus_set {st : PoolState} {pPtr rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {nvP alP nvR alR : Nat} {dP dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvF : F.nvars < 2 ^ 64)
    (hm : (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆
      FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ R) m) :
    ∃ (alF : Nat) (dF : BitVec 64 → Prop) (R' : Mem 64 → Prop),
      (FmpzMpolyUnaryCapPre st pPtr fPtr F nvP alP alF dP dF ⋆ R') m ∧
      (∀ (st' : PoolState) (alP' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        st.Extends st' →
        (FmpzMpolyUnaryCapPost st' pPtr fPtr F F alP' alF dP' dF ⋆ R') m' →
        (WithDom (FmpzMpolyAtCap st' pPtr F alP') dP' ⋆
         WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ optFmpzMpolyRest st' rPtr fPtr F ⋆ R) m') ∧
      (∀ (st' : PoolState) (alP' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        st.Extends st' →
        (FmpzMpolyUnaryCapFail st' pPtr fPtr F alP' alF dP' dF ⋆ R') m' →
        (WithDom (FmpzMpolySlotCap pPtr alP') dP' ⋆
         WithDom (FmpzMpolySlot rPtr) dR ⋆ optFmpzMpolyRest st' rPtr fPtr F ⋆ R) m') := by
  rcases sep_iff.mp (by framecalc using hm : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
      (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆ R)) m)
    with ⟨m1, m2, hu, hd, hrf, h2⟩
  rcases hrf with ⟨hneRF, hDisj⟩ | ⟨rfl, rfl, hSelf⟩
  · have hmFull : (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆
        FmpzMpolyAt st fPtr F ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ R) m := by
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hDisj, h2⟩; framecalc using h0
    obtain ⟨alF, dF, hmF⟩ := fmpzMpolyAt_to_cap_withDom hnvF
      (by framecalc using hmFull : (FmpzMpolyAt st fPtr F ⋆ _) m)
    have hnePF : pPtr ≠ fPtr := fmpzMpolySlotCapNv_atCap_ne (m := m) (by framecalc using hmF)
    have hPre := fmpzMpolyUnaryCapPre_disj_pub hnePF (by framecalc using hmF :
      (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆ WithDom (FmpzMpolyAtCap st fPtr F alF) dF ⋆
        _) m)
    refine ⟨alF, dF, WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ R, hPre,
      fun st' alP' dP' m' _ hPost => ?_, fun st' alP' dP' m' _ hFail => ?_⟩
    · have hPost' := fmpzMpolyUnaryCapPost_disj_pub hnePF hPost
      have hFAt := sep_mono (P' := optFmpzMpolyRest st' rPtr fPtr F)
        (fun _ hw => by unfold optFmpzMpolyRest; simp only [hneRF,
              ↓reduceIte]; exact fmpzMpolyAtCap_to_at hw.1)
        (by framecalc using hPost' : (WithDom (FmpzMpolyAtCap st' fPtr F alF) dF ⋆ _) m')
      framecalc using hFAt
    · have hFail' := fmpzMpolyUnaryCapFail_disj_pub hnePF hFail
      have hFAt := sep_mono (P' := optFmpzMpolyRest st' rPtr fPtr F)
        (fun _ hw => by unfold optFmpzMpolyRest; simp only [hneRF,
              ↓reduceIte]; exact fmpzMpolyAtCap_to_at hw.1)
        (by framecalc using hFail' : (WithDom (FmpzMpolyAtCap st' fPtr F alF) dF ⋆ _) m')
      have hRSl := sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR)
        (fun _ hw => ⟨fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1), hw.2⟩)
        (by framecalc using hFAt : (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ _) m')
      framecalc using hRSl
  · have hmFull : (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆
        WithDom (FmpzMpolyAtCap st rPtr F alR) dR ⋆ R) m := by
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hSelf, h2⟩; framecalc using h0
    have hnePF : pPtr ≠ rPtr := fmpzMpolySlotCapNv_atCap_ne hmFull
    have hPre := fmpzMpolyUnaryCapPre_disj_pub hnePF hmFull
    refine ⟨alR, dR, R, hPre, fun st' alP' dP' m' _ hPost => ?_, fun st' alP' dP' m' _ hFail => ?_⟩
    · have hPost' := fmpzMpolyUnaryCapPost_disj_pub hnePF hPost
      have hRSl := sep_mono (P' := WithDom (FmpzMpolySlotCapNv rPtr F.nvars alR) dR)
        (fun _ hw => ⟨fmpzMpolyAtCap_to_slotCapNv hw.1, hw.2⟩)
        (by framecalc using hPost' : (WithDom (FmpzMpolyAtCap st' rPtr F alR) dR ⋆ _) m')
      unfold optFmpzMpolyRest; simp only [↓reduceIte]; framecalc using hRSl
    · have hFail' := fmpzMpolyUnaryCapFail_disj_pub hnePF hFail
      have hRSl := sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR)
        (fun _ hw =>
          ⟨fmpzMpolySlotCap_to_slot
            (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv hw.1)), hw.2⟩)
        (by framecalc using hFail' : (WithDom (FmpzMpolyAtCap st' rPtr F alR) dR ⋆ _) m')
      unfold optFmpzMpolyRest; simp only [↓reduceIte]; framecalc using hRSl

/-! ## 5. Domain Algebra, Array Focusing, Shift Repack & Write-Back Helpers -/

theorem or_reord_kept_step (a b c d e : Prop) :
    (a ∨ b ∨ (c ∨ d) ∨ e) ↔ (c ∨ (a ∨ b ∨ d ∨ e)) :=
  ⟨fun h => by rcases h with h | h | (h | h) | h
               · exact Or.inr (Or.inl h)
               · exact Or.inr (Or.inr (Or.inl h))
               · exact Or.inl h
               · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
               · exact Or.inr (Or.inr (Or.inr (Or.inr h))),
   fun h => by rcases h with h | h | h | h | h
               · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
               · exact Or.inl h
               · exact Or.inr (Or.inl h)
               · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
               · exact Or.inr (Or.inr (Or.inr h))⟩

theorem or_reord_kept_steal (a b c d e f : Prop) :
    (a ∨ b ∨ (c ∨ d) ∨ (e ∨ f)) ↔ ((c ∨ e) ∨ (a ∨ b ∨ d ∨ f)) :=
  ⟨fun h => by rcases h with h | h | (h | h) | (h | h)
               · exact Or.inr (Or.inl h)
               · exact Or.inr (Or.inr (Or.inl h))
               · exact Or.inl (Or.inl h)
               · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
               · exact Or.inl (Or.inr h)
               · exact Or.inr (Or.inr (Or.inr (Or.inr h))),
   fun h => by rcases h with (h | h) | h | h | h | h
               · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
               · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
               · exact Or.inl h
               · exact Or.inr (Or.inl h)
               · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
               · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

theorem or_reord_kept_done (a b c d e : Prop) :
    (c ∨ (a ∨ b ∨ d ∨ e)) ↔ (a ∨ (b ∨ c) ∨ d ∨ e) :=
  ⟨fun h => by rcases h with h | h | h | h | h
               · exact Or.inr (Or.inl (Or.inr h))
               · exact Or.inl h
               · exact Or.inr (Or.inl (Or.inl h))
               · exact Or.inr (Or.inr (Or.inl h))
               · exact Or.inr (Or.inr (Or.inr h)),
   fun h => by rcases h with h | (h | h) | h | h
               · exact Or.inr (Or.inl h)
               · exact Or.inr (Or.inr (Or.inl h))
               · exact Or.inl h
               · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
               · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

theorem arena_conserves_add_orig {ar0 ar1 : ArenaState}
    {d0 d1 dAdd : BitVec 64 → Prop} (hCons : ar0.Conserves ar1 d0 d1) :
    ar0.Conserves ar1 (fun k => dAdd k ∨ d0 k) (fun k => dAdd k ∨ d1 k) := by
  intro k; have hc := hCons k
  exact ⟨fun h => by rcases h with (ha | h1) | hr
                     · exact Or.inl (Or.inl ha)
                     · rcases hc.mp (Or.inl h1) with h0 | hr0 | hd
                       · exact Or.inl (Or.inr h0)
                       · exact Or.inr (Or.inl hr0)
                       · exact Or.inr (Or.inr hd)
                     · rcases hc.mp (Or.inr hr) with h0 | hr0 | hd
                       · exact Or.inl (Or.inr h0)
                       · exact Or.inr (Or.inl hr0)
                       · exact Or.inr (Or.inr hd),
         fun h => by rcases h with (ha | h0) | hr0 | hd
                     · exact Or.inl (Or.inl ha)
                     · rcases hc.mpr (Or.inl h0) with h1 | hr
                       · exact Or.inl (Or.inr h1)
                       · exact Or.inr hr
                     · rcases hc.mpr (Or.inr (Or.inl hr0)) with h1 | hr
                       · exact Or.inl (Or.inr h1)
                       · exact Or.inr hr
                     · rcases hc.mpr (Or.inr (Or.inr hd)) with h1 | hr
                       · exact Or.inl (Or.inr h1)
                       · exact Or.inr hr⟩

theorem bv64_mul40_succ (p k : BitVec 64) :
    p + k * 40#64 + 40#64 = p + (k + 1#64) * 40#64 := by
  rw [BitVec.add_assoc]; congr 1
  rw [BitVec.add_mul, BitVec.one_mul]

theorem fmpzMpolyArrAtCap_append_singleton {st : PoolState} :
    ∀ {p : BitVec 64} {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
      {Q : FmpzMpoly} {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64},
      (FmpzMpolyArrAtCap st p items ⋆
       WithDom (FmpzMpolyAtCap st (p + BitVec.ofNat 64 (40 * items.length)) Q al) d ⋆ R) m →
      (FmpzMpolyArrAtCap st p (items ++ [(Q, al, d)]) ⋆ R) m
  | p, [], Q, al, d, R, m, hm => by
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append,
      FmpzMpolyArrAtCap, emp_sep, sep_emp] at hm ⊢
    exact hm
  | p, (Q0, al0, d0) :: rest, Q, al, d, R, m, hm => by
    simp only [List.cons_append, FmpzMpolyArrAtCap] at hm ⊢
    have hptr : p + BitVec.ofNat 64 (40 * (rest.length + 1)) =
        p + 40#64 + BitVec.ofNat 64 (40 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
    simp only [List.length_cons] at hm
    rw [hptr] at hm
    have h1 := fmpzMpolyArrAtCap_append_singleton (m := m) (p := p + 40#64) (items := rest)
      (Q := Q) (al := al) (d := d) (R := WithDom (FmpzMpolyAtCap st p Q0 al0) d0 ⋆ R)
      (by framecalc using hm)
    framecalc using h1

theorem arrCapDom_append_singleton
    (items : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
    (e : FmpzMpoly × Nat × (BitVec 64 → Prop)) (k : BitVec 64) :
    arrCapDom (items ++ [e]) k ↔ arrCapDom items k ∨ e.2.2 k := by
  simp [arrCapDom, or_comm]

theorem arrCapDom_cons
    (e : FmpzMpoly × Nat × (BitVec 64 → Prop))
    (rest : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) (k : BitVec 64) :
    arrCapDom (e :: rest) k ↔ e.2.2 k ∨ arrCapDom rest k := by
  simp [arrCapDom]

theorem arrSlotsDom_cons
    (e : Nat × Nat × (BitVec 64 → Prop))
    (rest : List (Nat × Nat × (BitVec 64 → Prop))) (k : BitVec 64) :
    arrSlotsDom (e :: rest) k ↔ e.2.2 k ∨ arrSlotsDom rest k := by
  simp [arrSlotsDom]

theorem optQSlots_unpack {qPtr : BitVec 64} {n : Nat} {dQ : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (optFmpzMpolySlotsAt qPtr n) dQ ⋆ R) m) :
    ∃ items : List (Nat × Nat × (BitVec 64 → Prop)),
      (qPtr = 0#64 → items = []) ∧ (qPtr ≠ 0#64 → items.length = n) ∧
      (∀ k, dQ k ↔ arrSlotsDom items k) ∧
      (FmpzMpolyArrSlots qPtr items ⋆ R) m := by
  unfold optFmpzMpolySlotsAt at hm
  by_cases hq : qPtr = 0#64
  · simp only [hq, ↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hemp, hdom⟩, hR⟩
    have hD0 : ∀ k, dQ k ↔ False := fun k => by
      have he : MemDom (fun _ => False) m1 := by rw [memDom_empty]; exact hemp
      rw [← hdom k]; exact he k
    exact ⟨[], fun _ => rfl, fun h => absurd hq h, fun k => by simp [arrSlotsDom, hD0 k],
      sep_iff.mpr ⟨m1, m2, hu, hd, hemp, hR⟩⟩
  · simp only [hq, ↓reduceIte] at hm
    obtain ⟨items, hlen, hdom, hmA⟩ := fmpzMpolySlotsAt_withDom_to_arrSlots hm
    exact ⟨items, fun h => absurd h hq, fun _ => hlen, hdom, hmA⟩

theorem optQArr_pack {st : PoolState} {qPtr : BitVec 64} {Qs : List FmpzMpoly}
    {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : qPtr = 0#64 → items = [])
    (h1 : qPtr ≠ 0#64 → items.map Prod.fst = Qs)
    (hm : (FmpzMpolyArrAtCap st qPtr items ⋆ R) m) :
    (WithDom (optFmpzMpolyArrayAt st qPtr Qs) (arrCapDom items) ⋆ R) m := by
  unfold optFmpzMpolyArrayAt
  by_cases hq : qPtr = 0#64
  · simp only [hq, ↓reduceIte]
    have hi := h0 hq; subst hi
    exact sep_mono (P' := WithDom emp (arrCapDom [])) (fun m0 he => ⟨he, fun k => by
      have h : MemDom (fun _ => False) m0 := by rw [memDom_empty]; exact he
      simpa [arrCapDom] using h k⟩) hm
  · simp only [hq, ↓reduceIte]
    have hm1 :=
      sep_mono (P' := WithDom (FmpzMpolyArrayAt st qPtr (items.map Prod.fst)) (arrCapDom items))
      (fun _ h => fmpzMpolyArrAtCap_to_arrayAt_withDom h) hm
    rwa [h1 hq] at hm1

theorem optQSlots_pack {qPtr : BitVec 64} {n : Nat}
    {items : List (Nat × Nat × (BitVec 64 → Prop))} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : qPtr = 0#64 → items = [])
    (h1 : qPtr ≠ 0#64 → items.length = n)
    (hm : (FmpzMpolyArrSlots qPtr items ⋆ R) m) :
    (WithDom (optFmpzMpolySlotsAt qPtr n) (arrSlotsDom items) ⋆ R) m := by
  unfold optFmpzMpolySlotsAt
  by_cases hq : qPtr = 0#64
  · simp only [hq, ↓reduceIte]
    have hi := h0 hq; subst hi
    exact sep_mono (P' := WithDom emp (arrSlotsDom [])) (fun m0 he => ⟨he, fun k => by
      have h : MemDom (fun _ => False) m0 := by rw [memDom_empty]; exact he
      simpa [arrSlotsDom] using h k⟩) hm
  · simp only [hq, ↓reduceIte]
    have hm1 := sep_mono (P' := WithDom (FmpzMpolySlotsAt qPtr items.length) (arrSlotsDom items))
      (fun _ h => fmpzMpolyArrSlots_to_slotsAt_withDom h) hm
    rwa [h1 hq] at hm1

theorem fmpzMpolyArrayAt_focus_k {st : PoolState} {gensPtr k : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k.toNat < Gs.length)
    (hm : (FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (FmpzMpolyAt st (gensPtr + k * 40#64) (Gs[k.toNat]'hk) ⋆ R') m ∧
      (∀ (st' : PoolState) (m' : Mem 64), st.Extends st' →
        (FmpzMpolyAt st' (gensPtr + k * 40#64) (Gs[k.toNat]'hk) ⋆ R') m' →
        (FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m') := by
  have hsp := fmpzMpolyArrayAt_split (st := st) Gs gensPtr k.toNat hk
  rw [hsp] at hm
  have hptr : gensPtr + BitVec.ofNat 64 (40 * k.toNat) = gensPtr + k * 40#64 :=
    (bv64_ptr_add_mul40 gensPtr k).symm
  rw [hptr] at hm
  refine ⟨FmpzMpolyArrayAt st gensPtr (Gs.take k.toNat) ⋆
      FmpzMpolyArrayAt st (gensPtr + BitVec.ofNat 64 (40 * (k.toNat + 1))) (Gs.drop (k.toNat + 1)) ⋆
        R,
    by framecalc using hm, fun st' m' hExt hm' => ?_⟩
  have h1 := sep_mono (P' := FmpzMpolyArrayAt st' gensPtr (Gs.take k.toNat))
    (fun _ h => fmpzMpolyArrayAt_mono hExt h)
    (by framecalc using hm' : (FmpzMpolyArrayAt st gensPtr (Gs.take k.toNat) ⋆ _) m')
  have h2 :=
    sep_mono (P' :=
          FmpzMpolyArrayAt st' (gensPtr +
                BitVec.ofNat 64 (40 * (k.toNat + 1))) (Gs.drop (k.toNat + 1)))
    (fun _ h => fmpzMpolyArrayAt_mono hExt h)
    (by framecalc using h1 :
      (FmpzMpolyArrayAt st (gensPtr +
            BitVec.ofNat 64 (40 * (k.toNat + 1))) (Gs.drop (k.toNat + 1)) ⋆ _) m')
  have hsp' := fmpzMpolyArrayAt_split (st := st') Gs gensPtr k.toNat hk
  rw [hsp', hptr]; framecalc using h2

theorem fmpzMpolyArrAtCap_focus_k {st : PoolState} {p k : BitVec 64}
    {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k.toNat < items.length)
    (hm : (FmpzMpolyArrAtCap st p items ⋆ R) m) :
    let e := items[k.toNat]'hk
    ∃ R' : Mem 64 → Prop,
      (WithDom (FmpzMpolyAtCap st (p + k * 40#64) e.1 e.2.1) e.2.2 ⋆ R') m ∧
      (∀ (Q' : FmpzMpoly) (al' : Nat) (d' : BitVec 64 → Prop) (m' : Mem 64),
        (WithDom (FmpzMpolyAtCap st (p + k * 40#64) Q' al') d' ⋆ R') m' →
        (FmpzMpolyArrAtCap st p (items.set k.toNat (Q', al', d')) ⋆ R) m') := by
  have hsp := fmpzMpolyArrAtCap_split (st := st) items p k.toNat hk
  rw [hsp] at hm
  have hptr : p + BitVec.ofNat 64 (40 * k.toNat) = p + k * 40#64 :=
    (bv64_ptr_add_mul40 p k).symm
  rw [hptr] at hm
  refine ⟨FmpzMpolyArrAtCap st p (items.take k.toNat) ⋆
      FmpzMpolyArrAtCap st (p + BitVec.ofNat 64 (40 * (k.toNat + 1))) (items.drop (k.toNat + 1)) ⋆
        R,
    by framecalc using hm, fun Q' al' d' m' hm' => ?_⟩
  have hlen' : k.toNat < (items.set k.toNat (Q', al', d')).length := by simp [hk]
  have hsp' := fmpzMpolyArrAtCap_split (st := st) (items.set k.toNat (Q', al', d')) p k.toNat hlen'
  have htk : (items.set k.toNat (Q', al', d')).take k.toNat = items.take k.toNat :=
    list_take_set_of_le (Nat.le_refl _)
  have hdr : (items.set k.toNat (Q', al', d')).drop (k.toNat + 1) = items.drop (k.toNat + 1) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_set_ne (by omega : k.toNat ≠ k.toNat + 1 + j)]
  rw [hsp', htk, hdr, hptr]; simp only [List.getElem_set_self]
  framecalc using hm'

theorem arrCapDom_set_iff {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {k : Nat} (hk : k < items.length) (e' : FmpzMpoly × Nat × (BitVec 64 → Prop))
    (addr : BitVec 64) :
    arrCapDom (items.set k e') addr ↔
      e'.2.2 addr ∨ arrCapDom (items.take k) addr ∨ arrCapDom (items.drop (k + 1)) addr := by
  have hlen' : k < (items.set k e').length := by simp [hk]
  have hsp := arrCapDom_split hlen' addr
  have htk : (items.set k e').take k = items.take k := list_take_set_of_le (Nat.le_refl _)
  have hdr : (items.set k e').drop (k + 1) = items.drop (k + 1) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_set_ne (by omega : k ≠ k + 1 + j)]
  rw [hsp, htk, hdr]; simp only [List.getElem_set_self]

/-- Initialize one 40-byte header at `p` from `region p 40` to empty `mpolyZero nv`
(`alloc = 0`). -/
theorem region40_init_empty_mpoly {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hnvLt : nv < 2 ^ 64) (hm : (region p 40 ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    ∀ st : PoolState,
      (WithDom (FmpzMpolyAtCap st p (mpolyZero nv) 0) (inRange p 40) ⋆ R) m5 := by
  obtain ⟨w0, w1, w2, w3, w4, h5⟩ := region_to_fmpzMpolyHdr_sep hm
  obtain ⟨hs0, hm1⟩ := store_cell64 (m := m) 0#64 (by framecalc using h5 : (cell64 p w0 ⋆ _) m)
  obtain ⟨hs1, hm2⟩ := store_cell64 (m := storeMem m i64 p 0#64) 0#64
    (by framecalc using hm1 : (cell64 (p + 8#64) w1 ⋆ _) _)
  obtain ⟨hs2, hm3⟩ := store_cell64 (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
    0#64 (by framecalc using hm2 : (cell64 (p + 16#64) w2 ⋆ _) _)
  obtain ⟨hs3, hm4⟩ := store_cell64
    (m := storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    0#64 (by framecalc using hm3 : (cell64 (p + 24#64) w3 ⋆ _) _)
  obtain ⟨hs4, hm5⟩ := store_cell64
    (m := storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
      i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64)
    (BitVec.ofNat 64 nv) (by framecalc using hm4 : (cell64 (p + 32#64) w4 ⋆ _) _)
  refine ⟨hs0, hs1, hs2, hs3, hs4, fun st => ?_⟩
  have hpack := fmpzMpolyAtCap_withDom_pack (st := st) (p := p) (cPtr := 0#64) (ePtr := 0#64)
    (P := mpolyZero nv) (alloc := 0) (hs := []) (cTail := []) (eTail := [])
    (D := inRange p 40) (m := storeMem (storeMem (storeMem (storeMem (storeMem m i64 p 0#64)
      i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) i64 (p +
        32#64) (BitVec.ofNat 64 nv))
    (mpolyZero_isCanonical nv) (fun _ h => by cases h) hnvLt rfl rfl
    (by decide) (by simp) trivial
    (fun k => by simp [inRange_zero])
    (by simp only [mpolyZero, List.length_nil, mpolyEncodeExps, List.flatMap_nil, List.nil_append,
        array64_nil, sep_emp]; rw [array_nil (t := i32)]; framecalc using hm5)
  framecalc using hpack

theorem fmpzMpolyIdealRF_nvars_mul4_lt {st : PoolState} {rPtr fPtr : BitVec 64}
    {F : FmpzMpoly} {nvR alR : Nat} {dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvF : F.nvars < 2 ^ 64) (hne : F.terms ≠ [])
    (hm : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ R) m) :
    4 * F.nvars < 2 ^ 64 := by
  have hAt : ∃ R', (FmpzMpolyAt st fPtr F ⋆ R') m := by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hrf, hR⟩
    rcases hrf with ⟨_, h⟩ | ⟨rfl, _, h⟩
    · have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, h, hR⟩
      exact ⟨WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ R, by framecalc using h0⟩
    · exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAtCap_to_at h.1, hR⟩⟩
  obtain ⟨R', hF⟩ := hAt
  obtain ⟨alF, dF, hCap⟩ := fmpzMpolyAt_to_cap_withDom hnvF hF
  obtain ⟨_, _, _, _, _, _, _, _, hlen, hal, _, _, hbytes, _, _, _⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCap)
  have hpos : 0 < F.terms.length := list_length_pos_of_ne_nil hne
  have halPos : 1 ≤ alF := by omega
  have hle : F.nvars ≤ alF * F.nvars := by
    calc F.nvars = 1 * F.nvars := (Nat.one_mul _).symm
      _ ≤ alF * F.nvars := Nat.mul_le_mul_right _ halPos
  omega

theorem array32_lead_row_focus {ePtr : BitVec 64} {P : FmpzMpoly}
    {t0 : MpolyTerm} {tRest : List MpolyTerm} {eTail : List (BitVec 32)}
    (hcan : mpolyIsCanonical P) (hu32 : mpolyExpsU32 P.terms) (hH : P.terms = t0 :: tRest) :
    let es := mpolyEncodeExps P.terms ++ eTail
    es.length ≥ P.nvars ∧
    array (t := i32) ePtr es =
      (array (t := i32) ePtr (t0.exp.map (BitVec.ofNat 32)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars)) (es.drop P.nvars)) ∧
    (t0.exp.map (BitVec.ofNat 32)).length = P.nvars ∧
    (t0.exp.map (BitVec.ofNat 32)).map BitVec.toNat = t0.exp := by
  have ht0Mem : t0 ∈ P.terms := by rw [hH]; exact List.mem_cons_self ..
  have ht0Len : t0.exp.length = P.nvars := (hcan.1 t0 ht0Mem).2
  have hEnc : mpolyEncodeExps P.terms = t0.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps tRest := by
    rw [hH]; simp [mpolyEncodeExps]
  have hlenPref : (t0.exp.map (BitVec.ofNat 32)).length = P.nvars := by simp [ht0Len]
  have hsp := array32_slice_focus (a := ePtr) (xs := mpolyEncodeExps P.terms ++ eTail)
    (off := 0) (len := P.nvars)
    (by rw [List.length_append, hEnc, List.length_append, hlenPref]; omega)
  simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero] at hsp
  rw [array_nil (t := i32), emp_sep] at hsp
  have htk : (mpolyEncodeExps P.terms ++ eTail).take P.nvars = t0.exp.map (BitVec.ofNat 32) := by
    rw [hEnc, List.append_assoc, List.take_left' hlenPref]
  rw [htk] at hsp
  refine ⟨by rw [List.length_append, hEnc, List.length_append, hlenPref]; omega, hsp, hlenPref, ?_⟩
  exact bv32_map_ofNat_toNat (hu32 t0 ht0Mem)

theorem fmpzMpoly_shift_exp_repack {ePtr : BitVec 64} {nv i n al : Nat}
    {eArr : List (BitVec 32)} {p0 : MpolyTerm} {pRest : List MpolyTerm} {eTail : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnvPos : 0 < nv) (hiGe : 1 ≤ i) (hiLt : i < n) (hnLe : n ≤ al)
    (heLen : eArr.length = al * nv)
    (hpRestLen : pRest.length + 1 = n)
    (hlenE : ∀ t ∈ p0 :: pRest, t.exp.length = nv)
    (hpref : eArr.take ((i - 1) * nv) = (mpolyEncodeExps pRest).take ((i - 1) * nv))
    (hdrop : eArr.drop (i * nv) = (mpolyEncodeExps (p0 :: pRest) ++ eTail).drop (i * nv))
    (hm : (array (t := i32) ePtr (eArr.take ((i - 1) * nv)) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv)))
        ((eArr.drop (i * nv)).take nv) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv + nv)))
        ((eArr.drop ((i - 1) * nv + nv)).take (i * nv - ((i - 1) * nv + nv))) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (i * nv)))
        ((eArr.drop (i * nv)).take nv) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (i * nv + nv)))
        (eArr.drop (i * nv + nv)) ⋆ R) m) :
    ∃ eArr' : List (BitVec 32),
      eArr'.length = al * nv ∧
      eArr'.take (i * nv) = (mpolyEncodeExps pRest).take (i * nv) ∧
      eArr'.drop ((i + 1) * nv) = (mpolyEncodeExps (p0 :: pRest) ++ eTail).drop ((i + 1) * nv) ∧
      (array (t := i32) ePtr eArr' ⋆ R) m := by
  have hsum1 : (i - 1) * nv + nv = i * nv := by
    calc (i - 1) * nv + nv = (i - 1 + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
      _ = i * nv := by congr 1; omega
  have hsum2 : i * nv + nv = (i + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hb2 : (i + 1) * nv ≤ al * nv := Nat.mul_le_mul_right nv (by omega)
  have hrowLen : ((eArr.drop (i * nv)).take nv).length = nv :=
    List.length_take_of_le (by rw [List.length_drop, heLen]; omega)
  have hmidNil : (eArr.drop ((i - 1) * nv + nv)).take (i * nv - ((i - 1) * nv + nv)) = [] := by
    rw [hsum1, Nat.sub_self]; rfl
  let row := (eArr.drop (i * nv)).take nv
  let eArr' := eArr.take ((i - 1) * nv) ++ row ++ eArr.drop (i * nv)
  have hrep := array32_slice_repack (a := ePtr) (xs := eArr) (ys := row)
    (off := (i - 1) * nv) (len := nv) (by rw [heLen]; omega) hrowLen
  have hArr1 : (array (t := i32) ePtr (eArr.take ((i - 1) * nv)) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv))) row ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv + nv)))
        (eArr.drop ((i - 1) * nv + nv)) ⋆ R) m := by
    rw [hmidNil, array_nil (t := i32)] at hm
    have hm' : (array (t := i32) ePtr (eArr.take ((i - 1) * nv)) ⋆
        array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv))) row ⋆
        array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (i * nv))) row ⋆
        array (t :=
              i32) (ePtr + BitVec.ofNat 64 (4 * (i * nv + nv))) (eArr.drop (i * nv + nv)) ⋆ R) m :=
                by
      framecalc using hm
    have hsp := array32_slice_focus (a := ePtr + BitVec.ofNat 64 (4 * (i * nv)))
      (xs := eArr.drop (i * nv)) (off := 0) (len := nv)
      (by rw [List.length_drop, heLen]; omega)
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_drop] at hsp
    rw [array_nil (t := i32), emp_sep] at hsp
    have hptr : ePtr + BitVec.ofNat 64 (4 * (i * nv)) + BitVec.ofNat 64 (4 * nv) =
        ePtr + BitVec.ofNat 64 (4 * (i * nv + nv)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add]
    rw [hptr] at hsp
    have hJoin : (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (i * nv))) (eArr.drop (i * nv)) ⋆
        (array (t := i32) ePtr (eArr.take ((i - 1) * nv)) ⋆
         array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv))) row ⋆ R)) m := by
      rw [hsp]; framecalc using hm'
    rw [hsum1]; framecalc using hJoin
  have hArr2 : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv))) row ⋆
      (array (t := i32) ePtr (eArr.take ((i - 1) * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * ((i - 1) * nv + nv)))
         (eArr.drop ((i - 1) * nv + nv)))) ⋆ R) m := by framecalc using hArr1
  rw [hrep] at hArr2
  have hrowEq : row = ((mpolyEncodeExps pRest).drop ((i - 1) * nv)).take nv := by
    dsimp only [row]; rw [hdrop]
    have hEnc0 : mpolyEncodeExps (p0 :: pRest) =
        p0.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps pRest := by simp [mpolyEncodeExps]
    have hp0Len : (p0.exp.map (BitVec.ofNat 32)).length = nv := by
      simp [hlenE p0 (List.mem_cons_self ..)]
    rw [hEnc0, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by rw [hp0Len, ← hsum1]; omega), List.nil_append]
    have hsub : i * nv - (p0.exp.map (BitVec.ofNat 32)).length = (i - 1) * nv := by
      rw [hp0Len, ← hsum1]; omega
    rw [hsub]
    have hlenR : (mpolyEncodeExps pRest).length = pRest.length * nv :=
      mpolyEncodeExps_length (fun t ht => hlenE t (List.mem_cons_of_mem p0 ht))
    rw [List.drop_append_of_le_length (by rw [hlenR]; exact Nat.mul_le_mul_right nv (by omega))]
    have hleR : (i - 1) * nv + nv ≤ pRest.length * nv := by
      rw [hsum1]; exact Nat.mul_le_mul_right nv (by omega)
    rw [List.take_append_of_le_length (by rw [List.length_drop, hlenR]; omega)]
  refine ⟨eArr', ?_, ?_, ?_, by dsimp only [eArr']; rw [← hsum1]; exact hArr2⟩
  · dsimp only [eArr']
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega), hrowLen,
      List.length_drop, heLen, hsum1]; omega
  · dsimp only [eArr']
    have h1 : (eArr.take ((i - 1) * nv) ++ row).length = i * nv := by
      rw [List.length_append, List.length_take_of_le (by omega), hrowLen, hsum1]
    rw [List.take_left' h1, hpref, hrowEq, ← hsum1, ← List.take_add]
  · dsimp only [eArr']
    have h1 : (eArr.take ((i - 1) * nv) ++ row).length = i * nv := by
      rw [List.length_append, List.length_take_of_le (by omega), hrowLen, hsum1]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [h1, ← hsum2]; omega), List.nil_append,
      h1, List.drop_drop]
    have h2 : i * nv + ((i + 1) * nv - i * nv) = (i + 1) * nv := by rw [← hsum2]; omega
    rw [h2]; have hd := congrArg (List.drop nv) hdrop
    simp only [List.drop_drop, hsum2] at hd; exact hd

theorem fmpzMpoly_shift_tail_repack {st : PoolState} {pPtr cP eP : BitVec 64}
    {P : FmpzMpoly} {p0 : MpolyTerm} {pRest : List MpolyTerm} {alP : Nat}
    {hsP cTailP cArr : List (BitVec 64)} {eArr : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hcanP : mpolyIsCanonical P) (hu32P : mpolyExpsU32 P.terms) (hnvLt : P.nvars < 2 ^ 64)
    (hP : P.terms = p0 :: pRest) (hlenP : hsP.length = P.terms.length)
    (halP : hsP.length + cTailP.length = alP) (hltP : alP < 2 ^ 56)
    (hdenP : BigIntListDenotes st hsP (P.terms.map (·.coeff)))
    (hcLen : cArr.length = alP) (heLen : eArr.length = alP * P.nvars)
    (hcPref : cArr.take pRest.length = hsP.drop 1)
    (hePref : eArr.take (pRest.length * P.nvars) = mpolyEncodeExps pRest)
    (hDP : ∀ k,
      dP k ↔ inRange pPtr 40 k ∨ inRange cP (8 * alP) k ∨ inRange eP (4 * (alP * P.nvars)) k)
    (hm : (cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 pRest.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alP) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP cArr ⋆ array (t := i32) eP eArr ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st pPtr ⟨P.nvars, pRest⟩ alP) dP ⋆ R) m := by
  have hcan' : mpolyIsCanonical ⟨P.nvars, pRest⟩ :=
    ⟨fun t ht => hcanP.1 t (by rw [hP]; exact List.mem_cons_of_mem p0 ht),
     mpolyTermsSorted_tail (hP ▸ hcanP.2)⟩
  have hu32' : mpolyExpsU32 pRest :=
    fun t ht => hu32P t (by rw [hP]; exact List.mem_cons_of_mem p0 ht)
  have hden' : BigIntListDenotes st (hsP.drop 1) (pRest.map (·.coeff)) := by
    cases hhs : hsP with
    | nil => simp [hhs, hP] at hlenP
    | cons h0 hRest =>
      rw [hhs, hP, List.map_cons] at hdenP; simpa using hdenP.2
  have hcEq : cArr = hsP.drop 1 ++ cArr.drop pRest.length := by
    rw [← hcPref, List.take_append_drop]
  have heEq : eArr = mpolyEncodeExps pRest ++ eArr.drop (pRest.length * P.nvars) := by
    rw [← hePref, List.take_append_drop]
  rw [hcEq, heEq] at hm
  have hlenP' : hsP.length = pRest.length + 1 := by rw [hlenP, hP, List.length_cons]
  exact fmpzMpolyAtCap_withDom_pack (p := pPtr) (cPtr := cP) (ePtr := eP)
    (P := ⟨P.nvars, pRest⟩) (alloc := alP) (hs := hsP.drop 1)
    (cTail := cArr.drop pRest.length) (eTail := eArr.drop (pRest.length * P.nvars))
    (D := dP) hcan' hu32' hnvLt (by simp [hlenP'])
    (by simp [hlenP', hcLen]; omega) hltP
    (by rw [List.length_drop, heLen, List.length_drop, hcLen, ← Nat.sub_mul])
    hden' hDP hm

theorem optExpArrayAt_to_memDom_ideal {qexp : BitVec 64} {nv : Nat}
    {ws : List (BitVec 32)} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hd : ∀ k, d k ↔ if nv = 0 then False else inRange qexp (4 * nv) k)
    (hlen : ws.length = nv) (hbytes : 4 * nv ≤ 2 ^ 64)
    (hm : (optExpArrayAt qexp nv ws ⋆ R) m) :
    (MemDom d ⋆ R) m := by
  unfold optExpArrayAt at hm
  by_cases h0 : nv = 0
  · simp only [h0, ↓reduceIte] at hm
    have hD : ∀ k, d k ↔ False := fun k => by rw [hd k]; simp [h0]
    have h1 : (MemDom (fun _ => False) ⋆ R) m := by rw [memDom_empty]; exact hm
    rw [memDom_congr (D1 := fun _ => False) (D2 := d) (fun k => (hD k).symm)] at h1
    exact h1
  · simp only [h0, ↓reduceIte] at hm
    have hD : ∀ k, d k ↔ inRange qexp (4 * nv) k := fun k => by rw [hd k]; simp [h0]
    have h1 : (region qexp (4 * ws.length) ⋆ R) m :=
      sep_mono (P' := region qexp (4 * ws.length))
        (fun _ ha => array_bits_to_region (b := 4) (by rw [hlen]; exact hbytes) ha) hm
    rw [hlen, region_eq_memDom hbytes] at h1
    rw [memDom_congr (D1 := inRange qexp (4 * nv)) (D2 := d) (fun k => (hD k).symm)] at h1
    exact h1

/-- Unified write-back state after writing `r` (either `kept = 0#64` in mark/release frame,
or `kept = 1#64` with retired temps already absorbed into `arCur`). -/
@[expose] def IdealWbState (arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr :
      BitVec 64)
    (_st stO : PoolState) (ar : ArenaState) (F Rem : FmpzMpoly) (Qs : List FmpzMpoly)
    (dQOrig dR : BitVec 64 → Prop) (R : Mem 64 → Prop) (Gs : List FmpzMpoly)
    (dQexp : BitVec 64 → Prop) (kept : BitVec 64) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (arCur : ArenaState) (alR' : Nat) (dR' : BitVec 64 → Prop)
    (qDone : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
    (qTodo : List (Nat × Nat × (BitVec 64 → Prop))),
    arCur.Wf ∧ qDone.length = k ∧
    (qPtr = 0#64 → qDone = [] ∧ qTodo = []) ∧
    (qPtr ≠ 0#64 → qDone.length + qTodo.length = Gs.length ∧ qDone.map Prod.fst = Qs.take k) ∧
    ((kept = 0#64 ∧
      ∃ (alP alRem alProd : Nat) (dP dRem dProd : BitVec 64 → Prop)
        (qTmpAll : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) (qexpWs : List (BitVec 32)),
        (qtmp = 0#64 → qTmpAll = []) ∧
        (qtmp ≠ 0#64 → qTmpAll.map Prod.fst = Qs) ∧
        qexpWs.length = F.nvars ∧
        ar.clearRetired.Extends arCur ∧
        (∀ x, dR' x ↔ dR x) ∧
        (∀ x, dQOrig x ↔ arrCapDom qDone x ∨ arrSlotsDom qTodo x) ∧
        ar.clearRetired.Conserves arCur (fun _ => False)
          (fun x => arrCapDom qTmpAll x ∨ dQexp x ∨ dProd x ∨ dRem x ∨ dP x) ∧
        (FlintArenaAt arena arCur ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stO ⋆
         WithDom (FmpzMpolyAtCap stO rPtr Rem alR') dR' ⋆
         optFmpzMpolyRest stO rPtr fPtr F ⋆ FmpzMpolyArrayAt stO gensPtr Gs ⋆
         FmpzMpolyArrAtCap stO qPtr qDone ⋆
         FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * k)) qTodo ⋆
         WithDom (FmpzMpolyAtCap stO pPtr (mpolyZero F.nvars) alP) dP ⋆
         WithDom (FmpzMpolyAtCap stO remPtr Rem alRem) dRem ⋆
         WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
         optExpArrayAt qexp F.nvars qexpWs ⋆
         FmpzMpolyArrAtCap stO qtmp qTmpAll ⋆ R) m) ∨
     (kept = 1#64 ∧
      ∃ (qTmpTodo : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
        (qtmp = 0#64 → qTmpTodo = []) ∧
        (qtmp ≠ 0#64 → qTmpTodo.map Prod.fst = Qs.drop k) ∧
        ar.Extends arCur ∧
        ar.Conserves arCur (fun x => dQOrig x ∨ dR x)
          (fun x => dR' x ∨ arrCapDom qDone x ∨ arrSlotsDom qTodo x ∨ arrCapDom qTmpTodo x) ∧
        (FlintArenaAt arena arCur ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stO ⋆
         WithDom (FmpzMpolyAtCap stO rPtr Rem alR') dR' ⋆
         optFmpzMpolyRest stO rPtr fPtr F ⋆ FmpzMpolyArrayAt stO gensPtr Gs ⋆
         FmpzMpolyArrAtCap stO qPtr qDone ⋆
         FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * k)) qTodo ⋆
         FmpzMpolyArrAtCap stO (qtmp + BitVec.ofNat 64 (40 * k)) qTmpTodo ⋆ R) m))

theorem arena_conserves_congr {ar0 ar1 : ArenaState} {d1 d2 d1' d2' : BitVec 64 → Prop}
    (h1 : ∀ k, d1 k ↔ d2 k) (h2 : ∀ k, d1' k ↔ d2' k) (hC : ar0.Conserves ar1 d1 d1') :
    ar0.Conserves ar1 d2 d2' := fun k => by rw [← h1 k, ← h2 k]; exact hC k

theorem arena_conserves_update_any {ar0 ar1 ar2 : ArenaState}
    {d0 dOld dNew dRest : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 d0 (fun k => dOld k ∨ dRest k))
    (hC12 : ar1.Conserves ar2 dOld dNew) :
    ar0.Conserves ar2 d0 (fun k => dNew k ∨ dRest k) := by
  intro k; have h1 := hC01 k; have h2 := hC12 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k
  grind

theorem fmpzMpolyIdealRF_focus_set_ar {arena : BitVec 64} {ar : ArenaState}
    {st : PoolState} {pPtr rPtr fPtr : BitVec 64} {F : FmpzMpoly}
    {nvP alP nvR alR : Nat} {dP dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvF : F.nvars < 2 ^ 64)
    (hm : (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆
      FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ R) m) :
    ∃ (alF : Nat) (dF : BitVec 64 → Prop) (R' : Mem 64 → Prop),
      (FlintArenaAt arena ar ⋆ FmpzMpolyUnaryCapPre st pPtr fPtr F nvP alP alF dP dF ⋆ R') m ∧
      (∀ (ar' : ArenaState) (st' : PoolState) (alP' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        st.Extends st' →
        (FlintArenaAt arena ar' ⋆ FmpzMpolyUnaryCapPost st' pPtr fPtr F F alP' alF dP' dF ⋆ R') m' →
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAtCap st' pPtr F alP') dP' ⋆
         WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ optFmpzMpolyRest st' rPtr fPtr F ⋆ R) m') ∧
      (∀ (ar' : ArenaState) (st' : PoolState) (alP' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        st.Extends st' →
        (FlintArenaAt arena ar' ⋆ FmpzMpolyUnaryCapFail st' pPtr fPtr F alP' alF dP' dF ⋆ R') m' →
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolySlotCap pPtr alP') dP' ⋆
         WithDom (FmpzMpolySlot rPtr) dR ⋆ optFmpzMpolyRest st' rPtr fPtr F ⋆ R) m') := by
  rcases sep_iff.mp (by framecalc using hm :
      (FlintArenaAt arena ar ⋆ (WithDom (FmpzMpolySlotCapNv pPtr nvP alP) dP ⋆
        FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ R)) m)
    with ⟨ma, mb, hu, hd, hAr, hRest⟩
  obtain ⟨alF, dF, R', hPre, hPost, hFail⟩ := fmpzMpolyIdealRF_focus_set hnvF hRest
  refine ⟨alF, dF, R', by have h := sep_iff.mpr ⟨ma, mb, hu, hd, hAr, hPre⟩; framecalc using h,
    fun ar' st' alP' dP' m' hExt hm' => ?_, fun ar' st' alP' dP' m' hExt hm' => ?_⟩
  · rcases sep_iff.mp (by framecalc using hm' :
        (FlintArenaAt arena ar' ⋆
          (FmpzMpolyUnaryCapPost st' pPtr fPtr F F alP' alF dP' dF ⋆ R')) m')
      with ⟨ma', mb', hu', hd', hAr', hP'⟩
    have h := sep_iff.mpr ⟨ma', mb', hu', hd', hAr', hPost st' alP' dP' mb' hExt hP'⟩
    framecalc using h
  · rcases sep_iff.mp (by framecalc using hm' :
        (FlintArenaAt arena ar' ⋆
          (FmpzMpolyUnaryCapFail st' pPtr fPtr F alP' alF dP' dF ⋆ R')) m')
      with ⟨ma', mb', hu', hd', hAr', hF'⟩
    have h := sep_iff.mpr ⟨ma', mb', hu', hd', hAr', hFail st' alP' dP' mb' hExt hF'⟩
    framecalc using h

theorem flintPolyCtx_pack_mem {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  sep_mono (P' := FlintPolyCtxAt ctx st ar) (fun _ h => ⟨pool, arena, h⟩)
    (by framecalc using hm :
      ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar) ⋆ R) m)

theorem fmpzMpolyArrayAt_focus_k_sep {st : PoolState} {p : BitVec 64} {gs : List FmpzMpoly}
    {k : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hk : k.toNat < gs.length)
    (hm : (FmpzMpolyArrayAt st p gs ⋆ R) m) :
    ∃ Rg : Mem 64 → Prop,
      (FmpzMpolyAt st (p + k * 40#64) (gs[k.toNat]'hk) ⋆ Rg ⋆ R) m ∧
      ∀ {R' : Mem 64 → Prop} st' m', st.Extends st' →
        (FmpzMpolyAt st' (p + k * 40#64) (gs[k.toNat]'hk) ⋆ Rg ⋆ R') m' →
        (FmpzMpolyArrayAt st' p gs ⋆ R') m' := by
  rcases sep_iff.mp hm with ⟨mG, mR, hu, hd, hGs, hR⟩
  obtain ⟨Rg, hAt, hRep⟩ := fmpzMpolyArrayAt_focus_k hk (by rw [sep_emp]; exact hGs)
  refine ⟨Rg, ?_, fun {R'} st' m' hExt hm' => ?_⟩
  · have h := sep_iff.mpr ⟨mG, mR, hu, hd, hAt, hR⟩; framecalc using h
  · rcases sep_iff.mp (by framecalc using hm' :
        ((FmpzMpolyAt st' (p + k * 40#64) (gs[k.toNat]'hk) ⋆ Rg) ⋆ R') m')
      with ⟨mG', mR', hu', hd', hAt', hR'⟩
    have hGs' := hRep st' mG' hExt hAt'
    rw [sep_emp] at hGs'
    exact sep_iff.mpr ⟨mG', mR', hu', hd', hGs', hR'⟩

theorem fmpzMpolyArrAtCap_focus_k_sep {st : PoolState} {p : BitVec 64}
    {items : List (FmpzMpoly × Nat × (BitVec 64 → Prop))} {k : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k.toNat < items.length)
    (hm : (FmpzMpolyArrAtCap st p items ⋆ R) m) :
    ∃ Rqt : Mem 64 → Prop,
      (WithDom (FmpzMpolyAtCap st (p + k * 40#64) (items[k.toNat]'hk).1 (items[k.toNat]'hk).2.1)
        (items[k.toNat]'hk).2.2 ⋆ Rqt ⋆ R) m ∧
      ∀ {R' : Mem 64 → Prop} Q' al' d' m',
        (WithDom (FmpzMpolyAtCap st (p + k * 40#64) Q' al') d' ⋆ Rqt ⋆ R') m' →
        (FmpzMpolyArrAtCap st p (items.set k.toNat (Q', al', d')) ⋆ R') m' := by
  rcases sep_iff.mp hm with ⟨mA, mR, hu, hd, hArr, hR⟩
  obtain ⟨Rqt, hAt, hRep⟩ := fmpzMpolyArrAtCap_focus_k hk (by rw [sep_emp]; exact hArr)
  refine ⟨Rqt, ?_, fun {R'} Q' al' d' m' hm' => ?_⟩
  · have h := sep_iff.mpr ⟨mA, mR, hu, hd, hAt, hR⟩; framecalc using h
  · rcases sep_iff.mp (by framecalc using hm' :
        ((WithDom (FmpzMpolyAtCap st (p + k * 40#64) Q' al') d' ⋆ Rqt) ⋆ R') m')
      with ⟨mA', mR', hu', hd', hAt', hR'⟩
    have hArr' := hRep Q' al' d' mA' hAt'
    rw [sep_emp] at hArr'
    exact sep_iff.mpr ⟨mA', mR', hu', hd', hArr', hR'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
