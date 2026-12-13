/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBuchbergerMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `fmpz_mpoly_buchberger` (`Flint/Proofs/GroebnerBuchberger.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `fmpz_mpoly_buchberger_wp`: proves `fmpz_mpoly_buchberger` satisfies
  `fmpzMpolyBuchbergerSpec` (on `rc ∈ {1, 2}`, certifies `OutGs.length ≤ maxGens.toNat`,
  `∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ []`, and `IdealEquivQ InGs OutGs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Ideal Algebra (`InIdealQ`, `IdealSubsetQ`, `IdealEquivQ`) -/

private theorem mpolyConst_nv (nv : Nat) (c : Int) : (mpolyConst nv c).nvars = nv := by
  unfold mpolyConst; split <;> rfl

private theorem gbScale_eq_mul_const_l (c : Int) {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    gbScale c p = mpolyMul (mpolyConst p.nvars c) p := by
  rw [gbScale_eq_mpolyScale]
  exact mpolyScale_eq_mul_const c (fun t ht => (hp.1 t ht).2)

private theorem gbScale_one_l {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    gbScale 1 p = p := by
  rw [gbScale_eq_mul_const_l 1 hp]
  have h1 : mpolyConst p.nvars 1 = mpolyOne p.nvars := by simp [mpolyConst, mpolyOne]
  rw [h1]; exact mpolyOne_mul hp

private theorem gbScale_mul_assoc_l (d1 d2 : Int) {p : FmpzMpoly} (hp : mpolyIsCanonical p) :
    gbScale (d1 * d2) p = gbScale d1 (gbScale d2 p) := by
  apply mpolyIsCanonical_ext (gbScale_isCanonical (d1 * d2) p hp)
    (gbScale_isCanonical d1 _ (gbScale_isCanonical d2 p hp))
  · rfl
  · intro e
    rw [gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, gbScale_eq_mpolyScale,
      mpolyCoeffAt_scale, mpolyCoeffAt_scale, mpolyCoeffAt_scale, Int.mul_assoc]

private theorem gbScale_zero_l (d : Int) (nv : Nat) :
    gbScale d (mpolyZero nv) = mpolyZero nv := rfl

private theorem gbLinearComb_foldl_shift (acc : FmpzMpoly) (nv : Nat)
    (qs gs : List FmpzMpoly) (ha : acc.nvars = nv ∧ mpolyIsCanonical acc)
    (hq : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hg : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    (qs.zip gs).foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc =
    mpolyAdd acc (gbLinearComb nv qs gs) := by
  induction qs generalizing acc gs with
  | nil =>
    simp only [List.zip_nil_left, List.foldl_nil, gbLinearComb]
    rw [← ha.1]; exact (mpolyAdd_zero ha.2).symm
  | cons q qt ih =>
    cases gs with
    | nil =>
      simp only [List.zip_nil_right, List.foldl_nil, gbLinearComb]
      rw [← ha.1]; exact (mpolyAdd_zero ha.2).symm
    | cons g gt =>
      have hq0 := hq q (List.Mem.head _)
      have hg0 := hg g (List.Mem.head _)
      have hmCan : mpolyIsCanonical (mpolyMul q g) :=
        mpolyMul_isCanonical (fun t ht => (hq0.2.1 t ht).2) (fun t ht => (hg0.2.1 t ht).2)
          (hq0.1.trans hg0.1.symm)
      have hmNv : (mpolyMul q g).nvars = nv := by simp [mpolyMul, mpolyCanon, hq0.1]
      have ha1Can : mpolyIsCanonical (mpolyAdd acc (mpolyMul q g)) :=
        mpolyAdd_isCanonical (fun t ht => (ha.2.1 t ht).2) (fun t ht => (hmCan.1 t ht).2)
          (ha.1.trans hmNv.symm)
      have ha1Nv : (mpolyAdd acc (mpolyMul q g)).nvars = nv := by
        simp [mpolyAdd, mpolyCanon, ha.1]
      have hqt := fun x hx => hq x (List.Mem.tail _ hx)
      have hgt := fun x hx => hg x (List.Mem.tail _ hx)
      have hgc := gbLinearComb_isCanonical nv qt gt hqt hgt
      simp only [gbLinearComb, List.zip_cons_cons, List.foldl_cons]
      rw [ih (mpolyAdd acc (mpolyMul q g)) gt ⟨ha1Nv, ha1Can⟩ hqt hgt]
      rw [ih (mpolyAdd (mpolyZero nv) (mpolyMul q g)) gt
        ⟨by simp [mpolyAdd, mpolyCanon],
         mpolyAdd_isCanonical (fun t ht => ((mpolyZero_isCanonical nv).1 t ht).2)
           (fun t ht => (hmCan.1 t ht).2) hmNv.symm⟩ hqt hgt]
      have hzm : mpolyAdd (mpolyZero nv) (mpolyMul q g) = mpolyMul q g := by
        rw [← hmNv]; exact mpolyZero_add hmCan
      rw [hzm]
      exact mpolyAdd_assoc (fun t ht => (ha.2.1 t ht).2) (fun t ht => (hmCan.1 t ht).2)
        (fun t ht => (hgc.2.1 t ht).2) (ha.1.trans hmNv.symm) (hmNv.trans hgc.1.symm)

private theorem gbLinearComb_cons_l (nv : Nat) (q g : FmpzMpoly) (qs gs : List FmpzMpoly)
    (hq0 : q.nvars = nv ∧ mpolyIsCanonical q) (hg0 : g.nvars = nv ∧ mpolyIsCanonical g)
    (hq : ∀ x ∈ qs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hg : ∀ x ∈ gs, x.nvars = nv ∧ mpolyIsCanonical x) :
    gbLinearComb nv (q :: qs) (g :: gs) = mpolyAdd (mpolyMul q g) (gbLinearComb nv qs gs) := by
  have hmCan : mpolyIsCanonical (mpolyMul q g) :=
    mpolyMul_isCanonical (fun t ht => (hq0.2.1 t ht).2) (fun t ht => (hg0.2.1 t ht).2)
      (hq0.1.trans hg0.1.symm)
  have hmNv : (mpolyMul q g).nvars = nv := by simp [mpolyMul, mpolyCanon, hq0.1]
  simp only [gbLinearComb, List.zip_cons_cons, List.foldl_cons]
  have hzm : mpolyAdd (mpolyZero nv) (mpolyMul q g) = mpolyMul q g := by
    rw [← hmNv]; exact mpolyZero_add hmCan
  rw [hzm]
  exact gbLinearComb_foldl_shift (mpolyMul q g) nv qs gs ⟨hmNv, hmCan⟩ hq hg

private theorem gbLinearComb_append_one (nv : Nat) (qs gs : List FmpzMpoly) (q g : FmpzMpoly)
    (hlen : qs.length = gs.length) :
    gbLinearComb nv (qs ++ [q]) (gs ++ [g]) =
    mpolyAdd (gbLinearComb nv qs gs) (mpolyMul q g) := by
  unfold gbLinearComb
  rw [List.zip_append hlen, List.foldl_append]; rfl

private theorem gbLinearComb_replicate_zero (nv : Nat) (gs : List FmpzMpoly)
    (hg : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    gbLinearComb nv (List.replicate gs.length (mpolyZero nv)) gs = mpolyZero nv := by
  induction gs with
  | nil => rfl
  | cons g gt ih =>
    have hg0 := hg g (List.Mem.head _)
    have hgt := fun x hx => hg x (List.Mem.tail _ hx)
    rw [List.length_cons, List.replicate_succ,
      gbLinearComb_cons_l nv (mpolyZero nv) g _ gt ⟨rfl, mpolyZero_isCanonical nv⟩ hg0
        (fun x hx => by
          have := List.eq_of_mem_replicate hx; subst this; exact ⟨rfl, mpolyZero_isCanonical nv⟩)
        hgt, ih hgt]
    have hzm : mpolyMul (mpolyZero nv) g = mpolyZero nv := by
      rw [← hg0.1]; exact mpolyZero_mul (fun t ht => (hg0.2.1 t ht).2)
    rw [hzm]
    exact mpolyAdd_zero (mpolyZero_isCanonical nv)

private theorem gbLinearComb_mul_left (nv : Nat) (c : FmpzMpoly) (qs gs : List FmpzMpoly)
    (hc : c.nvars = nv ∧ mpolyIsCanonical c)
    (hq : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hg : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    mpolyMul c (gbLinearComb nv qs gs) = gbLinearComb nv (qs.map (mpolyMul c)) gs := by
  induction qs generalizing gs with
  | nil =>
    simp only [List.map_nil, gbLinearComb, List.zip_nil_left, List.foldl_nil]
    rw [← hc.1]; exact mpolyMul_zero (fun t ht => (hc.2.1 t ht).2)
  | cons q qt ih =>
    cases gs with
    | nil =>
      simp only [List.map_cons, gbLinearComb, List.zip_nil_right, List.foldl_nil]
      rw [← hc.1]; exact mpolyMul_zero (fun t ht => (hc.2.1 t ht).2)
    | cons g gt =>
      have hq0 := hq q (List.Mem.head _)
      have hg0 := hg g (List.Mem.head _)
      have hqt := fun x hx => hq x (List.Mem.tail _ hx)
      have hgt := fun x hx => hg x (List.Mem.tail _ hx)
      have hcqCan : mpolyIsCanonical (mpolyMul c q) :=
        mpolyMul_isCanonical (fun t ht => (hc.2.1 t ht).2) (fun t ht => (hq0.2.1 t ht).2)
          (hc.1.trans hq0.1.symm)
      have hcqNv : (mpolyMul c q).nvars = nv := by simp [mpolyMul, mpolyCanon, hc.1]
      have hqgCan : mpolyIsCanonical (mpolyMul q g) :=
        mpolyMul_isCanonical (fun t ht => (hq0.2.1 t ht).2) (fun t ht => (hg0.2.1 t ht).2)
          (hq0.1.trans hg0.1.symm)
      have hqgNv : (mpolyMul q g).nvars = nv := by simp [mpolyMul, mpolyCanon, hq0.1]
      have hgc := gbLinearComb_isCanonical nv qt gt hqt hgt
      have hmap : ∀ x ∈ qt.map (mpolyMul c), x.nvars = nv ∧ mpolyIsCanonical x := by
        intro x hx; rcases List.mem_map.mp hx with ⟨q', hq', rfl⟩
        have h' := hqt q' hq'
        exact ⟨by simp [mpolyMul, mpolyCanon, hc.1],
          mpolyMul_isCanonical (fun t ht => (hc.2.1 t ht).2) (fun t ht => (h'.2.1 t ht).2)
            (hc.1.trans h'.1.symm)⟩
      rw [gbLinearComb_cons_l nv q g qt gt hq0 hg0 hqt hgt,
        List.map_cons, gbLinearComb_cons_l nv (mpolyMul c q) g _ gt ⟨hcqNv, hcqCan⟩ hg0 hmap hgt,
        mpolyMul_add (fun t ht => (hc.2.1 t ht).2) (fun t ht => (hqgCan.1 t ht).2)
          (fun t ht => (hgc.2.1 t ht).2) (hc.1.trans hqgNv.symm) (hqgNv.trans hgc.1.symm),
        ← mpolyMul_assoc (fun t ht => (hc.2.1 t ht).2) (fun t ht => (hq0.2.1 t ht).2)
          (fun t ht => (hg0.2.1 t ht).2) (hc.1.trans hq0.1.symm) (hq0.1.trans hg0.1.symm),
        ih gt hqt hgt]

private theorem zipWith_add_inv {nv : Nat} (l1 l2 : List FmpzMpoly)
    (hl1 : ∀ y ∈ l1, y.nvars = nv ∧ mpolyIsCanonical y)
    (hl2 : ∀ y ∈ l2, y.nvars = nv ∧ mpolyIsCanonical y) :
    ∀ z ∈ List.zipWith mpolyAdd l1 l2, z.nvars = nv ∧ mpolyIsCanonical z := by
  induction l1 generalizing l2 with
  | nil => intro _ h; cases h
  | cons x1 r1 ih =>
    cases l2 with
    | nil => intro _ h; cases h
    | cons x2 r2 =>
      intro z hz; simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · have hx1 := hl1 x1 (List.Mem.head _); have hx2 := hl2 x2 (List.Mem.head _)
        exact ⟨by simp [mpolyAdd, mpolyCanon, hx1.1],
          mpolyAdd_isCanonical (fun t ht => (hx1.2.1 t ht).2)
            (fun t ht => (hx2.2.1 t ht).2) (hx1.1.trans hx2.1.symm)⟩
      · exact ih r2 (fun y hy => hl1 y (List.Mem.tail _ hy))
          (fun y hy => hl2 y (List.Mem.tail _ hy)) z hz'

private theorem gbLinearComb_zipWith_add_l (nv : Nat) (q1 q2 gs : List FmpzMpoly)
    (h1 : q1.length = gs.length) (h2 : q2.length = gs.length)
    (hq1 : ∀ q ∈ q1, q.nvars = nv ∧ mpolyIsCanonical q)
    (hq2 : ∀ q ∈ q2, q.nvars = nv ∧ mpolyIsCanonical q)
    (hg : ∀ g ∈ gs, g.nvars = nv ∧ mpolyIsCanonical g) :
    mpolyAdd (gbLinearComb nv q1 gs) (gbLinearComb nv q2 gs) =
    gbLinearComb nv (List.zipWith mpolyAdd q1 q2) gs := by
  induction gs generalizing q1 q2 with
  | nil =>
    cases q1 with
    | nil =>
      cases q2 with
      | nil => exact mpolyAdd_zero (mpolyZero_isCanonical nv)
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons g gt ih =>
    cases q1 with
    | nil => simp at h1
    | cons a1 t1 =>
      cases q2 with
      | nil => simp at h2
      | cons a2 t2 =>
        have ha1 := hq1 a1 (List.Mem.head _)
        have ha2 := hq2 a2 (List.Mem.head _)
        have hg0 := hg g (List.Mem.head _)
        have ht1 := fun x hx => hq1 x (List.Mem.tail _ hx)
        have ht2 := fun x hx => hq2 x (List.Mem.tail _ hx)
        have hgt := fun x hx => hg x (List.Mem.tail _ hx)
        have ha12Can : mpolyIsCanonical (mpolyAdd a1 a2) :=
          mpolyAdd_isCanonical (fun t ht => (ha1.2.1 t ht).2) (fun t ht => (ha2.2.1 t ht).2)
            (ha1.1.trans ha2.1.symm)
        have ha12Nv : (mpolyAdd a1 a2).nvars = nv := by simp [mpolyAdd, mpolyCanon, ha1.1]
        have hzw := zipWith_add_inv t1 t2 ht1 ht2
        rw [gbLinearComb_cons_l nv a1 g t1 gt ha1 hg0 ht1 hgt,
          gbLinearComb_cons_l nv a2 g t2 gt ha2 hg0 ht2 hgt,
          List.zipWith_cons_cons,
          gbLinearComb_cons_l nv (mpolyAdd a1 a2) g _ gt ⟨ha12Nv, ha12Can⟩ hg0 hzw hgt,
          ← ih t1 t2 (Nat.succ.inj h1) (Nat.succ.inj h2) ht1 ht2 hgt,
          mpolyAdd_mul (fun t ht => (ha1.2.1 t ht).2) (fun t ht => (ha2.2.1 t ht).2)
            (fun t ht => (hg0.2.1 t ht).2) (ha1.1.trans ha2.1.symm) (ha2.1.trans hg0.1.symm)]
        have hP1 := mpolyMul_isCanonical (fun t ht => (ha1.2.1 t ht).2)
          (fun t ht => (hg0.2.1 t ht).2) (ha1.1.trans hg0.1.symm)
        have hP2 := mpolyMul_isCanonical (fun t ht => (ha2.2.1 t ht).2)
          (fun t ht => (hg0.2.1 t ht).2) (ha2.1.trans hg0.1.symm)
        have hS1 := gbLinearComb_isCanonical nv t1 gt ht1 hgt
        have hS2 := gbLinearComb_isCanonical nv t2 gt ht2 hgt
        apply mpolyIsCanonical_ext
          (mpolyAdd_isCanonical
            (fun t ht => ((mpolyAdd_isCanonical (fun u hu => (hP1.1 u hu).2)
              (fun u hu => (hS1.2.1 u hu).2)
              (by simp [mpolyMul, mpolyCanon, ha1.1, hS1.1])).1 t ht).2)
            (fun t ht => ((mpolyAdd_isCanonical (fun u hu => (hP2.1 u hu).2)
              (fun u hu => (hS2.2.1 u hu).2)
              (by simp [mpolyMul, mpolyCanon, ha2.1, hS2.1])).1 t ht).2)
            (by simp [mpolyAdd, mpolyMul, mpolyCanon, ha1.1, ha2.1]))
          (mpolyAdd_isCanonical
            (fun t ht => ((mpolyAdd_isCanonical (fun u hu => (hP1.1 u hu).2)
              (fun u hu => (hP2.1 u hu).2)
              (by simp [mpolyMul, mpolyCanon, ha1.1, ha2.1])).1 t ht).2)
            (fun t ht => ((mpolyAdd_isCanonical (fun u hu => (hS1.2.1 u hu).2)
              (fun u hu => (hS2.2.1 u hu).2)
              (hS1.1.trans hS2.1.symm)).1 t ht).2)
            (by simp [mpolyAdd, mpolyMul, mpolyCanon, ha1.1, hS1.1]))
        · simp [mpolyAdd, mpolyMul, mpolyCanon, ha1.1]
        · intro e; simp only [mpolyCoeffAt_add]; omega

private theorem inIdealQ_zero (G : List FmpzMpoly) (nv : Nat)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g) :
    InIdealQ G (mpolyZero nv) :=
  ⟨1, List.replicate G.length (mpolyZero nv), by omega, by simp,
    fun q hq => by
      have := List.eq_of_mem_replicate hq; subst this; exact ⟨rfl, mpolyZero_isCanonical nv⟩,
    by simp only [mpolyZero]
       exact (gbLinearComb_replicate_zero nv G hG).symm⟩

private theorem inIdealQ_mem (G : List FmpzMpoly) {g : FmpzMpoly} (hg : g ∈ G)
    (hG : ∀ x ∈ G, x.nvars = g.nvars ∧ mpolyIsCanonical x) :
    InIdealQ G g := by
  induction G with
  | nil => cases hg
  | cons a rest ih =>
    have ha := hG a (List.Mem.head _)
    have hrest := fun x hx => hG x (List.Mem.tail _ hx)
    cases hg with
    | head =>
      refine ⟨1, mpolyOne g.nvars :: List.replicate rest.length (mpolyZero g.nvars),
        by omega, by simp, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨rfl, mpolyOne_isCanonical g.nvars⟩
        · have := List.eq_of_mem_replicate hq'; subst this
          exact ⟨rfl, mpolyZero_isCanonical g.nvars⟩
      · rw [gbScale_one_l ha.2,
          gbLinearComb_cons_l g.nvars (mpolyOne g.nvars) g _ rest
            ⟨rfl, mpolyOne_isCanonical g.nvars⟩ ha
            (fun q hq => by
              have := List.eq_of_mem_replicate hq; subst this
              exact ⟨rfl, mpolyZero_isCanonical g.nvars⟩)
            hrest,
          mpolyOne_mul ha.2, gbLinearComb_replicate_zero g.nvars rest hrest,
          mpolyAdd_zero ha.2]
    | tail _ hmem =>
      obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := ih hmem hrest
      refine ⟨d, mpolyZero g.nvars :: qs, hd, by simp [hlen], ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨rfl, mpolyZero_isCanonical g.nvars⟩
        · exact hqs q hq'
      · have hgc := gbLinearComb_isCanonical g.nvars qs rest hqs hrest
        have hzm : mpolyMul (mpolyZero g.nvars) a = mpolyZero g.nvars := by
          rw [← ha.1]; exact mpolyZero_mul (fun t ht => (ha.2.1 t ht).2)
        have hza : mpolyAdd (mpolyZero g.nvars) (gbLinearComb g.nvars qs rest) =
            gbLinearComb g.nvars qs rest := by
          have := mpolyZero_add hgc.2; rwa [hgc.1] at this
        rw [gbLinearComb_cons_l g.nvars (mpolyZero g.nvars) a qs rest
            ⟨rfl, mpolyZero_isCanonical g.nvars⟩ ha hqs hrest, hzm, hza]
        exact heq

private theorem inIdealQ_mul_left (G : List FmpzMpoly) (c f : FmpzMpoly)
    (hc : c.nvars = f.nvars ∧ mpolyIsCanonical c) (hf : mpolyIsCanonical f)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g) (hMem : InIdealQ G f) :
    InIdealQ G (mpolyMul c f) := by
  obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hMem
  have hcfNv : (mpolyMul c f).nvars = f.nvars := by simp [mpolyMul, mpolyCanon, hc.1]
  have hcfCan := mpolyMul_isCanonical (fun t ht => (hc.2.1 t ht).2) (fun t ht => (hf.1 t ht).2) hc.1
  have hcnv := mpolyConst_nv f.nvars d
  refine ⟨d, qs.map (mpolyMul c), hd, by simp [hlen], ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hqs q0 hq0
    exact ⟨by simp [mpolyMul, mpolyCanon, hc.1],
      mpolyMul_isCanonical (fun t ht => (hc.2.1 t ht).2) (fun t ht => (h0.2.1 t ht).2)
        (hc.1.trans h0.1.symm)⟩
  · rw [hcfNv, ← gbLinearComb_mul_left f.nvars c qs G hc hqs hG, ← heq,
      gbScale_eq_mul_const_l d hcfCan, gbScale_eq_mul_const_l d hf, hcfNv,
      ← mpolyMul_assoc (fun t ht => ((mpolyConst_isCanonical f.nvars d).1 t ht).2)
        (fun t ht => (hc.2.1 t ht).2) (fun t ht => (hf.1 t ht).2) (hcnv.trans hc.1.symm) hc.1,
      mpolyMul_comm (fun t ht => ((mpolyConst_isCanonical f.nvars d).1 t ht).2)
        (fun t ht => (hc.2.1 t ht).2) (hcnv.trans hc.1.symm),
      mpolyMul_assoc (fun t ht => (hc.2.1 t ht).2)
        (fun t ht => ((mpolyConst_isCanonical f.nvars d).1 t ht).2)
        (fun t ht => (hf.1 t ht).2) (hc.1.trans hcnv.symm) hcnv]

private theorem inIdealQ_scale_right (G : List FmpzMpoly) (c : Int) (f : FmpzMpoly)
    (hf : mpolyIsCanonical f) (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g)
    (hMem : InIdealQ G f) : InIdealQ G (gbScale c f) := by
  rw [gbScale_eq_mul_const_l c hf]
  exact inIdealQ_mul_left G (mpolyConst f.nvars c) f
    ⟨mpolyConst_nv f.nvars c, mpolyConst_isCanonical f.nvars c⟩ hf hG hMem

private theorem inIdealQ_of_scale_nz (G : List FmpzMpoly) (k : Int) (hk : k ≠ 0)
    (p f : FmpzMpoly) (hp : mpolyIsCanonical p) (hf : mpolyIsCanonical f)
    (hG : ∀ g ∈ G, g.nvars = p.nvars ∧ mpolyIsCanonical g)
    (hEq : mpolyScaleSpec k p = f) (hMem : InIdealQ G f) : InIdealQ G p := by
  have hfnv : f.nvars = p.nvars := by rw [← hEq]; rfl
  have hgbEq : gbScale k p = f := hEq
  by_cases hkPos : 0 < k
  · obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hMem
    refine ⟨d * k, qs, Int.mul_pos hd hkPos, hlen,
      fun q hq => by rw [← hfnv]; exact hqs q hq, ?_⟩
    rw [gbScale_mul_assoc_l d k hp, hgbEq, ← hfnv, heq]
  · have hnkPos : 0 < -k := by omega
    have hNegMem : InIdealQ G (gbScale (-1) f) :=
      inIdealQ_scale_right G (-1) f hf (fun g hg => by rw [hfnv]; exact hG g hg) hMem
    obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hNegMem
    refine ⟨d * (-k), qs, Int.mul_pos hd hnkPos, hlen,
      fun q hq => by have h0 := hqs q hq; exact ⟨h0.1.trans hfnv, h0.2⟩, ?_⟩
    have hmul : d * (-k) = d * ((-1) * k) := by rw [Int.neg_one_mul]
    rw [hmul, gbScale_mul_assoc_l d ((-1) * k) hp, gbScale_mul_assoc_l (-1) k hp, hgbEq]
    have hnvS : (gbScale (-1) f).nvars = p.nvars := hfnv
    rw [← hnvS]; exact heq

private theorem inIdealQ_add (G : List FmpzMpoly) (f1 f2 : FmpzMpoly)
    (h1 : mpolyIsCanonical f1) (h2 : mpolyIsCanonical f2) (hnv : f1.nvars = f2.nvars)
    (hG : ∀ g ∈ G, g.nvars = f1.nvars ∧ mpolyIsCanonical g)
    (hm1 : InIdealQ G f1) (hm2 : InIdealQ G f2) : InIdealQ G (mpolyAdd f1 f2) := by
  obtain ⟨d1, q1, hd1, hl1, hq1, he1⟩ := hm1
  obtain ⟨d2, q2, hd2, hl2, hq2, he2⟩ := hm2
  have hq2' : ∀ q ∈ q2, q.nvars = f1.nvars ∧ mpolyIsCanonical q := fun q hq => by
    rw [hnv]; exact hq2 q hq
  have hc2Nv := mpolyConst_nv f1.nvars d2
  have hc1Nv := mpolyConst_nv f1.nvars d1
  have hq1s : ∀ q ∈ q1.map (mpolyMul (mpolyConst f1.nvars d2)),
      q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hq1 q0 hq0
    exact ⟨by simp [mpolyMul, mpolyCanon],
      mpolyMul_isCanonical (fun t ht => ((mpolyConst_isCanonical f1.nvars d2).1 t ht).2)
        (fun t ht => (h0.2.1 t ht).2) (hc2Nv.trans h0.1.symm)⟩
  have hq2s : ∀ q ∈ q2.map (mpolyMul (mpolyConst f1.nvars d1)),
      q.nvars = f1.nvars ∧ mpolyIsCanonical q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    have h0 := hq2' q0 hq0
    exact ⟨by simp [mpolyMul, mpolyCanon],
      mpolyMul_isCanonical (fun t ht => ((mpolyConst_isCanonical f1.nvars d1).1 t ht).2)
        (fun t ht => (h0.2.1 t ht).2) (hc1Nv.trans h0.1.symm)⟩
  have haddNv : (mpolyAdd f1 f2).nvars = f1.nvars := by simp [mpolyAdd, mpolyCanon]
  refine ⟨d1 * d2, List.zipWith mpolyAdd
      (q1.map (mpolyMul (mpolyConst f1.nvars d2)))
      (q2.map (mpolyMul (mpolyConst f1.nvars d1))),
    Int.mul_pos hd1 hd2, by simp [hl1, hl2],
    fun q hq => by rw [haddNv]; exact zipWith_add_inv _ _ hq1s hq2s q hq, ?_⟩
  rw [haddNv, ← gbLinearComb_zipWith_add_l f1.nvars _ _ G (by simp [hl1]) (by simp [hl2])
      hq1s hq2s hG,
    ← gbLinearComb_mul_left f1.nvars (mpolyConst f1.nvars d2) q1 G
      ⟨hc2Nv, mpolyConst_isCanonical f1.nvars d2⟩ hq1 hG,
    ← gbLinearComb_mul_left f1.nvars (mpolyConst f1.nvars d1) q2 G
      ⟨hc1Nv, mpolyConst_isCanonical f1.nvars d1⟩ hq2' hG,
    ← he1, hnv, ← he2, ← hnv]
  have hAddCan : mpolyIsCanonical (mpolyAdd f1 f2) :=
    mpolyAdd_isCanonical (fun t ht => (h1.1 t ht).2) (fun t ht => (h2.1 t ht).2) hnv
  have hSc1 := gbScale_isCanonical d1 f1 h1
  have hSc2 := gbScale_isCanonical d2 f2 h2
  have hM1 := mpolyMul_isCanonical (fun u hu => ((mpolyConst_isCanonical f1.nvars d2).1 u hu).2)
    (fun u hu => (hSc1.1 u hu).2) hc2Nv
  have hM2 := mpolyMul_isCanonical (fun u hu => ((mpolyConst_isCanonical f1.nvars d1).1 u hu).2)
    (fun u hu => (hSc2.1 u hu).2) (hc1Nv.trans hnv)
  apply mpolyIsCanonical_ext (gbScale_isCanonical (d1 * d2) _ hAddCan)
    (mpolyAdd_isCanonical (fun t ht => (hM1.1 t ht).2) (fun t ht => (hM2.1 t ht).2)
      (by simp [mpolyMul, mpolyCanon]))
  · simp [gbScale, mpolyAdd, mpolyMul, mpolyCanon]
  · intro e
    have hE1 : mpolyMul (mpolyConst f1.nvars d2) (gbScale d1 f1) = gbScale (d2 * d1) f1 := by
      rw [gbScale_mul_assoc_l d2 d1 h1, gbScale_eq_mul_const_l d2 hSc1]; rfl
    have hE2 : mpolyMul (mpolyConst f1.nvars d1) (gbScale d2 f2) = gbScale (d1 * d2) f2 := by
      have hSc2Nv : (gbScale d2 f2).nvars = f1.nvars := hnv.symm
      rw [gbScale_mul_assoc_l d1 d2 h2, gbScale_eq_mul_const_l d1 hSc2, hSc2Nv]
    rw [hE1, hE2, gbScale_eq_mpolyScale, mpolyCoeffAt_scale, mpolyCoeffAt_add, mpolyCoeffAt_add,
      gbScale_eq_mpolyScale, gbScale_eq_mpolyScale, mpolyCoeffAt_scale, mpolyCoeffAt_scale,
      Int.mul_comm d2 d1, Int.mul_add]

private theorem inIdealQ_append_right (G : List FmpzMpoly) (p f : FmpzMpoly)
    (hp : p.nvars = f.nvars ∧ mpolyIsCanonical p)
    (hG : ∀ g ∈ G, g.nvars = f.nvars ∧ mpolyIsCanonical g)
    (hf : InIdealQ G f) : InIdealQ (G ++ [p]) f := by
  obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hf
  have hgc := gbLinearComb_isCanonical f.nvars qs G hqs hG
  have hzm : mpolyMul (mpolyZero f.nvars) p = mpolyZero f.nvars := by
    rw [← hp.1]; exact mpolyZero_mul (fun t ht => (hp.2.1 t ht).2)
  have hza : mpolyAdd (gbLinearComb f.nvars qs G) (mpolyZero f.nvars) =
      gbLinearComb f.nvars qs G := by
    have := mpolyAdd_zero hgc.2; rwa [hgc.1] at this
  refine ⟨d, qs ++ [mpolyZero f.nvars], hd, by simp [hlen], ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq' | rfl
    · exact hqs q hq'
    · exact ⟨rfl, mpolyZero_isCanonical f.nvars⟩
  · rw [gbLinearComb_append_one f.nvars qs G (mpolyZero f.nvars) p hlen, hzm, hza, heq]

private theorem inIdealQ_gbLinearComb (G : List FmpzMpoly) (nv : Nat)
    (qs fs : List FmpzMpoly) (hlen : qs.length = fs.length)
    (hq : ∀ q ∈ qs, q.nvars = nv ∧ mpolyIsCanonical q)
    (hf : ∀ f ∈ fs, f.nvars = nv ∧ mpolyIsCanonical f)
    (hG : ∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g)
    (hSub : IdealSubsetQ fs G) : InIdealQ G (gbLinearComb nv qs fs) := by
  induction qs generalizing fs with
  | nil =>
    cases fs with
    | nil => exact inIdealQ_zero G nv hG
    | cons _ _ => simp at hlen
  | cons q qt ih =>
    cases fs with
    | nil => simp at hlen
    | cons f ft =>
      have hq0 := hq q (List.Mem.head _)
      have hf0 := hf f (List.Mem.head _)
      have hqt := fun x hx => hq x (List.Mem.tail _ hx)
      have hft := fun x hx => hf x (List.Mem.tail _ hx)
      rw [gbLinearComb_cons_l nv q f qt ft hq0 hf0 hqt hft]
      have hqf : InIdealQ G (mpolyMul q f) :=
        inIdealQ_mul_left G q f ⟨hq0.1.trans hf0.1.symm, hq0.2⟩ hf0.2
          (fun g hg => by rw [hf0.1]; exact hG g hg) (hSub f (List.Mem.head _))
      have hrest : InIdealQ G (gbLinearComb nv qt ft) :=
        ih ft (Nat.succ.inj hlen) hqt hft (fun x hx => hSub x (List.Mem.tail _ hx))
      have hqfNv : (mpolyMul q f).nvars = nv := by simp [mpolyMul, mpolyCanon, hq0.1]
      have hgc := gbLinearComb_isCanonical nv qt ft hqt hft
      exact inIdealQ_add G (mpolyMul q f) (gbLinearComb nv qt ft)
        (mpolyMul_isCanonical (fun t ht => (hq0.2.1 t ht).2) (fun t ht => (hf0.2.1 t ht).2)
          (hq0.1.trans hf0.1.symm))
        hgc.2 (hqfNv.trans hgc.1.symm)
        (fun g hg => by rw [hqfNv]; exact hG g hg) hqf hrest

private theorem idealSubsetQ_trans {F G H : List FmpzMpoly} {nv : Nat}
    (hF : ∀ x ∈ F, x.nvars = nv ∧ mpolyIsCanonical x)
    (hG : ∀ x ∈ G, x.nvars = nv ∧ mpolyIsCanonical x)
    (hH : ∀ x ∈ H, x.nvars = nv ∧ mpolyIsCanonical x)
    (hFG : IdealSubsetQ F G) (hGH : IdealSubsetQ G H) : IdealSubsetQ F H := by
  intro f hf
  have hf0 := hF f hf
  obtain ⟨d, qs, hd, hlen, hqs, heq⟩ := hFG f hf
  have hlcMem : InIdealQ H (gbLinearComb nv qs G) :=
    inIdealQ_gbLinearComb H nv qs G hlen
      (fun q hq => by rw [← hf0.1]; exact hqs q hq) hG hH hGH
  have hscMem : InIdealQ H (gbScale d f) := by rwa [← hf0.1, ← heq] at hlcMem
  exact inIdealQ_of_scale_nz H d (by omega) f (gbScale d f) hf0.2
    (gbScale_isCanonical d f hf0.2) (fun x hx => by rw [hf0.1]; exact hH x hx) rfl hscMem

private theorem inIdealQ_spoly (G : List FmpzMpoly) (nv : Nat) {g h : FmpzMpoly}
    (hg : g ∈ G) (hh : h ∈ G) (hG : ∀ x ∈ G, x.nvars = nv ∧ mpolyIsCanonical x) :
    InIdealQ G (mpolySPoly g h) := by
  have hg0 := hG g hg; have hh0 := hG h hh
  unfold mpolySPoly
  cases hgT : g.terms with
  | nil => rw [hg0.1]; exact inIdealQ_zero G nv hG
  | cons ltg rg =>
    cases hhT : h.terms with
    | nil => rw [hg0.1]; exact inIdealQ_zero G nv hG
    | cons lth rh =>
      have hltgLen : ltg.exp.length = nv :=
        (hg0.2.1 ltg (by rw [hgT]; exact List.Mem.head _)).2.trans hg0.1
      have hlthLen : lth.exp.length = nv :=
        (hh0.2.1 lth (by rw [hhT]; exact List.Mem.head _)).2.trans hh0.1
      let γ := mpolyExpLcm ltg.exp lth.exp
      have hγLen : γ.length = nv := by
        rw [mpolyExpLcm_length ltg.exp lth.exp (hltgLen.trans hlthLen.symm), hltgLen]
      have he1Len : (mpolyExpSub γ ltg.exp).length = nv := by
        rw [mpolyExpSub_length _ _ (hγLen.trans hltgLen.symm), hγLen]
      have he2Len : (mpolyExpSub γ lth.exp).length = nv := by
        rw [mpolyExpSub_length _ _ (hγLen.trans hlthLen.symm), hγLen]
      have hm1Can := mpolyMonomial_isCanonical lth.coeff (he1Len.trans hg0.1.symm)
      have hm2Can := mpolyMonomial_isCanonical ltg.coeff (he2Len.trans hh0.1.symm)
      have hm1Nv : (mpolyMonomial g.nvars lth.coeff (mpolyExpSub γ ltg.exp)).nvars = g.nvars := by
        unfold mpolyMonomial; split <;> rfl
      have hm2Nv : (mpolyMonomial h.nvars ltg.coeff (mpolyExpSub γ lth.exp)).nvars = h.nvars := by
        unfold mpolyMonomial; split <;> rfl
      have hm1 : InIdealQ G (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g) := by
        rw [gbMulTerm_eq_mpolyMulTerm,
          mpolyMulTerm_eq_mul lth.coeff (fun t ht => (hg0.2.1 t ht).2) (he1Len.trans hg0.1.symm),
          mpolyMul_comm (fun t ht => (hg0.2.1 t ht).2) (fun t ht => (hm1Can.1 t ht).2) hm1Nv.symm]
        exact inIdealQ_mul_left G (mpolyMonomial g.nvars lth.coeff (mpolyExpSub γ ltg.exp)) g
          ⟨hm1Nv, hm1Can⟩ hg0.2 (fun x hx => by rw [hg0.1]; exact hG x hx)
          (inIdealQ_mem G hg (fun x hx => by rw [hg0.1]; exact hG x hx))
      have hm2 : InIdealQ G (gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h) := by
        rw [gbMulTerm_eq_mpolyMulTerm,
          mpolyMulTerm_eq_mul ltg.coeff (fun t ht => (hh0.2.1 t ht).2) (he2Len.trans hh0.1.symm),
          mpolyMul_comm (fun t ht => (hh0.2.1 t ht).2) (fun t ht => (hm2Can.1 t ht).2) hm2Nv.symm]
        exact inIdealQ_mul_left G (mpolyMonomial h.nvars ltg.coeff (mpolyExpSub γ lth.exp)) h
          ⟨hm2Nv, hm2Can⟩ hh0.2 (fun x hx => by rw [hh0.1]; exact hG x hx)
          (inIdealQ_mem G hh (fun x hx => by rw [hh0.1]; exact hG x hx))
      have ht1Can := gbMulTerm_isCanonical lth.coeff (mpolyExpSub γ ltg.exp) g
        (he1Len.trans hg0.1.symm) hg0.2
      have ht2Can := gbMulTerm_isCanonical ltg.coeff (mpolyExpSub γ lth.exp) h
        (he2Len.trans hh0.1.symm) hh0.2
      have ht1Nv : (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g).nvars = nv := by
        simp [gbMulTerm, mpolyCanon, hg0.1]
      have ht2Nv : (gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h).nvars = nv := by
        simp [gbMulTerm, mpolyCanon, hh0.1]
      exact inIdealQ_sub G _ _ ht1Can ht2Can (ht1Nv.trans ht2Nv.symm)
        (fun x hx => by rw [ht1Nv]; exact hG x hx) hm1 hm2

private theorem inIdealQ_rem_of_divremIdealQ (G : List FmpzMpoly) (nv : Nat)
    {d : Int} {qs : List FmpzMpoly} {r f : FmpzMpoly}
    (hfnv : f.nvars = nv) (hfCan : mpolyIsCanonical f)
    (hG : ∀ x ∈ G, x.nvars = nv ∧ mpolyIsCanonical x)
    (hfMem : InIdealQ G f) (hDiv : mpolyDivremIdealQSpec d qs r f G) :
    InIdealQ G r := by
  obtain ⟨hd, hqLen, hrNv, hrCan, hqs, _, hEq⟩ := hDiv
  have hGc := gbLinearComb_isCanonical f.nvars qs G hqs (fun x hx => by rw [hfnv]; exact hG x hx)
  have hScMem : InIdealQ G (gbScale d f) :=
    inIdealQ_scale_right G d f hfCan (fun x hx => by rw [hfnv]; exact hG x hx) hfMem
  have hLcMem : InIdealQ G (gbLinearComb f.nvars qs G) :=
    ⟨1, qs, by omega, hqLen,
      fun q hq => by rw [hGc.1]; exact hqs q hq,
      by rw [gbScale_one_l hGc.2, hGc.1]⟩
  have hSubEq : mpolySub (gbScale d f) (gbLinearComb f.nvars qs G) = r := by
    rw [hEq]
    have hAddCan := mpolyAdd_isCanonical (fun t ht => (hGc.2.1 t ht).2)
      (fun t ht => (hrCan.1 t ht).2) (hGc.1.trans hrNv.symm)
    have hAddNv : (mpolyAdd (gbLinearComb f.nvars qs G) r).nvars = f.nvars := by
      simp [mpolyAdd, mpolyCanon, hGc.1]
    apply mpolyIsCanonical_ext
      (mpolySub_isCanonical (fun t ht => (hAddCan.1 t ht).2) (fun t ht => (hGc.2.1 t ht).2)
        (hAddNv.trans hGc.1.symm)) hrCan (by simp [mpolySub, hGc.1, hrNv])
    intro e; simp only [mpolyCoeffAt_sub, mpolyCoeffAt_add]; omega
  rw [← hSubEq]
  exact inIdealQ_sub G (gbScale d f) (gbLinearComb f.nvars qs G)
    (gbScale_isCanonical d f hfCan) hGc.2
    (by simp [gbScale, mpolyCanon, hGc.1])
    (fun x hx => by simp only [gbScale, mpolyCanon, hfnv]; exact hG x hx)
    hScMem hLcMem

private theorem idealEquivQ_append_of_mem {InGs OutGs : List FmpzMpoly} {nv : Nat} {p : FmpzMpoly}
    (hIn : ∀ x ∈ InGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hOut : ∀ x ∈ OutGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hp : p.nvars = nv ∧ mpolyIsCanonical p)
    (hEq : IdealEquivQ InGs OutGs) (hpMem : InIdealQ OutGs p) :
    IdealEquivQ InGs (OutGs ++ [p]) := by
  have hOut' : ∀ x ∈ OutGs ++ [p], x.nvars = nv ∧ mpolyIsCanonical x := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact hOut x hx'
    · exact hp
  have hSub1 : IdealSubsetQ OutGs (OutGs ++ [p]) := fun g hg =>
    inIdealQ_append_right OutGs p g ⟨hp.1.trans (hOut g hg).1.symm, hp.2⟩
      (fun x hx => by rw [(hOut g hg).1]; exact hOut x hx)
      (inIdealQ_mem OutGs hg (fun x hx => by rw [(hOut g hg).1]; exact hOut x hx))
  have hSub2 : IdealSubsetQ (OutGs ++ [p]) OutGs := by
    intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg' | rfl
    · exact inIdealQ_mem OutGs hg' (fun x hx => by rw [(hOut g hg').1]; exact hOut x hx)
    · exact hpMem
  exact ⟨idealSubsetQ_trans hIn hOut hOut' hEq.1 hSub1,
    idealSubsetQ_trans hOut' hOut hIn hSub2 hEq.2⟩

/-! ## 2. Separation-Logic Array & Slot Helpers -/

private theorem fmpzMpolyArrayAt_all_can {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    ∀ g ∈ Gs, mpolyIsCanonical g := by
  induction Gs generalizing p R m with
  | nil => intro _ h; cases h
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    obtain ⟨m1, m2, _, _, h1, h2⟩ := sep_iff.mp (by framecalc using hm :
      (FmpzMpolyAt st p g ⋆ (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ R)) m)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · rcases h1 with ⟨_, _, _, _, _, hCan, _⟩; exact hCan
    · exact ih h2 x hx'

private theorem fmpzMpolyArrayAt_mono_local {st st' : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpzMpolyArrayAt st p Gs m) : FmpzMpolyArrayAt st' p Gs m := by
  induction Gs generalizing p m with
  | nil => exact hm
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt h1, ih h2⟩

private theorem fmpzMpolyArrayAt_mono_sep_local {st st' : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) : (FmpzMpolyArrayAt st' p Gs ⋆ R) m :=
  sep_mono (fun _ h => fmpzMpolyArrayAt_mono_local hExt h) hm

private theorem fmpzMpolyArrayAt_split_one {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {k : Nat} (hk : k < Gs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R) m ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R') m' →
        (FmpzMpolyArrayAt st' p Gs ⋆ R') m' := by
  induction Gs generalizing p k R with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    cases k with
    | zero =>
      refine ⟨FmpzMpolyArrayAt st (p + 40#64) gs, ?_, fun st' R' m' hExt hm' => ?_⟩
      · simpa using (by framecalc using hm :
          (FmpzMpolyAt st p g ⋆ FmpzMpolyArrayAt st (p + 40#64) gs ⋆ R) m)
      · simp only [FmpzMpolyArrayAt, Nat.mul_zero, List.getElem_cons_zero] at hm' ⊢
        have h0 : p + BitVec.ofNat 64 0 = p := by simp
        rw [h0] at hm'
        have htl := fmpzMpolyArrayAt_mono_sep_local hExt (by framecalc using hm' :
          (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ _) m')
        framecalc using htl
    | succ k' =>
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨F, hF, hBack⟩ := ih (p := p + 40#64) (k := k') hk' (R := FmpzMpolyAt st p g ⋆ R)
        (by framecalc using hm)
      have haddr : p + 40#64 + BitVec.ofNat 64 (40 * k') = p + BitVec.ofNat 64 (40 * (k' + 1)) := by
        bv_omega
      rw [haddr] at hF
      refine ⟨FmpzMpolyAt st p g ⋆ F, by simp only [List.getElem_cons_succ]; framecalc using hF,
        fun st' R' m' hExt hm' => ?_⟩
      rw [← haddr] at hm'
      simp only [List.getElem_cons_succ] at hm'
      have h1 := hBack st' (FmpzMpolyAt st p g ⋆ R') m' hExt (by framecalc using hm')
      obtain ⟨m1, m2, hu, hd, hhd, htl⟩ := sep_iff.mp (by framecalc using h1 :
        (FmpzMpolyAt st p g ⋆ (FmpzMpolyArrayAt st' (p + 40#64) gs ⋆ R')) m')
      have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt hhd, htl⟩
      simp only [FmpzMpolyArrayAt]; framecalc using h2

private theorem fmpzMpolyArrayAt_split_two {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {i j : Nat} (hij : i < j) (hj : j < Gs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * i)) (Gs[i]'(Nat.lt_trans hij hj)) ⋆
       FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * j)) (Gs[j]'hj) ⋆ F ⋆ R) m ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * i)) (Gs[i]'(Nat.lt_trans hij hj)) ⋆
         FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * j)) (Gs[j]'hj) ⋆ F ⋆ R') m' →
        (FmpzMpolyArrayAt st' p Gs ⋆ R') m' := by
  induction Gs generalizing p i j R with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl _)
      | succ j' =>
        have hj' : j' < gs.length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨F, hF, hBack⟩ := fmpzMpolyArrayAt_split_one (p := p + 40#64) (k := j') hj'
          (R := FmpzMpolyAt st p g ⋆ R) (m := m) (by framecalc using hm)
        have haddr : p + 40#64 + BitVec.ofNat 64 (40 * j') =
            p + BitVec.ofNat 64 (40 * (j' + 1)) := by bv_omega
        rw [haddr] at hF
        refine ⟨F, ?_, fun st' R' m' hExt hm' => ?_⟩
        · simp only [Nat.mul_zero, List.getElem_cons_zero, List.getElem_cons_succ]
          have h0 : p + BitVec.ofNat 64 0 = p := by simp
          rw [h0]; framecalc using hF
        · simp only [Nat.mul_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hm'
          have h0 : p + BitVec.ofNat 64 0 = p := by simp
          rw [h0, ← haddr] at hm'
          have h1 := hBack st' (FmpzMpolyAt st' p g ⋆ R') m' hExt (by framecalc using hm')
          simp only [FmpzMpolyArrayAt]; framecalc using h1
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
        have hj' : j' < gs.length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨F, hF, hBack⟩ := ih (p := p + 40#64) hij' hj' (R := FmpzMpolyAt st p g ⋆ R)
          (by framecalc using hm)
        have haI : p + 40#64 + BitVec.ofNat 64 (40 * i') =
            p + BitVec.ofNat 64 (40 * (i' + 1)) := by bv_omega
        have haJ : p + 40#64 + BitVec.ofNat 64 (40 * j') =
            p + BitVec.ofNat 64 (40 * (j' + 1)) := by bv_omega
        rw [haI, haJ] at hF
        refine ⟨FmpzMpolyAt st p g ⋆ F,
          by simp only [List.getElem_cons_succ]; framecalc using hF,
          fun st' R' m' hExt hm' => ?_⟩
        rw [← haI, ← haJ] at hm'
        simp only [List.getElem_cons_succ] at hm'
        have h1 := hBack st' (FmpzMpolyAt st p g ⋆ R') m' hExt (by framecalc using hm')
        obtain ⟨m1, m2, hu, hd, hhd, htl⟩ := sep_iff.mp (by framecalc using h1 :
          (FmpzMpolyAt st p g ⋆ (FmpzMpolyArrayAt st' (p + 40#64) gs ⋆ R')) m')
        have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt hhd, htl⟩
        simp only [FmpzMpolyArrayAt]; framecalc using h2

private theorem fmpzMpolyArrayAt_append_one {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {g : FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆
      FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * Gs.length)) g ⋆ R) m) :
    (FmpzMpolyArrayAt st p (Gs ++ [g]) ⋆ R) m := by
  induction Gs generalizing p R with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, List.nil_append, FmpzMpolyArrayAt] at hm ⊢
    have h0 : p + BitVec.ofNat 64 0 = p := by simp
    rw [h0] at hm
    simp only [sep_emp] at hm ⊢; framecalc using hm
  | cons a rest ih =>
    simp only [List.cons_append, FmpzMpolyArrayAt, List.length_cons] at hm ⊢
    have ha : p + BitVec.ofNat 64 (40 * (rest.length + 1)) =
        p + 40#64 + BitVec.ofNat 64 (40 * rest.length) := by bv_omega
    rw [ha] at hm
    have h1 := ih (p := p + 40#64) (R := FmpzMpolyAt st p a ⋆ R) (by framecalc using hm)
    framecalc using h1

private theorem fmpzMpolyAt_to_slot_local {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hnv : P.nvars < 2 ^ 64) (hm : FmpzMpolyAt st p P m) : FmpzMpolySlot p m := by
  obtain ⟨al, hCap⟩ := fmpzMpolyAt_to_atCap hnv hm
  exact fmpzMpolySlotCap_to_slot (fmpzMpolyAtCap_to_slotCap hCap)

private theorem fmpzMpolyArrayAt_to_slotsAt {st : PoolState} {p : BitVec 64}
    (Gs : List FmpzMpoly) (hnv : ∀ g ∈ Gs, g.nvars < 2 ^ 64) {m : Mem 64}
    (hm : FmpzMpolyArrayAt st p Gs m) :
    FmpzMpolySlotsAt p Gs.length m := by
  induction Gs generalizing p m with
  | nil => exact hm
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt, List.length_cons, FmpzMpolySlotsAt] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAt_to_slot_local (hnv g (List.Mem.head _)) h1,
      ih (fun x hx => hnv x (List.Mem.tail _ hx)) h2⟩

private theorem fmpzMpolySlotsAt_append {p : BitVec 64} (n1 n2 : Nat) {m : Mem 64}
    (hm : (FmpzMpolySlotsAt p n1 ⋆ FmpzMpolySlotsAt (p + BitVec.ofNat 64 (40 * n1)) n2) m) :
    FmpzMpolySlotsAt p (n1 + n2) m := by
  induction n1 generalizing p m with
  | zero =>
    simp only [FmpzMpolySlotsAt, Nat.mul_zero, Nat.zero_add, emp_sep] at hm ⊢
    have h0 : p + BitVec.ofNat 64 0 = p := by simp
    rwa [h0] at hm
  | succ k ih =>
    simp only [FmpzMpolySlotsAt, Nat.succ_add] at hm ⊢
    have ha : p + BitVec.ofNat 64 (40 * (k + 1)) =
        p + 40#64 + BitVec.ofNat 64 (40 * k) := by bv_omega
    rw [ha] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hm :
      (FmpzMpolySlot p ⋆
        (FmpzMpolySlotsAt (p + 40#64) k ⋆
         FmpzMpolySlotsAt (p + 40#64 + BitVec.ofNat 64 (40 * k)) n2)) m)
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, ih h2⟩

private theorem fmpzMpolyArrayAt_slots_collapse {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {maxN : Nat} (hle : Gs.length ≤ maxN)
    (hnv : ∀ g ∈ Gs, g.nvars < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆
      FmpzMpolySlotsAt (p + BitVec.ofNat 64 (40 * Gs.length)) (maxN - Gs.length) ⋆ R) m) :
    (FmpzMpolySlotsAt p maxN ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hm :
    ((FmpzMpolyArrayAt st p Gs ⋆
      FmpzMpolySlotsAt (p + BitVec.ofNat 64 (40 * Gs.length)) (maxN - Gs.length)) ⋆ R) m)
  have h1' : (FmpzMpolySlotsAt p Gs.length ⋆
      FmpzMpolySlotsAt (p + BitVec.ofNat 64 (40 * Gs.length)) (maxN - Gs.length)) m1 :=
    sep_mono (fun _ h => fmpzMpolyArrayAt_to_slotsAt Gs hnv h) h1
  have hsum : Gs.length + (maxN - Gs.length) = maxN := by omega
  have hS := fmpzMpolySlotsAt_append Gs.length (maxN - Gs.length) h1'
  rw [hsum] at hS
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hS, h2⟩

private theorem fmpzMpolySlotsAt_split_head {p : BitVec 64} {n : Nat} (hn : 0 < n)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolySlotsAt p n ⋆ R) m) :
    (FmpzMpolySlot p ⋆ FmpzMpolySlotsAt (p + 40#64) (n - 1) ⋆ R) m := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [FmpzMpolySlotsAt, Nat.add_sub_cancel] at hm ⊢
    framecalc using hm

private theorem sep_mono_exists {α : Type} {P : Mem 64 → Prop} {Q : α → Mem 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (h : ∀ m', P m' → ∃ a, Q a m') (hm : (P ⋆ R) m) :
    ∃ a, (Q a ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨a, ha⟩ := h m1 h1
  exact ⟨a, sep_iff.mpr ⟨m1, m2, hu, hd, ha, h2⟩⟩

private theorem arena_absorb_withDom {arPtr : BitVec 64} {ar : ArenaState}
    {P : Mem 64 → Prop} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arPtr ar ⋆ WithDom P D ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire D) ⋆ R) m := by
  have hM : (MemDom D ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ h => h.2) (by framecalc using hm : (WithDom P D ⋆ _) m)
  exact arena_absorb_memDom (ar := ar) (D := D) (m := m) (by framecalc using hM)

private theorem fmpzMpolyAt_leadExp_split {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {lt : MpolyTerm} {rest : List MpolyTerm} (hT : P.terms = lt :: rest)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    ∃ (ePtr : BitVec 64) (F : Mem 64 → Prop),
      lt.exp.length = P.nvars ∧ (∀ e ∈ lt.exp, e < 2 ^ 32) ∧
      loadVal m i64 (p + 8#64) = some ePtr ∧
      (optExpArrayAt ePtr P.nvars (lt.exp.map (BitVec.ofNat 32)) ⋆ F ⋆ R) m ∧
      ∀ m', (optExpArrayAt ePtr P.nvars (lt.exp.map (BitVec.ofNat 32)) ⋆ F ⋆ R) m' →
        (FmpzMpolyAt st p P ⋆ R) m' := by
  obtain ⟨m1, m2, hu, hd,
    ⟨cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, halLt, heTailLen, hBi, hcells⟩, h2⟩ :=
    sep_iff.mp hm
  have hltMem : lt ∈ P.terms := by rw [hT]; exact List.Mem.head _
  have hltLen : lt.exp.length = P.nvars := (hCan.1 lt hltMem).2
  have hltU32 : ∀ e ∈ lt.exp, e < 2 ^ 32 := hU32 lt hltMem
  have hEnc : mpolyEncodeExps P.terms ++ eTail =
      lt.exp.map (BitVec.ofNat 32) ++ (mpolyEncodeExps rest ++ eTail) := by
    simp [hT, mpolyEncodeExps, List.append_assoc]
  rw [hEnc] at hcells
  have hFlat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32)) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (i32.bytes * (lt.exp.map (BitVec.ofNat 32)).length))
        (mpolyEncodeExps rest ++ eTail) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcells, h2⟩
    rw [array_append] at h0
    framecalc using h0
  have hldE : loadVal m i64 (p + 8#64) = some ePtr := loadVal_cell64 (by framecalc using hFlat)
  have hOptEq : array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32)) =
      optExpArrayAt ePtr P.nvars (lt.exp.map (BitVec.ofNat 32)) := by
    funext m0
    by_cases hnv0 : P.nvars = 0
    · have hnil : lt.exp = [] := List.eq_nil_of_length_eq_zero (hltLen.trans hnv0)
      simp [optExpArrayAt, hnv0, hnil, array]
    · simp [optExpArrayAt, hnv0]
  refine ⟨ePtr,
    cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
    cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
    cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
    cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
    array64 cPtr (hs ++ cTail) ⋆
    array (t := i32) (ePtr + BitVec.ofNat 64 (i32.bytes * (lt.exp.map (BitVec.ofNat 32)).length))
      (mpolyEncodeExps rest ++ eTail),
    hltLen, hltU32, hldE, by rw [← hOptEq]; framecalc using hFlat, fun m' hm' => ?_⟩
  rw [← hOptEq] at hm'
  have h2 : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      (array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (i32.bytes * (lt.exp.map (BitVec.ofNat 32)).length))
         (mpolyEncodeExps rest ++ eTail)) ⋆ R) m' := by framecalc using hm'
  rw [← array_append] at h2
  obtain ⟨mc, md, huc, hdc, hc, hdm⟩ := sep_iff.mp (by framecalc using h2 :
    ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32) ++
        (mpolyEncodeExps rest ++ eTail))) ⋆ R) m')
  rw [← hEnc] at hc
  exact sep_iff.mpr ⟨mc, md, huc, hdc,
    ⟨cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, halLt, heTailLen, hBi, hc⟩, hdm⟩

private theorem mpolySlot_init_nv0 {p : BitVec 64} {nv : Nat} {arPtr : BitVec 64}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64) (har : ar.Wf)
    (hm : (FlintArenaAt arPtr ar ⋆ FmpzMpolySlot p ⋆ R) m) :
    ∃ (ar0 : ArenaState) (m3 : Mem 64),
      ar0.Wf ∧ ar.Extends ar0 ∧
      storeOk m i64 (p + 32#64) ∧
      storeOk (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv)) i64 (p + 24#64) ∧
      storeOk (storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv))
        i64 (p + 24#64) 0#64) i64 (p + 16#64) ∧
      m3 = storeMem (storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv))
        i64 (p + 24#64) 0#64) i64 (p + 16#64) 0#64 ∧
      (FlintArenaAt arPtr ar0 ⋆ FmpzMpolySlotCapNv p nv 0 ⋆ R) m3 := by
  obtain ⟨mS, mRest, hu, hd, ⟨alR, cR, eR, nvR, nR, csR, esR, _, _, _, _, hcells⟩, hRest⟩ :=
    sep_iff.mp (by framecalc using hm : (FmpzMpolySlot p ⋆ (FlintArenaAt arPtr ar ⋆ R)) m)
  have hmFlat : (cell64 p cR ⋆ cell64 (p + 8#64) eR ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alR) ⋆ cell64 (p + 32#64) nvR ⋆
      (array64 cR csR ⋆ array (t := i32) eR esR) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mS, mRest, hu, hd, hcells, hRest⟩; framecalc using h0
  obtain ⟨dOld, hmDom⟩ := withDom_intro (by framecalc using hmFlat :
    ((array64 cR csR ⋆ array (t := i32) eR esR) ⋆ _) m)
  have hmRet := arena_absorb_withDom (arPtr := arPtr) (ar := ar) (D := dOld) (m := m)
    (by framecalc using hmDom)
  obtain ⟨hsNv, hm1⟩ := store_cell64 (a := p + 32#64) (m := m) (BitVec.ofNat 64 nv)
    (by framecalc using hmRet)
  obtain ⟨hsAl, hm2⟩ := store_cell64 (a := p + 24#64)
    (m := storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv)) 0#64 (by framecalc using hm1)
  obtain ⟨hsLn, hm3⟩ := store_cell64 (a := p + 16#64)
    (m := storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv)) i64 (p + 24#64) 0#64)
    0#64 (by framecalc using hm2)
  refine ⟨ar.retire dOld, _, ArenaState.Wf.retire har, ArenaState.Extends.retire ar dOld,
    hsNv, hsAl, hsLn, rfl, ?_⟩
  generalize hm3Eq : storeMem (storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nv))
    i64 (p + 24#64) 0#64) i64 (p + 16#64) 0#64 = m3 at hm3 ⊢
  have h0 : ((cell64 p cR ⋆ cell64 (p + 8#64) eR ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cR [] ⋆ array (t := i32) eR []) ⋆ (FlintArenaAt arPtr (ar.retire dOld) ⋆ R)) m3 := by
    simp only [array64, array, sep_emp]; framecalc using hm3
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h0
  have hCap : FmpzMpolySlotCapNv p nv 0 m1 :=
    ⟨0, [], [], rfl, cR, eR, Nat.le_refl _, by decide, hnv, by simp, h1⟩
  have hPack := sep_iff.mpr ⟨m1, m2, hu1, hd1, hCap, h2⟩
  framecalc using hPack

/-! ## 3. Modular WP Helpers for `fmpz_mpoly_buchberger` -/

private theorem buchberger_load_nvars_len {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    P.terms.length < 2 ^ 56 ∧ mpolyIsCanonical P ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, _, hs, ct, _, hCan, _, hL, hA, _, _, hc⟩, h2⟩ := sep_iff.mp hm
  have htot := sep_iff.mpr ⟨m1, m2, hu, hd, hc, h2⟩
  exact ⟨by omega, hCan,
    loadVal_cell64 (by framecalc using htot),
    loadVal_cell64 (by framecalc using htot)⟩

private theorem buchberger_region40_init_slot {p : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p 40 ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    ∃ d : BitVec 64 → Prop, (WithDom (FmpzMpolySlot p) d ⋆ R) m5 := by
  obtain ⟨ws, hLen, hArr⟩ := region_to_array64_sep_mp (n := 5) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;> try simp at hLen
  simp only [array64, sep_emp] at hArr
  obtain ⟨hs0, hm1⟩ := store_cell64 (a := p) (m := m) 0#64 (by framecalc using hArr)
  obtain ⟨hs1, hm2⟩ := store_cell64 (a := p + 8#64) (m := storeMem m i64 p 0#64) 0#64
    (by framecalc using hm1)
  obtain ⟨hs2, hm3⟩ := store_cell64 (a := p + 16#64)
    (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) 0#64 (by framecalc using hm2)
  obtain ⟨hs3, hm4⟩ := store_cell64 (a := p + 24#64)
    (m := storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    0#64 (by framecalc using hm3)
  obtain ⟨hs4, hm5⟩ := store_cell64 (a := p + 32#64)
    (m := storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
      i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) (BitVec.ofNat 64 nv) (by framecalc using hm4)
  refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩
  generalize hm5Eq : storeMem (storeMem (storeMem (storeMem (storeMem m i64 p 0#64)
    i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) i64 (p + 32#64)
    (BitVec.ofNat 64 nv) = m5 at hm5 ⊢
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hm5 :
    ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆ R) m5)
  have hSl : FmpzMpolySlot p m1 :=
    ⟨0, 0#64, 0#64, BitVec.ofNat 64 nv, 0, [], [], Nat.le_refl _, rfl,
      by decide, by simp, by simp only [array64, array, sep_emp]; exact h1⟩
  exact withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hSl, h2⟩)

private theorem buchberger_loop1_ideal_append {InGs OutGs : List FmpzMpoly} {nv k : Nat}
    {P' : FmpzMpoly} {kp : Int} (hkIn : k < InGs.length) (hkpNz : kp ≠ 0)
    (hInAll : ∀ x ∈ InGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hOutInv : ∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hP'Nv : P'.nvars = nv) (hP'Can : mpolyIsCanonical P')
    (hkpEq : mpolyScaleSpec kp P' = InGs[k]'hkIn)
    (hEq1 : IdealEquivQ (InGs.take k) OutGs) :
    IdealEquivQ (InGs.take (k + 1)) (OutGs ++ [P']) := by
  rw [List.take_succ_eq_append_getElem hkIn]
  let G := InGs[k]'hkIn
  have hGAll := hInAll G (List.getElem_mem hkIn)
  have hTakeAll : ∀ x ∈ InGs.take k, x.nvars = nv ∧ mpolyIsCanonical x :=
    fun x hx => hInAll x (List.mem_of_mem_take hx)
  have hOutAll : ∀ x ∈ OutGs, x.nvars = nv ∧ mpolyIsCanonical x :=
    fun x hx => ⟨(hOutInv x hx).1, (hOutInv x hx).2.2⟩
  have hOutAll' : ∀ x ∈ OutGs ++ [P'], x.nvars = nv ∧ mpolyIsCanonical x := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact hOutAll x hx'
    · exact ⟨hP'Nv, hP'Can⟩
  constructor
  · intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf' | rfl
    · exact inIdealQ_append_right OutGs P' f ⟨hP'Nv.trans (hTakeAll f hf').1.symm, hP'Can⟩
        (fun x hx => by rw [(hTakeAll f hf').1]; exact hOutAll x hx) (hEq1.1 f hf')
    · have hP'Mem : InIdealQ (OutGs ++ [P']) P' :=
        inIdealQ_mem (OutGs ++ [P']) (by simp) (fun x hx => by rw [hP'Nv]; exact hOutAll' x hx)
      have hScMem := inIdealQ_scale_right (OutGs ++ [P']) kp P' hP'Can
        (fun x hx => by rw [hP'Nv]; exact hOutAll' x hx) hP'Mem
      exact hkpEq ▸ hScMem
  · intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf' | hfEq
    · exact inIdealQ_append_right (InGs.take k) G f
        ⟨hGAll.1.trans (hOutAll f hf').1.symm, hGAll.2⟩
        (fun x hx => by rw [(hOutAll f hf').1]; exact hTakeAll x hx) (hEq1.2 f hf')
    · rw [hfEq]
      have hGMem : InIdealQ (InGs.take k ++ [G]) G :=
        inIdealQ_mem (InGs.take k ++ [G]) (by simp) (by
          intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · rw [hGAll.1]; exact hTakeAll x hx'
          · exact ⟨rfl, hGAll.2⟩)
      exact inIdealQ_of_scale_nz (InGs.take k ++ [G]) kp hkpNz P' G hP'Can hGAll.2 (by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · rw [hP'Nv]; exact hTakeAll x hx'
        · exact ⟨hGAll.1.trans hP'Nv.symm, hGAll.2⟩) hkpEq hGMem

private theorem buchberger_loop1_ideal_skip {InGs OutGs : List FmpzMpoly} {nv k : Nat}
    (hkIn : k < InGs.length)
    (hInAll : ∀ x ∈ InGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hOutInv : ∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hGZero : InGs[k]'hkIn = mpolyZero nv)
    (hEq1 : IdealEquivQ (InGs.take k) OutGs) :
    IdealEquivQ (InGs.take (k + 1)) OutGs := by
  rw [List.take_succ_eq_append_getElem hkIn]
  have hGAll := hInAll (InGs[k]'hkIn) (List.getElem_mem hkIn)
  have hTakeAll : ∀ x ∈ InGs.take k, x.nvars = nv ∧ mpolyIsCanonical x :=
    fun x hx => hInAll x (List.mem_of_mem_take hx)
  have hOutAll : ∀ x ∈ OutGs, x.nvars = nv ∧ mpolyIsCanonical x :=
    fun x hx => ⟨(hOutInv x hx).1, (hOutInv x hx).2.2⟩
  constructor
  · intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf' | rfl
    · exact hEq1.1 f hf'
    · rw [hGZero]; exact inIdealQ_zero OutGs nv hOutAll
  · intro f hf
    exact inIdealQ_append_right (InGs.take k) (InGs[k]'hkIn) f
      ⟨hGAll.1.trans (hOutAll f hf).1.symm, hGAll.2⟩
      (fun x hx => by rw [(hOutAll f hf).1]; exact hTakeAll x hx) (hEq1.2 f hf)

private theorem buchberger_set_prim_core
    {arPtr plPtr dstPtr srcPtr : BitVec 64} {st1 : PoolState} {ar1 : ArenaState}
    {nv : Nat} {Src : FmpzMpoly} {R : Mem 64 → Prop} {m3 : Mem 64}
    {postSet postPrim : Post [i64]} {X : XPost}
    (hst1 : st1.Wf) (har1 : ar1.Wf) (hSrcNv : Src.nvars = nv) (hnv64 : nv < 2 ^ 64)
    (hSrcNz : Src.terms ≠ [])
    (hm3 : (FlintArenaAt arPtr ar1 ⋆ BiPool.At plPtr st1 ⋆
      FmpzMpolySlotCapNv dstPtr nv 0 ⋆ FmpzMpolyAt st1 srcPtr Src ⋆ R) m3)
    (hChain : ∀ m4, (∃ F, (R ⋆ F) m4) →
      fmpzMpolyPrimitivePartInplaceSpec (plPtr, dstPtr, ()) m4 postPrim X →
      postSet (1#64, ()) m4)
    (hOn0 : ∀ st' ar' m', st'.Wf → st1.Extends st' → ar'.Wf → ar1.Extends ar' →
      (FlintArenaAt arPtr ar' ⋆ BiPool.At plPtr st' ⋆
       FmpzMpolySlot dstPtr ⋆ FmpzMpolyAt st' srcPtr Src ⋆ R) m' →
      postSet (0#64, ()) m' ∧ postPrim (0#64, ()) m')
    (hOn1 : ∀ st' ar' P' kp m', st'.Wf → st1.Extends st' → ar'.Wf → ar1.Extends ar' →
      P'.nvars = nv → P'.terms ≠ [] → mpolyIsCanonical P' → kp ≠ 0 →
      mpolyScaleSpec kp P' = Src →
      (FlintArenaAt arPtr ar' ⋆ BiPool.At plPtr st' ⋆
       FmpzMpolyAt st' dstPtr P' ⋆ FmpzMpolyAt st' srcPtr Src ⋆ R) m' →
      postPrim (1#64, ()) m') :
    fmpzMpolySetSpec (arPtr, dstPtr, srcPtr, ()) m3 postSet X := by
  obtain ⟨dSl, hmDSl⟩ := withDom_intro (by framecalc using hm3 :
    (FmpzMpolySlotCapNv dstPtr nv 0 ⋆ _) m3)
  obtain ⟨alS, hmAtCapS⟩ := sep_mono_exists
    (fun _ h => fmpzMpolyAt_to_atCap (by rw [hSrcNv]; exact hnv64) h)
    (by framecalc using hmDSl : (FmpzMpolyAt st1 srcPtr Src ⋆ _) m3)
  obtain ⟨dS, hmDS⟩ := withDom_intro hmAtCapS
  have hPtrNe : dstPtr ≠ srcPtr := by
    have hSl0 := withDom_elim (by framecalc using hmDS :
      (WithDom (FmpzMpolySlotCapNv dstPtr nv 0) dSl ⋆ _) m3)
    have hS0 := withDom_elim (by framecalc using hSl0 :
      (WithDom (FmpzMpolyAtCap st1 srcPtr Src alS) dS ⋆ _) m3)
    have h1 := sep_mono (P' := FmpzMpolySlot dstPtr)
      (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h))
      (by framecalc using hS0 : (FmpzMpolySlotCapNv dstPtr nv 0 ⋆ _) m3)
    have h2 := sep_mono (P' := FmpzMpolyAt st1 srcPtr Src) (fun _ h => fmpzMpolyAtCap_to_at h)
      (by framecalc using h1 : (FmpzMpolyAtCap st1 srcPtr Src alS ⋆ _) m3)
    exact fmpzMpolySlot_at_ne (m := m3) (by framecalc using h2)
  have hmPre : (FlintArenaAt arPtr ar1 ⋆
      FmpzMpolyUnaryCapPre st1 dstPtr srcPtr Src nv 0 alS dSl dS ⋆
      (BiPool.At plPtr st1 ⋆ R)) m3 := by
    simp only [FmpzMpolyUnaryCapPre, hPtrNe, ↓reduceIte]; framecalc using hmDS
  refine ⟨st1, ar1, Src, nv, 0, alS, dSl, dS, BiPool.At plPtr st1 ⋆ R, hst1, har1, hmPre, ?_⟩
  intro rcS ar2 alD dSl2 m4 hrcS har2 hExtAr2 _ _
  refine ⟨fun h1S hm4 => ?_, fun h0S hm4 => ?_⟩
  · subst h1S
    simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hPtrNe, ↓reduceIte] at hm4
    refine hChain m4 ⟨_, by framecalc using hm4⟩ ?_
    refine ⟨st1, Src, alD, dSl2,
      FlintArenaAt arPtr ar2 ⋆ WithDom (FmpzMpolyAtCap st1 srcPtr Src alS) dS ⋆ R,
      hst1, by framecalc using hm4, ?_⟩
    intro rcP st2 m5 hrcP hst2 hExtSt2
    refine ⟨fun h1P P' hP'Nv _ hP'Nz ⟨kp, hkpNz, hkpEq⟩ hm5 => ?_, fun h0P hm5 => ?_⟩
    · subst h1P
      have hAtP' := sep_mono (P' := FmpzMpolyAt st2 dstPtr P')
        (fun _ h => fmpzMpolyAtCap_to_at h)
        (withDom_elim (by framecalc using hm5 :
          (WithDom (FmpzMpolyAtCap st2 dstPtr P' alD) dSl2 ⋆ _) m5))
      have hP'Can : mpolyIsCanonical P' := (buchberger_load_nvars_len hAtP').2.1
      have hAtS2 := sep_mono (P' := FmpzMpolyAt st2 srcPtr Src)
        (fun _ h => FmpzMpolyAt.mono hExtSt2 (fmpzMpolyAtCap_to_at h))
        (withDom_elim (by framecalc using hAtP' :
          (WithDom (FmpzMpolyAtCap st1 srcPtr Src alS) dS ⋆ _) m5))
      exact hOn1 st2 ar2 P' kp m5 hst2 hExtSt2 har2 hExtAr2 (hP'Nv.trans hSrcNv)
        (hP'Nz hSrcNz).1 hP'Can hkpNz hkpEq (by framecalc using hAtS2)
    · subst h0P
      have hSl5 := sep_mono (P' := FmpzMpolySlot dstPtr)
        (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h))
        (withDom_elim (by framecalc using hm5 :
          (WithDom (FmpzMpolySlotCapNv dstPtr Src.nvars alD) dSl2 ⋆ _) m5))
      have hAtS2 := sep_mono (P' := FmpzMpolyAt st2 srcPtr Src)
        (fun _ h => FmpzMpolyAt.mono hExtSt2 (fmpzMpolyAtCap_to_at h))
        (withDom_elim (by framecalc using hSl5 :
          (WithDom (FmpzMpolyAtCap st1 srcPtr Src alS) dS ⋆ _) m5))
      exact (hOn0 st2 ar2 m5 hst2 hExtSt2 har2 hExtAr2 (by framecalc using hAtS2)).2
  · subst h0S
    simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hPtrNe, ↓reduceIte] at hm4
    have hSl4 := sep_mono (P' := FmpzMpolySlot dstPtr) (fun _ h => fmpzMpolySlotCap_to_slot h)
      (withDom_elim (by framecalc using hm4 :
        (WithDom (FmpzMpolySlotCap dstPtr alD) dSl2 ⋆ _) m4))
    have hAtS := sep_mono (P' := FmpzMpolyAt st1 srcPtr Src) (fun _ h => fmpzMpolyAtCap_to_at h)
      (withDom_elim (by framecalc using hSl4 :
        (WithDom (FmpzMpolyAtCap st1 srcPtr Src alS) dS ⋆ _) m4))
    exact (hOn0 st1 ar2 m4 hst1 (PoolState.Extends.refl st1) har2 hExtAr2
      (by framecalc using hAtS)).1

private theorem buchberger_absorb_sp_rem {ctxPtr spPtr remPtr : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {dS dR : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m' : Mem 64} (har' : ar'.Wf)
    (hm' : (FlintPolyCtxAt ctxPtr st' ar' ⋆
      WithDom (FmpzMpolySlot spPtr) dS ⋆ WithDom (FmpzMpolySlot remPtr) dR ⋆ R) m') :
    let arF := (ar'.retire dS).retire dR
    arF.Wf ∧ ar'.Extends arF ∧ (FlintPolyCtxAt ctxPtr st' arF ⋆ R) m' := by
  obtain ⟨p', a', hU⟩ := flintPolyCtx_unpack (by framecalc using hm' :
    (FlintPolyCtxAt ctxPtr st' ar' ⋆ _) m')
  have hA1 := arena_absorb_withDom (arPtr := a') (ar := ar') (D := dS) (m := m')
    (by framecalc using hU)
  have hA2 := arena_absorb_withDom (arPtr := a') (ar := ar'.retire dS) (D := dR) (m := m')
    (by framecalc using hA1)
  have hP := mpolyCtxPtrs_pack (by framecalc using hA2 :
    (cell64 ctxPtr p' ⋆ cell64 (ctxPtr + 8#64) a' ⋆ BiPool.At p' st' ⋆
     FlintArenaAt a' ((ar'.retire dS).retire dR) ⋆ _) m')
  have hFC := mpolyCtxPtrs_to_at (by framecalc using hP :
    (MpolyCtxPtrs ctxPtr p' a' st' ((ar'.retire dS).retire dR) ⋆ _) m')
  exact ⟨ArenaState.Wf.retire (ArenaState.Wf.retire har'),
    ArenaState.Extends.trans (ArenaState.Extends.retire ar' dS)
      (ArenaState.Extends.retire _ dR),
    by framecalc using hFC⟩

private theorem buchberger_slots_rejoin {p : BitVec 64} {n : Nat} (hn : 0 < n)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolySlot p ⋆ FmpzMpolySlotsAt (p + 40#64) (n - 1) ⋆ R) m) :
    (FmpzMpolySlotsAt p n ⋆ R) m := by
  cases n with
  | zero => omega
  | succ k => simp only [FmpzMpolySlotsAt, Nat.add_sub_cancel] at hm ⊢; framecalc using hm

private theorem buchberger_out_append_pack {st' : PoolState} {outPtr : BitVec 64}
    {OutGs : List FmpzMpoly} {P' : FmpzMpoly} {maxN : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st' outPtr OutGs ⋆
      FmpzMpolyAt st' (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) P' ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 40#64)
        (maxN - OutGs.length - 1) ⋆ R) m) :
    (FmpzMpolyArrayAt st' outPtr (OutGs ++ [P']) ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * (OutGs ++ [P']).length))
        (maxN - (OutGs ++ [P']).length) ⋆ R) m := by
  have hApp := fmpzMpolyArrayAt_append_one (g := P') (by framecalc using hm :
    (FmpzMpolyArrayAt st' outPtr OutGs ⋆
     FmpzMpolyAt st' (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) P' ⋆ _) m)
  have hSA : outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 40#64 =
      outPtr + BitVec.ofNat 64 (40 * (OutGs ++ [P']).length) := by
    simp only [List.length_append, List.length_singleton]; bv_omega
  have hSL : maxN - OutGs.length - 1 = maxN - (OutGs ++ [P']).length := by simp; omega
  rw [hSA, hSL] at hApp; framecalc using hApp

private theorem buchberger_inlen0_pack {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {InGs : List FmpzMpoly} {maxN : Nat}
    {dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    (hmL : (cell64 outLenPtr 0#64 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
      WithDom (FmpzMpolySlotsAt outPtr maxN) dOut ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) mL) :
    ∃ dO', (FlintPolyCtxAt ctxPtr st ar ⋆
      WithDom (FmpzMpolyArrayAt st outPtr [] ⋆
        FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * 0)) (maxN - 0)) dO' ⋆
      cell64 outLenPtr 0#64 ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) mL := by
  have hmOut : ((FmpzMpolyArrayAt st outPtr [] ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * 0)) (maxN - 0)) ⋆
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ cell64 outLenPtr 0#64 ⋆
       FmpzMpolyArrayAt st inPtr InGs ⋆ R)) mL := by
    simp only [FmpzMpolyArrayAt, Nat.mul_zero, Nat.sub_zero, emp_sep]
    have h0 : outPtr + BitVec.ofNat 64 0 = outPtr := by bv_omega
    rw [h0]
    have hmS := withDom_elim (by framecalc using hmL :
      (WithDom (FmpzMpolySlotsAt outPtr maxN) dOut ⋆ _) mL)
    have hmP := mpolyCtxPtrs_pack (by framecalc using hmS :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr ar ⋆ _) mL)
    framecalc using hmP
  obtain ⟨dO', hmDO⟩ := withDom_intro hmOut
  have hmC := mpolyCtxPtrs_to_at (by framecalc using hmDO :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) mL)
  exact ⟨dO', by framecalc using hmC⟩

private theorem buchberger_loop1_append_spec
    {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr : BitVec 64}
    {st stL : PoolState} {ar ar1 : ArenaState} {nv k : Nat} {maxN : Nat}
    {InGs OutGs : List FmpzMpoly} {wLen : BitVec 64}
    {FG R : Mem 64 → Prop} {ml3 : Mem 64} {postSet postPrim : Post [i64]} {X : XPost}
    (hkIn : k < InGs.length) (hstL : stL.Wf) (hExtL : st.Extends stL)
    (har1 : ar1.Wf) (hArL1 : ar.Extends ar1) (hnv64 : nv < 2 ^ 64)
    (hOutLt : OutGs.length < maxN) (hGNv : (InGs[k]'hkIn).nvars = nv)
    (hGNz : (InGs[k]'hkIn).terms ≠ [])
    (hInAll : ∀ x ∈ InGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hOutInv : ∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hEq1 : IdealEquivQ (InGs.take k) OutGs)
    (hBackG : ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), stL.Extends st' →
      (FmpzMpolyAt st' (inPtr + BitVec.ofNat 64 (40 * k)) (InGs[k]'hkIn) ⋆ FG ⋆ R') m' →
      (FmpzMpolyArrayAt st' inPtr InGs ⋆ R') m')
    (hml3 : (FlintArenaAt arenaPtr ar1 ⋆ BiPool.At poolPtr stL ⋆
      FmpzMpolySlotCapNv (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) nv 0 ⋆
      FmpzMpolyAt stL (inPtr + BitVec.ofNat 64 (40 * k)) (InGs[k]'hkIn) ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      FmpzMpolyArrayAt stL outPtr OutGs ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 40#64)
        (maxN - OutGs.length - 1) ⋆ cell64 outLenPtr wLen ⋆ FG ⋆ R) ml3)
    (hChain : ∀ m4, fmpzMpolyPrimitivePartInplaceSpec
      (poolPtr, outPtr + BitVec.ofNat 64 (40 * OutGs.length), ()) m4 postPrim X →
      postSet (1#64, ()) m4)
    (hOn0 : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ FmpzMpolyArrayAt st' outPtr OutGs ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' →
      postSet (0#64, ()) m' ∧ postPrim (0#64, ()) m')
    (hOn1 : ∀ st2 ar2 P' m5, st2.Wf → st.Extends st2 → ar2.Wf → ar.Extends ar2 →
      (∀ g ∈ OutGs ++ [P'], g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) →
      IdealEquivQ (InGs.take (k + 1)) (OutGs ++ [P']) →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
       FmpzMpolyArrayAt st2 outPtr (OutGs ++ [P']) ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * (OutGs ++ [P']).length))
         (maxN - (OutGs ++ [P']).length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st2 inPtr InGs ⋆ R) m5 →
      postPrim (1#64, ()) m5) :
    fmpzMpolySetSpec (arenaPtr, outPtr + BitVec.ofNat 64 (40 * OutGs.length),
      inPtr + BitVec.ofNat 64 (40 * k), ()) ml3 postSet X := by
  refine buchberger_set_prim_core hstL har1 hGNv hnv64 hGNz
    (R := cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      FmpzMpolyArrayAt stL outPtr OutGs ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 40#64)
        (maxN - OutGs.length - 1) ⋆ cell64 outLenPtr wLen ⋆ FG ⋆ R)
    (by framecalc using hml3)
    (fun m4 _ hPr => hChain m4 hPr)
    (fun st' ar' m' hst' hExt' har' hAr' hm' => by
      have hBI := hBackG st' _ m' hExt' (by framecalc using hm')
      have hOM := fmpzMpolyArrayAt_mono_sep_local hExt'
        (by framecalc using hBI : (FmpzMpolyArrayAt stL outPtr OutGs ⋆ _) m')
      have hSJ := buchberger_slots_rejoin (n := maxN - OutGs.length) (m := m') (by omega)
        (by framecalc using hOM)
      have hCtx := mpolyCtxPtrs_pack (by framecalc using hSJ :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
         BiPool.At poolPtr st' ⋆ FlintArenaAt arenaPtr ar' ⋆ _) m')
      exact hOn0 st' ar' m' hst' (PoolState.Extends.trans hExtL hExt') har'
        (ArenaState.Extends.trans hArL1 hAr') (by framecalc using hCtx))
    (fun st2 ar2 P' kp m5 hst2 hExt2 har2 hAr2 hP'Nv hP'Nz hP'Can hkpNz hkpEq hm5 => by
      have hBI := hBackG st2 _ m5 hExt2 (by framecalc using hm5)
      have hOM := fmpzMpolyArrayAt_mono_sep_local hExt2
        (by framecalc using hBI : (FmpzMpolyArrayAt stL outPtr OutGs ⋆ _) m5)
      have hOA := buchberger_out_append_pack (P' := P') (maxN := maxN) (m := m5)
        (by framecalc using hOM)
      have hCtx := mpolyCtxPtrs_pack (by framecalc using hOA :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
         BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar2 ⋆ _) m5)
      exact hOn1 st2 ar2 P' m5 hst2 (PoolState.Extends.trans hExtL hExt2) har2
        (ArenaState.Extends.trans hArL1 hAr2)
        (fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg' | rfl; exact hOutInv g hg'; exact ⟨hP'Nv, hP'Nz, hP'Can⟩)
        (buchberger_loop1_ideal_append hkIn hkpNz hInAll hOutInv hP'Nv hP'Can hkpEq hEq1)
        (by framecalc using hCtx))

private theorem buchberger_loop2_append_spec
    {ctxPtr p2 a2 outPtr outLenPtr inPtr spPtr remPtr : BitVec 64}
    {st st2 : PoolState} {ar ar3 : ArenaState} {nv i j maxN : Nat}
    {InGs OutJ QsD : List FmpzMpoly} {dDiv : Int} {Rem : FmpzMpoly} {wLen : BitVec 64}
    {dSp2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    {postSet postPrim : Post [i64]} {X : XPost}
    (hij : i < j) (hjOut : j < OutJ.length) (hst2 : st2.Wf) (hExtJ2 : st.Extends st2)
    (har3 : ar3.Wf) (hArJ3 : ar.Extends ar3) (hnv64 : nv < 2 ^ 64)
    (hOutLt : OutJ.length < maxN) (hRemNv : Rem.nvars = nv) (hRemNz : Rem.terms ≠ [])
    (hRemCan : mpolyIsCanonical Rem)
    (hSpNv : (mpolySPoly (OutJ[i]'(Nat.lt_trans hij hjOut)) (OutJ[j]'hjOut)).nvars = nv)
    (hSpCan : mpolyIsCanonical (mpolySPoly (OutJ[i]'(Nat.lt_trans hij hjOut)) (OutJ[j]'hjOut)))
    (hDivSpec : mpolyDivremIdealQSpec dDiv QsD Rem
      (mpolySPoly (OutJ[i]'(Nat.lt_trans hij hjOut)) (OutJ[j]'hjOut)) OutJ)
    (hLeadQs : ∀ lts,
      (mpolySPoly (OutJ[i]'(Nat.lt_trans hij hjOut)) (OutJ[j]'hjOut)).terms.head? = some lts →
        ∀ p ∈ QsD.zip OutJ, mpolyLeadLe lts.exp (mpolyMul p.1 p.2))
    (hInAll : ∀ x ∈ InGs, x.nvars = nv ∧ mpolyIsCanonical x)
    (hOutJInv : ∀ g ∈ OutJ, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hEqJ : IdealEquivQ InGs OutJ)
    (hPairsJ : ∀ i' j', i' < j' → (j' < j ∨ (j' = j ∧ i' < i)) → PairStrictStdRep OutJ nv i' j')
    (hm3 : (FlintArenaAt a2 ar3 ⋆ BiPool.At p2 st2 ⋆
      FmpzMpolySlotCapNv (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) nv 0 ⋆
      FmpzMpolyAt st2 remPtr Rem ⋆ cell64 ctxPtr p2 ⋆ cell64 (ctxPtr + 8#64) a2 ⋆
      WithDom (FmpzMpolySlot spPtr) dSp2 ⋆ FmpzMpolyArrayAt st2 outPtr OutJ ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 40#64)
        (maxN - OutJ.length - 1) ⋆ cell64 outLenPtr wLen ⋆
      FmpzMpolyArrayAt st2 inPtr InGs ⋆ R) m3)
    (hChain : ∀ m4, loadVal m4 i64 ctxPtr = some p2 →
      fmpzMpolyPrimitivePartInplaceSpec
        (p2, outPtr + BitVec.ofNat 64 (40 * OutJ.length), ()) m4 postPrim X →
      postSet (1#64, ()) m4)
    (hOn0 : ∀ st' ar' dR' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot spPtr) dSp2 ⋆
       WithDom (FmpzMpolySlot remPtr) dR' ⋆ FmpzMpolyArrayAt st' outPtr OutJ ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) (maxN - OutJ.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' →
      postSet (0#64, ()) m' ∧ postPrim (0#64, ()) m')
    (hOn1 : ∀ st3 ar4 P' dR3 m5, st3.Wf → st.Extends st3 → ar4.Wf → ar.Extends ar4 →
      (∀ g ∈ OutJ ++ [P'], g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) →
      IdealEquivQ InGs (OutJ ++ [P']) →
      (∀ i' j', i' < j' → (j' < j ∨ (j' = j ∧ i' < i + 1)) →
        PairStrictStdRep (OutJ ++ [P']) nv i' j') →
      (FlintPolyCtxAt ctxPtr st3 ar4 ⋆ WithDom (FmpzMpolySlot spPtr) dSp2 ⋆
       WithDom (FmpzMpolySlot remPtr) dR3 ⋆ FmpzMpolyArrayAt st3 outPtr (OutJ ++ [P']) ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * (OutJ ++ [P']).length))
         (maxN - (OutJ ++ [P']).length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st3 inPtr InGs ⋆ R) m5 →
      postPrim (1#64, ()) m5) :
    fmpzMpolySetSpec (a2, outPtr + BitVec.ofNat 64 (40 * OutJ.length), remPtr, ()) m3 postSet X :=
  buchberger_set_prim_core hst2 har3 hRemNv hnv64 hRemNz
    (R := cell64 ctxPtr p2 ⋆ cell64 (ctxPtr + 8#64) a2 ⋆ WithDom (FmpzMpolySlot spPtr) dSp2 ⋆
      FmpzMpolyArrayAt st2 outPtr OutJ ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 40#64)
        (maxN - OutJ.length - 1) ⋆ cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st2 inPtr InGs ⋆ R)
    (by framecalc using hm3)
    (fun m4 ⟨_, hR4⟩ hPr =>
      hChain m4 (loadVal_cell64 (by simp only [sep_assoc] at hR4; exact hR4)) hPr)
    (fun st' ar' m' hst' hExt' har' hAr' hm' => by
      obtain ⟨dR', hmDR'⟩ := withDom_intro (sep_mono (P' := FmpzMpolySlot remPtr)
        (fun _ h => fmpzMpolyAt_to_slot_local (by rw [hRemNv]; exact hnv64) h)
        (by framecalc using hm' : (FmpzMpolyAt st' remPtr Rem ⋆ _) m'))
      have hOM := fmpzMpolyArrayAt_mono_sep_local hExt'
        (by framecalc using hmDR' : (FmpzMpolyArrayAt st2 outPtr OutJ ⋆ _) m')
      have hIM := fmpzMpolyArrayAt_mono_sep_local hExt'
        (by framecalc using hOM : (FmpzMpolyArrayAt st2 inPtr InGs ⋆ _) m')
      have hSJ := buchberger_slots_rejoin (n := maxN - OutJ.length) (m := m') (by omega)
        (by framecalc using hIM)
      have hP' := mpolyCtxPtrs_pack (by framecalc using hSJ :
        (cell64 ctxPtr p2 ⋆ cell64 (ctxPtr + 8#64) a2 ⋆ BiPool.At p2 st' ⋆
         FlintArenaAt a2 ar' ⋆ _) m')
      have hFC' := mpolyCtxPtrs_to_at (by framecalc using hP' :
        (MpolyCtxPtrs ctxPtr p2 a2 st' ar' ⋆ _) m')
      exact hOn0 st' ar' dR' m' hst' (PoolState.Extends.trans hExtJ2 hExt') har'
        (ArenaState.Extends.trans hArJ3 hAr') (by framecalc using hFC'))
    (fun st3 ar4 P' kp m5 hst3 hExt3 har4 hAr4 hP'Nv hP'Nz hP'Can hkpNz hkpEq hm5 => by
      obtain ⟨dR3, hmDR3⟩ := withDom_intro (sep_mono (P' := FmpzMpolySlot remPtr)
        (fun _ h => fmpzMpolyAt_to_slot_local (by rw [hRemNv]; exact hnv64) h)
        (by framecalc using hm5 : (FmpzMpolyAt st3 remPtr Rem ⋆ _) m5))
      have hOM := fmpzMpolyArrayAt_mono_sep_local hExt3
        (by framecalc using hmDR3 : (FmpzMpolyArrayAt st2 outPtr OutJ ⋆ _) m5)
      have hIM := fmpzMpolyArrayAt_mono_sep_local hExt3
        (by framecalc using hOM : (FmpzMpolyArrayAt st2 inPtr InGs ⋆ _) m5)
      have hOA := buchberger_out_append_pack (P' := P') (maxN := maxN) (m := m5)
        (by framecalc using hIM)
      have hP5 := mpolyCtxPtrs_pack (by framecalc using hOA :
        (cell64 ctxPtr p2 ⋆ cell64 (ctxPtr + 8#64) a2 ⋆ BiPool.At p2 st3 ⋆
         FlintArenaAt a2 ar4 ⋆ _) m5)
      have hFC5 := mpolyCtxPtrs_to_at (by framecalc using hP5 :
        (MpolyCtxPtrs ctxPtr p2 a2 st3 ar4 ⋆ _) m5)
      have hOutAll : ∀ x ∈ OutJ, x.nvars = nv ∧ mpolyIsCanonical x :=
        fun x hx => ⟨(hOutJInv x hx).1, (hOutJInv x hx).2.2⟩
      exact hOn1 st3 ar4 P' dR3 m5 hst3 (PoolState.Extends.trans hExtJ2 hExt3) har4
        (ArenaState.Extends.trans hArJ3 hAr4)
        (fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg' | rfl; exact hOutJInv g hg'; exact ⟨hP'Nv, hP'Nz, hP'Can⟩)
        (idealEquivQ_append_of_mem hInAll hOutAll ⟨hP'Nv, hP'Can⟩ hEqJ
          (inIdealQ_of_scale_nz OutJ kp hkpNz P' Rem hP'Can hRemCan
            (fun x hx => by rw [hP'Nv]; exact hOutAll x hx) hkpEq
            (inIdealQ_rem_of_divremIdealQ OutJ nv hSpNv hSpCan hOutAll
              (inIdealQ_spoly OutJ nv (List.getElem_mem (Nat.lt_trans hij hjOut))
                (List.getElem_mem hjOut) hOutAll) hDivSpec)))
        (fun i' j' hi'j' hCond => by
          rcases hCond with hlt | ⟨hjEq, hle⟩
          · exact pairStrictStdRep_append OutJ nv i' j' P' hOutAll ⟨hP'Nv, hP'Can⟩
              (hPairsJ i' j' hi'j' (Or.inl hlt))
          · subst j'
            by_cases hiEq : i' = i
            · subst i'
              exact divrem_append_pairStrictStdRep OutJ nv i j (Nat.lt_trans hij hjOut) hjOut
                hOutAll hP'Nv hP'Can hkpEq hDivSpec hLeadQs
            · exact pairStrictStdRep_append OutJ nv i' j P' hOutAll ⟨hP'Nv, hP'Can⟩
                (hPairsJ i' j hi'j' (Or.inr ⟨rfl, by omega⟩)))
        (by framecalc using hFC5))

private theorem buchberger_alloc_pair_spec
    {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr : BitVec 64}
    {stL : PoolState} {ar arL : ArenaState} {maxN : Nat}
    {InGs OutGs : List FmpzMpoly} {wLen : BitVec 64} {R : Mem 64 → Prop} {ml : Mem 64}
    {post1 : Post [i64]} {post2 : BitVec 64 → Post [i64]} {X : XPost}
    (harL : arL.Wf) (hArL : ar.Extends arL)
    (hmUnp0 : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
      FlintArenaAt arenaPtr arL ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) ml)
    (hChain : ∀ spPtr mSp,
      fmpzPolyArenaAllocSpec (arenaPtr, 40, ()) mSp (post2 spPtr) X → post1 (spPtr, ()) mSp)
    (hOnOom : ∀ spPtr remPtr arF mRem, (spPtr = 0#64 ∨ remPtr = 0#64) →
      arF.Wf → ar.Extends arF →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arF ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) mRem →
      post2 spPtr (remPtr, ()) mRem)
    (hOnBoth : ∀ spPtr remPtr arB mRem, spPtr ≠ 0#64 → remPtr ≠ 0#64 →
      arB.Wf → ar.Extends arB →
      (region spPtr 40 ⋆ region remPtr 40 ⋆
       cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
       FlintArenaAt arenaPtr arB ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) mRem →
      post2 spPtr (remPtr, ()) mRem) :
    fmpzPolyArenaAllocSpec (arenaPtr, 40, ()) ml post1 X := by
  have h40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
      else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
  refine ⟨arL, _, harL, by framecalc using hmUnp0, ?_⟩
  dsimp only; intro spPtr mSp hAlSp
  refine hChain spPtr mSp ?_
  rcases hAlSp with ⟨rfl, hmSp⟩ | ⟨_, hSpNe, _, harA, hExtA, hmSp⟩
  · refine ⟨arL, _, harL, by framecalc using hmSp, ?_⟩
    dsimp only; intro remPtr mRem hAlRem
    rcases hAlRem with ⟨rfl, hmRem⟩ | ⟨_, _, _, harB, hExtB, hmRem⟩
    · have hC := mpolyCtxPtrs_pack (by framecalc using hmRem :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr arL ⋆ _) mRem)
      exact hOnOom 0#64 0#64 arL mRem (Or.inl rfl) harL hArL (by framecalc using hC)
    · rw [h40] at harB hExtB hmRem; let arB0 := arL.bump 40
      obtain ⟨dR0, hmDR0⟩ := withDom_intro (by framecalc using hmRem :
        (region remPtr 40 ⋆ _) mRem)
      have hmAbs := arena_absorb_withDom (arPtr := arenaPtr) (ar := arB0) (D := dR0)
        (m := mRem) (by framecalc using hmDR0)
      have hC := mpolyCtxPtrs_pack (by framecalc using hmAbs :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr (arB0.retire dR0) ⋆ _) mRem)
      exact hOnOom 0#64 remPtr (arB0.retire dR0) mRem (Or.inl rfl)
        (ArenaState.Wf.retire harB) (ArenaState.Extends.trans
          (ArenaState.Extends.trans hArL hExtB) (ArenaState.Extends.retire arB0 dR0))
        (by framecalc using hC)
  · rw [h40] at harA hExtA hmSp; let arA := arL.bump 40
    have hArA := ArenaState.Extends.trans hArL hExtA
    refine ⟨arA, _, harA, by framecalc using hmSp, ?_⟩
    dsimp only; intro remPtr mRem hAlRem
    rcases hAlRem with ⟨rfl, hmRem⟩ | ⟨_, hRemNe, _, harB, hExtB, hmRem⟩
    · obtain ⟨dSp0, hmDSp0⟩ := withDom_intro (by framecalc using hmRem :
        (region spPtr 40 ⋆ _) mRem)
      have hmAbs := arena_absorb_withDom (arPtr := arenaPtr) (ar := arA) (D := dSp0)
        (m := mRem) (by framecalc using hmDSp0)
      have hC := mpolyCtxPtrs_pack (by framecalc using hmAbs :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr (arA.retire dSp0) ⋆ _) mRem)
      exact hOnOom spPtr 0#64 (arA.retire dSp0) mRem (Or.inr rfl)
        (ArenaState.Wf.retire harA)
        (ArenaState.Extends.trans hArA (ArenaState.Extends.retire arA dSp0))
        (by framecalc using hC)
    · rw [h40] at harB hExtB hmRem
      exact hOnBoth spPtr remPtr (arA.bump 40) mRem hSpNe hRemNe harB
        (ArenaState.Extends.trans hArA hExtB) (by framecalc using hmRem)

private theorem buchberger_init_two_slots
    {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr spPtr remPtr : BitVec 64}
    {stL : PoolState} {arB : ArenaState} {nv maxN : Nat}
    {InGs OutGs : List FmpzMpoly} {wLen : BitVec 64} {R : Mem 64 → Prop} {mRem : Mem 64}
    (hmRem : (region spPtr 40 ⋆ region remPtr 40 ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
      FlintArenaAt arenaPtr arB ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) mRem) :
    let m1 := storeMem mRem i64 spPtr 0#64
    let m2 := storeMem m1 i64 (spPtr + 8#64) 0#64
    let m3 := storeMem m2 i64 (spPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (spPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (spPtr + 32#64) (BitVec.ofNat 64 nv)
    let m6 := storeMem m5 i64 remPtr 0#64
    let m7 := storeMem m6 i64 (remPtr + 8#64) 0#64
    let m8 := storeMem m7 i64 (remPtr + 16#64) 0#64
    let m9 := storeMem m8 i64 (remPtr + 24#64) 0#64
    let m10 := storeMem m9 i64 (remPtr + 32#64) (BitVec.ofNat 64 nv)
    storeOk mRem i64 spPtr ∧ storeOk m1 i64 (spPtr + 8#64) ∧ storeOk m2 i64 (spPtr + 16#64) ∧
    storeOk m3 i64 (spPtr + 24#64) ∧ storeOk m4 i64 (spPtr + 32#64) ∧
    storeOk m5 i64 remPtr ∧ storeOk m6 i64 (remPtr + 8#64) ∧ storeOk m7 i64 (remPtr + 16#64) ∧
    storeOk m8 i64 (remPtr + 24#64) ∧ storeOk m9 i64 (remPtr + 32#64) ∧
    ∃ dSpI dRemI,
      (FlintPolyCtxAt ctxPtr stL arB ⋆ WithDom (FmpzMpolySlot spPtr) dSpI ⋆
       WithDom (FmpzMpolySlot remPtr) dRemI ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) m10 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, dSpI, hmSpS⟩ := buchberger_region40_init_slot (nv := nv)
    (m := mRem) (by framecalc using hmRem : (region spPtr 40 ⋆ _) mRem)
  refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩
  generalize hm5Eq : storeMem (storeMem (storeMem (storeMem (storeMem mRem i64 spPtr 0#64)
    i64 (spPtr + 8#64) 0#64) i64 (spPtr + 16#64) 0#64) i64 (spPtr + 24#64) 0#64)
    i64 (spPtr + 32#64) (BitVec.ofNat 64 nv) = m5 at hmSpS ⊢
  obtain ⟨hr0, hr1, hr2, hr3, hr4, dRemI, hmRemS⟩ := buchberger_region40_init_slot (nv := nv)
    (m := m5) (by framecalc using hmSpS : (region remPtr 40 ⋆ _) m5)
  refine ⟨hr0, hr1, hr2, hr3, hr4, dSpI, dRemI, ?_⟩
  generalize hm10Eq : storeMem (storeMem (storeMem (storeMem (storeMem m5 i64 remPtr 0#64)
    i64 (remPtr + 8#64) 0#64) i64 (remPtr + 16#64) 0#64) i64 (remPtr + 24#64) 0#64)
    i64 (remPtr + 32#64) (BitVec.ofNat 64 nv) = m10 at hmRemS ⊢
  have hP := mpolyCtxPtrs_pack (by framecalc using hmRemS :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
     BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arB ⋆ _) m10)
  have hFC := mpolyCtxPtrs_to_at (by framecalc using hP :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arB ⋆ _) m10)
  framecalc using hFC

private theorem buchberger_disjoint_spoly_prep
    {stJ : PoolState} {outPtr : BitVec 64} {OutJ : List FmpzMpoly} {i j nv : Nat}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hij : i < j) (hjOut : j < OutJ.length) (hnv64 : nv < 2 ^ 64)
    (hOutJInv : ∀ g ∈ OutJ, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hmJ : (FmpzMpolyArrayAt stJ outPtr OutJ ⋆ R) mJ) :
    ∃ (eI eJ : BitVec 64) (lti ltj : MpolyTerm) (F2 : Mem 64 → Prop),
      (OutJ[i]'(Nat.lt_trans hij hjOut)).terms.head? = some lti ∧
      (OutJ[j]'hjOut).terms.head? = some ltj ∧
      (mpolySPoly (OutJ[i]'(Nat.lt_trans hij hjOut)) (OutJ[j]'hjOut)).nvars = nv ∧
      loadVal mJ i64 (outPtr + BitVec.ofNat 64 (40 * i) + 8#64) = some eI ∧
      loadVal mJ i64 (outPtr + BitVec.ofNat 64 (40 * j) + 8#64) = some eJ ∧
      (∀ (Q : Post [i64]) (X : XPost),
        Q (if mpolyExpDisjoint lti.exp ltj.exp then 1#64 else 0#64, ()) mJ →
        mpolyExpDisjointSpec (eI, eJ, BitVec.ofNat 64 nv, ()) mJ Q X) ∧
      (FmpzMpolyAt stJ (outPtr + BitVec.ofNat 64 (40 * i)) (OutJ[i]'(Nat.lt_trans hij hjOut)) ⋆
       FmpzMpolyAt stJ (outPtr + BitVec.ofNat 64 (40 * j)) (OutJ[j]'hjOut) ⋆ F2 ⋆ R) mJ ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), stJ.Extends st' →
        (FmpzMpolyAt st' (outPtr + BitVec.ofNat 64 (40 * i)) (OutJ[i]'(Nat.lt_trans hij hjOut)) ⋆
         FmpzMpolyAt st' (outPtr + BitVec.ofNat 64 (40 * j)) (OutJ[j]'hjOut) ⋆ F2 ⋆ R') m' →
        (FmpzMpolyArrayAt st' outPtr OutJ ⋆ R') m' := by
  have hiOutJ := Nat.lt_trans hij hjOut
  let Gi := OutJ[i]'hiOutJ; let Gj := OutJ[j]'hjOut
  have hGiInv := hOutJInv Gi (List.getElem_mem hiOutJ)
  have hGjInv := hOutJInv Gj (List.getElem_mem hjOut)
  obtain ⟨lti, ri, hTi⟩ := List.exists_cons_of_ne_nil hGiInv.2.1
  obtain ⟨ltj, rj, hTj⟩ := List.exists_cons_of_ne_nil hGjInv.2.1
  obtain ⟨F2, hF2, hBack2⟩ := fmpzMpolyArrayAt_split_two hij hjOut hmJ
  obtain ⟨eI, FI, hLtiLen, hLtiU32, hldEI, hOptI, hReI⟩ :=
    fmpzMpolyAt_leadExp_split hTi (by framecalc using hF2 :
      (FmpzMpolyAt stJ (outPtr + BitVec.ofNat 64 (40 * i)) Gi ⋆ _) mJ)
  obtain ⟨eJ, FJ, hLtjLen, hLtjU32, hldEJ, hOptJ, hReJ⟩ :=
    fmpzMpolyAt_leadExp_split hTj (by framecalc using hOptI :
      (FmpzMpolyAt stJ (outPtr + BitVec.ofNat 64 (40 * j)) Gj ⋆ _) mJ)
  have hnvBv : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
  have hSpNv : (mpolySPoly Gi Gj).nvars = nv := by
    simp [mpolySPoly, hTi, hTj, gbMulTerm, mpolySub, mpolyCanon, hGiInv.1]
  refine ⟨eI, eJ, lti, ltj, F2, by rw [hTi]; rfl, by rw [hTj]; rfl, hSpNv, hldEI, hldEJ,
    fun Q X hQ => ?_, hF2, hBack2⟩
  refine ⟨lti.exp, ltj.exp, _, by rw [hnvBv, hLtiLen, hGiInv.1],
    by rw [hnvBv, hLtjLen, hGjInv.1], hLtiU32, hLtjU32,
    by rw [hnvBv]; have hOJ := hOptJ; rw [hGiInv.1, hGjInv.1] at hOJ; framecalc using hOJ, hQ⟩

private theorem buchberger_init_loop1_state
    {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {nv maxN : Nat} {InGs : List FmpzMpoly}
    {wLen : BitVec 64} {dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hInPos : 0 < InGs.length) (hIn0Nv : (InGs[0]'hInPos).nvars = nv)
    (hmCtx : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolySlotsAt outPtr maxN) dOut ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) m) :
    loadVal m i64 (inPtr + 32#64) = some (BitVec.ofNat 64 nv) ∧
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ FmpzMpolyArrayAt st outPtr [] ⋆
     FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * 0)) (maxN - 0) ⋆
     cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) m := by
  obtain ⟨F0, hF0, _⟩ := fmpzMpolyArrayAt_split_one (k := 0) hInPos
    (by framecalc using hmCtx : (FmpzMpolyArrayAt st inPtr InGs ⋆ _) m)
  have h0i : inPtr + BitVec.ofNat 64 0 = inPtr := by bv_omega
  simp only [Nat.mul_zero, h0i] at hF0
  have hld := (buchberger_load_nvars_len (by framecalc using hF0 :
    (FmpzMpolyAt st inPtr (InGs[0]'hInPos) ⋆ _) m)).2.2.1
  rw [hIn0Nv] at hld
  refine ⟨hld, ?_⟩
  simp only [FmpzMpolyArrayAt, Nat.mul_zero, Nat.sub_zero]
  have h0o : outPtr + BitVec.ofNat 64 0 = outPtr := by bv_omega
  rw [h0o]
  have hmS := withDom_elim (by framecalc using hmCtx :
    (WithDom (FmpzMpolySlotsAt outPtr maxN) dOut ⋆ _) m)
  have hmP := mpolyCtxPtrs_pack (by framecalc using hmS :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar ⋆ _) m)
  simp only [sep_emp]; framecalc using hmP

private theorem buchberger_ret0_collapse
    {ctxPtr outPtr outLenPtr inPtr : BitVec 64} {st' : PoolState} {ar' : ArenaState}
    {InGs OutGs : List FmpzMpoly} {maxN : Nat} {wLen : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    (hle : OutGs.length ≤ maxN) (hnvG : ∀ g ∈ OutGs, g.nvars < 2 ^ 64)
    (hm' : (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyArrayAt st' outPtr OutGs ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') :
    ∃ dO', (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlotsAt outPtr maxN) dO' ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' := by
  have hc := fmpzMpolyArrayAt_slots_collapse hle hnvG (by framecalc using hm' :
    (FmpzMpolyArrayAt st' outPtr OutGs ⋆
     FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) (maxN - OutGs.length) ⋆ _) m')
  obtain ⟨dO', hmDO⟩ := withDom_intro (by framecalc using hc :
    (FmpzMpolySlotsAt outPtr maxN ⋆ _) m')
  exact ⟨dO', by framecalc using hmDO⟩

private theorem buchberger_pairs_step {Out : List FmpzMpoly} {nv i j : Nat}
    (hPairs : ∀ i' j', i' < j' → (j' < j ∨ (j' = j ∧ i' < i)) → PairStrictStdRep Out nv i' j')
    (hCur : PairStrictStdRep Out nv i j) :
    ∀ i' j', i' < j' → (j' < j ∨ (j' = j ∧ i' < i + 1)) → PairStrictStdRep Out nv i' j' := by
  intro i' j' hi'j' hCond
  rcases hCond with hlt | ⟨hjEq, hle⟩
  · exact hPairs i' j' hi'j' (Or.inl hlt)
  · subst j'
    by_cases hiEq : i' = i
    · subst i'; exact hCur
    · exact hPairs i' j hi'j' (Or.inr ⟨rfl, by omega⟩)

private theorem buchberger_rem_zero_pair {Out : List FmpzMpoly} {nv i j : Nat} {d : Int}
    {Qs : List FmpzMpoly} {Rem : FmpzMpoly}
    (hi : i < Out.length) (hj : j < Out.length) (hRemNv : Rem.nvars = nv)
    (hRemLenLt : Rem.terms.length < 2 ^ 56)
    (hRemZ : (BitVec.ofNat 64 Rem.terms.length).toNat ≤ BitVec.toNat (0 : BitVec 64))
    (hOut : ∀ g ∈ Out, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g)
    (hDiv : mpolyDivremIdealQSpec d Qs Rem (mpolySPoly (Out[i]'hi) (Out[j]'hj)) Out)
    (hLead : ∀ lts, (mpolySPoly (Out[i]'hi) (Out[j]'hj)).terms.head? = some lts →
      ∀ p ∈ Qs.zip Out, mpolyLeadLe lts.exp (mpolyMul p.1 p.2)) :
    PairStrictStdRep Out nv i j := by
  have hNil : Rem.terms = [] := by
    have h0 : (BitVec.ofNat 64 Rem.terms.length).toNat = 0 := by
      have : (0 : BitVec 64).toNat = 0 := rfl; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
    exact List.eq_nil_of_length_eq_zero h0
  have hZ : Rem = mpolyZero nv := by
    cases Rem with | mk rn rts => simp only at hRemNv hNil; subst hRemNv; subst hNil; rfl
  rw [hZ] at hDiv
  exact divrem_zero_pairStrictStdRep Out nv i j Out.length hi hj (Nat.le_refl _)
    (fun g hg => ⟨(hOut g hg).1, (hOut g hg).2.2⟩) (by simpa [List.take_length] using hDiv)
    (by simpa [List.take_length] using hLead)

private theorem buchberger_spoly_zero_pair {Out : List FmpzMpoly} {nv i j : Nat}
    (hi : i < Out.length) (hj : j < Out.length)
    (hSpLenLt : (mpolySPoly (Out[i]'hi) (Out[j]'hj)).terms.length < 2 ^ 56)
    (hSpZ : (BitVec.ofNat 64 (mpolySPoly (Out[i]'hi) (Out[j]'hj)).terms.length).toNat ≤
      BitVec.toNat (0 : BitVec 64))
    (hOut : ∀ g ∈ Out, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) :
    PairStrictStdRep Out nv i j := by
  have hSpNil : (mpolySPoly (Out[i]'hi) (Out[j]'hj)).terms = [] := by
    have h0 : (BitVec.ofNat 64 (mpolySPoly (Out[i]'hi) (Out[j]'hj)).terms.length).toNat = 0 := by
      have : (0 : BitVec 64).toNat = 0 := rfl; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
    exact List.eq_nil_of_length_eq_zero h0
  exact pairStrictStdRep_of_spoly_zero Out nv i j hi hj
    (fun g hg => ⟨(hOut g hg).1, (hOut g hg).2.2⟩) hSpNil

private theorem buchberger_disjoint_pair {Out : List FmpzMpoly} {nv i j : Nat}
    {lti ltj : MpolyTerm} (hi : i < Out.length) (hj : j < Out.length) (hne : i ≠ j)
    (htiH : (Out[i]'hi).terms.head? = some lti) (htjH : (Out[j]'hj).terms.head? = some ltj)
    (hDisjNz : (if mpolyExpDisjoint lti.exp ltj.exp = true then 1#64 else 0#64) ≠ 0)
    (hOut : ∀ g ∈ Out, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) :
    PairStrictStdRep Out nv i j := by
  have hDisjT : mpolyExpDisjoint lti.exp ltj.exp = true := by
    cases hd : mpolyExpDisjoint lti.exp ltj.exp
    · simp [hd] at hDisjNz
    · rfl
  exact pairStrictStdRep_of_disjoint Out nv i j hi hj hne
    (fun g hg => ⟨(hOut g hg).1, (hOut g hg).2.2⟩) htiH htjH hDisjT

private theorem buchberger_inner_exit_pairs {Out : List FmpzMpoly} {nv j i : Nat}
    (hGe : j ≤ i)
    (hPairs : ∀ i' j', i' < j' → (j' < j ∨ (j' = j ∧ i' < i)) → PairStrictStdRep Out nv i' j') :
    ∀ i' j', i' < j' → j' < j + 1 → PairStrictStdRep Out nv i' j' := by
  intro i' j' hi'j' hj'Lt
  by_cases heq : j' = j
  · subst j'; exact hPairs i' j hi'j' (Or.inr ⟨rfl, by omega⟩)
  · exact hPairs i' j' hi'j' (Or.inl (by omega))

private theorem buchberger_retOk_sr_pack {ctxPtr outPtr outLenPtr inPtr spPtr remPtr : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {InGs Out' : List FmpzMpoly} {maxN : Nat}
    {dS dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64} (har' : ar'.Wf)
    (hm' : (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot spPtr) dS ⋆
      WithDom (FmpzMpolySlot remPtr) dR ⋆ FmpzMpolyArrayAt st' outPtr Out' ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length)) (maxN - Out'.length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 Out'.length) ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') :
    ∃ (arF : ArenaState) (dO' : BitVec 64 → Prop), arF.Wf ∧ ar'.Extends arF ∧
      (FlintPolyCtxAt ctxPtr st' arF ⋆
       WithDom (FmpzMpolyArrayAt st' outPtr Out' ⋆
         FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length))
           (maxN - Out'.length)) dO' ⋆
       cell64 outLenPtr (BitVec.ofNat 64 Out'.length) ⋆
       FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' := by
  obtain ⟨hwfF, hExtF, hmF⟩ := buchberger_absorb_sp_rem (m' := m') har' (by framecalc using hm')
  obtain ⟨dO', hmDO⟩ := withDom_intro (by framecalc using hmF :
    ((FmpzMpolyArrayAt st' outPtr Out' ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length))
        (maxN - Out'.length)) ⋆ _) m')
  exact ⟨_, dO', hwfF, hExtF, by framecalc using hmDO⟩

private theorem buchberger_loop2_init_slot {ctxPtr outPtr : BitVec 64}
    {st2 : PoolState} {ar2 : ArenaState} {nv maxN : Nat} {OutJ : List FmpzMpoly}
    {R : Mem 64 → Prop} {m2 : Mem 64} (hnv64 : nv < 2 ^ 64) (har2 : ar2.Wf)
    (hCntJLt : OutJ.length < maxN)
    (hm2 : (FlintPolyCtxAt ctxPtr st2 ar2 ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) (maxN - OutJ.length) ⋆ R) m2) :
    ∃ (p2 a2 : BitVec 64) (ar3 : ArenaState) (m3 : Mem 64),
      ar3.Wf ∧ ar2.Extends ar3 ∧
      storeOk m2 i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 32#64) ∧
      storeOk (storeMem m2 i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 32#64)
        (BitVec.ofNat 64 nv)) i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 24#64) ∧
      storeOk (storeMem (storeMem m2 i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 32#64)
        (BitVec.ofNat 64 nv)) i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 24#64) 0#64)
        i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 16#64) ∧
      m3 = storeMem (storeMem (storeMem m2 i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 32)
        (BitVec.ofNat 64 nv)) i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 24) 0)
        i64 (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 16) 0 ∧
      loadVal m3 i64 (ctxPtr + 8#64) = some a2 ∧
      (FlintArenaAt a2 ar3 ⋆ BiPool.At p2 st2 ⋆
       FmpzMpolySlotCapNv (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) nv 0 ⋆
       cell64 ctxPtr p2 ⋆ cell64 (ctxPtr + 8#64) a2 ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length) + 40#64)
         (maxN - OutJ.length - 1) ⋆ R) m3 := by
  obtain ⟨p2, a2, hm2U⟩ := flintPolyCtx_unpack
    (by framecalc using hm2 : (FlintPolyCtxAt ctxPtr st2 ar2 ⋆ _) m2)
  have hmSl2 := fmpzMpolySlotsAt_split_head (n := maxN - OutJ.length) (by omega)
    (by framecalc using hm2U :
      (FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) (maxN - OutJ.length) ⋆ _) m2)
  obtain ⟨ar3, m3, har3, hExtAr3, hsNv2, hsAl2, hsLn2, hm3Eq, hm3⟩ :=
    mpolySlot_init_nv0 hnv64 har2 (arPtr := a2) (ar := ar2)
      (by framecalc using hmSl2 :
        (FlintArenaAt a2 ar2 ⋆ FmpzMpolySlot (outPtr + BitVec.ofNat 64 (40 * OutJ.length)) ⋆ _) m2)
  exact ⟨p2, a2, ar3, m3, har3, hExtAr3, hsNv2, hsAl2, hsLn2, hm3Eq,
    loadVal_cell64 (by framecalc using hm3), by framecalc using hm3⟩

private theorem buchberger_ret0_sr_pack {ctxPtr outPtr outLenPtr inPtr spPtr remPtr : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {InGs Out' : List FmpzMpoly} {maxN : Nat}
    {wLen : BitVec 64} {dS dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (har' : ar'.Wf) (hle : Out'.length ≤ maxN) (hnvO : ∀ g ∈ Out', g.nvars < 2 ^ 64)
    (hm' : (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot spPtr) dS ⋆
      WithDom (FmpzMpolySlot remPtr) dR ⋆ FmpzMpolyArrayAt st' outPtr Out' ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length)) (maxN - Out'.length) ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') :
    ∃ (arF : ArenaState) (dO' : BitVec 64 → Prop), arF.Wf ∧ ar'.Extends arF ∧
      (FlintPolyCtxAt ctxPtr st' arF ⋆ WithDom (FmpzMpolySlotsAt outPtr maxN) dO' ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' := by
  obtain ⟨hwfF, hExtF, hmF⟩ := buchberger_absorb_sp_rem (m' := m') har' (by framecalc using hm')
  obtain ⟨dO', hmDO⟩ := buchberger_ret0_collapse (m' := m') hle hnvO (by framecalc using hmF)
  exact ⟨_, dO', hwfF, hExtF, hmDO⟩

private theorem buchberger_ret0_col_pack
    {ctxPtr poolPtr arenaPtr outPtr outLenPtr inPtr : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {InGs Out' : List FmpzMpoly} {maxN : Nat}
    {wLen : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    (hle : Out'.length ≤ maxN) (hnvO : ∀ g ∈ Out', g.nvars < 2 ^ 64)
    (hm' : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ FmpzMpolyArrayAt st' outPtr Out' ⋆
      FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length)) (maxN - Out'.length) ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') :
    ∃ dO', (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlotsAt outPtr maxN) dO' ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' := by
  have hC := mpolyCtxPtrs_to_at (by framecalc using hm' :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
  exact buchberger_ret0_collapse hle hnvO (by framecalc using hC)

private def buchbergerLoop2Inv (ctxPtr outPtr outLenPtr inPtr spPtr remPtr wLen : BitVec 64)
    (st : PoolState) (ar : ArenaState) (nv maxN : Nat) (InGs : List FmpzMpoly) (R : Mem 64 → Prop)
    (cnt idx : BitVec 64) (cond : List FmpzMpoly → Nat → Prop) (m : Mem 64) : Prop :=
  ∃ (stO : PoolState) (arO : ArenaState) (OutO : List FmpzMpoly) (dSpO dRemO : BitVec 64 → Prop),
    stO.Wf ∧ st.Extends stO ∧ arO.Wf ∧ ar.Extends arO ∧
    OutO.length = cnt.toNat ∧ OutO.length ≤ maxN ∧ cond OutO idx.toNat ∧
    (∀ g ∈ OutO, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) ∧ IdealEquivQ InGs OutO ∧
    (FlintPolyCtxAt ctxPtr stO arO ⋆ WithDom (FmpzMpolySlot spPtr) dSpO ⋆
     WithDom (FmpzMpolySlot remPtr) dRemO ⋆ FmpzMpolyArrayAt stO outPtr OutO ⋆
     FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutO.length)) (maxN - OutO.length) ⋆
     cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stO inPtr InGs ⋆ R) m

/-! ## 4. Main WP Theorem: `fmpz_mpoly_buchberger_wp` -/

set_option maxHeartbeats 1200000 in
/-- **WP Soundness of `fmpz_mpoly_buchberger` (`<= std3`):**
`fmpz_mpoly_buchberger(ctx, out_gens, out_len, in_gens, in_len, max_gens) -> {0, 1, 2}`:
on `rc ∈ {1, 2}`, certifies `OutGs.length ≤ maxGens.toNat`, every output generator is nonzero
in `nv` variables, and `IdealEquivQ InGs OutGs` (`⟨InGs⟩ = ⟨OutGs⟩` over `ℚ[x_0, ..., x_{nv-1}]`).
-/
theorem fmpz_mpoly_buchberger_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hPrim : Γ.Has "fmpz_mpoly_primitive_part_inplace" fmpzMpolyPrimitivePartInplaceSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDisj : Γ.Has "mpoly_exp_disjoint" mpolyExpDisjointSpec)
    (hSPoly : Γ.Has "fmpz_mpoly_spoly" fmpzMpolySPolySpec)
    (hDiv : Γ.Has "fmpz_mpoly_divrem_ideal_q" fmpzMpolyDivremIdealQSpec) :
    ∀ xs m Q X, fmpzMpolyBuchbergerSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_buchberger.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, outLenPtr, inPtr, inLen, maxGens, ⟨⟩⟩ m Q X
    ⟨st, ar, nv, InGs, wLen, dOut, R, hst, har, hnv56, hInLen, hMaxLt, hInNv, hm, hQ⟩
  have hnv64 : nv < 2 ^ 64 := by omega
  have hInCan : ∀ g ∈ InGs, mpolyIsCanonical g :=
    fmpzMpolyArrayAt_all_can (by framecalc using hm : (FmpzMpolyArrayAt st inPtr InGs ⋆ _) m)
  have hInAll : ∀ g ∈ InGs, g.nvars = nv ∧ mpolyIsCanonical g :=
    fun g hg => ⟨hInNv g hg, hInCan g hg⟩
  have hInLenLt : InGs.length < 2 ^ 64 := by rw [hInLen]; exact BitVec.isLt inLen
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hmCtx)
  have hldPl : loadVal m i64 ctxPtr = some poolPtr :=
    loadVal_cell64 (by framecalc using hmCtx)
  have hRet0Col : ∀ st' ar' OutGs m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      OutGs.length ≤ maxGens.toNat → (∀ g ∈ OutGs, g.nvars < 2 ^ 64) →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ FmpzMpolyArrayAt st' outPtr OutGs ⋆
       FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
         (maxGens.toNat - OutGs.length) ⋆
       cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' OutGs m' hst' hExt' har' hAr' hle hnvG hm' => by
    obtain ⟨dO', hmDO⟩ := buchberger_ret0_col_pack hle hnvG hm'
    exact (hQ 0#64 st' ar' [] dO' m' (Or.inl rfl) hst' hExt' har' hAr').2 rfl hmDO
  dsimp only [Func.wp, fmpz_mpoly_buchberger, fmpz_mpoly_buchberger_body]
  wp_unfold; refine ⟨arenaPtr, hldAr, poolPtr, hldPl, ?_⟩
  fbranch hInZ hInNz
  · have hInNil : InGs = [] := List.eq_nil_of_length_eq_zero (by rw [hInLen, hInZ]; rfl)
    obtain ⟨hstL, hmL⟩ := store_cell64 (a := outLenPtr) (m := m) 0#64 (by framecalc using hmCtx)
    refine ⟨hstL, ?_⟩
    generalize hmLEq : storeMem m i64 outLenPtr 0#64 = mL at hmL ⊢
    obtain ⟨dO', hmC⟩ := buchberger_inlen0_pack (mL := mL) (by framecalc using hmL)
    exact (hQ 1#64 st ar [] dO' mL (Or.inr (Or.inl rfl)) hst (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar)).1 (Or.inl rfl) (Nat.zero_le _) (fun _ h => nomatch h)
      ⟨fun _ h => (by rw [hInNil] at h; cases h), fun _ h => nomatch h⟩
      (fun _ => buchberger_criterion [] nv (fun _ h => nomatch h)
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)))
      (by simpa using hmC)
  · have hInPos : 0 < InGs.length := by
      rw [hInLen]
      exact Nat.pos_of_ne_zero fun h => hInNz (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hldNv0, hmInit⟩ := buchberger_init_loop1_state (m := m) hInPos
      (hInNv _ (List.getElem_mem hInPos)) (by framecalc using hmCtx)
    have h0Addr : inPtr + 0 * 40 + 32 = inPtr + 32#64 := by bv_omega
    rw [h0Addr]; refine ⟨BitVec.ofNat 64 nv, hldNv0, ?_⟩
    fwhile_vars (μ := fun _ k => InGs.length - k.toNat)
      (inv := fun cnt k ml =>
        ∃ (stL : PoolState) (arL : ArenaState) (OutGs : List FmpzMpoly),
          stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
          k.toNat ≤ InGs.length ∧ OutGs.length = cnt.toNat ∧ OutGs.length ≤ maxGens.toNat ∧
          (∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ [] ∧ mpolyIsCanonical g) ∧
          IdealEquivQ (InGs.take k.toNat) OutGs ∧
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ FmpzMpolyArrayAt stL outPtr OutGs ⋆
           FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
             (maxGens.toNat - OutGs.length) ⋆
           cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt stL inPtr InGs ⋆ R) ml)
    · rintro ⟨stL, arL, OutGs, hstL, hExtL, harL, hArL, hkLe, hCntEq, hOutLe, hOutInv, hEq1, hml⟩
      fbranch hkLt hkGe
      · have hkIn : k.toNat < InGs.length := by rw [hInLen]; exact hkLt
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        let G := InGs[k.toNat]'hkIn
        have hGNv : G.nvars = nv := hInNv G (List.getElem_mem hkIn)
        obtain ⟨FG, hFG, hBackG⟩ := fmpzMpolyArrayAt_split_one (k := k.toNat) hkIn
          (by framecalc using hml : (FmpzMpolyArrayAt stL inPtr InGs ⋆ _) ml)
        have hGkAddr : inPtr + k * 40 = inPtr + BitVec.ofNat 64 (40 * k.toNat) := by bv_omega
        obtain ⟨hGLenLt, _, hldGNv, hldGLen⟩ := buchberger_load_nvars_len
          (by framecalc using hFG :
            (FmpzMpolyAt stL (inPtr + BitVec.ofNat 64 (40 * k.toNat)) G ⋆ _) ml)
        rw [hGNv] at hldGNv
        wp_unfold; rw [hGkAddr]; refine ⟨BitVec.ofNat 64 nv, hldGNv, ?_⟩
        fbranch hNvNe hNvEq; · exact absurd rfl hNvNe
        intro J1 hJ1
        wp_unfold; rw [hGkAddr]; refine ⟨BitVec.ofNat 64 G.terms.length, hldGLen, ?_⟩
        fbranch hLenPos hLenZ
        · have hGNz : G.terms ≠ [] := by
            intro hNil; simp only [hNil, List.length_nil,
              show (0#64 : BitVec 64).toNat = 0 from rfl] at hLenPos; omega
          fbranch hFull hRoom
          · exact hRet0Col stL arL OutGs ml hstL hExtL harL hArL hOutLe
              (fun g hg => by rw [(hOutInv g hg).1]; exact hnv64) hml
          · have hCntLt : OutGs.length < maxGens.toNat := by omega
            have hCnt1 : (cnt + 1#64).toNat = OutGs.length + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
            have hOutAddr : outPtr + cnt * 40 =
                outPtr + BitVec.ofNat 64 (40 * OutGs.length) := by rw [hCntEq]; bv_omega
            have hmUnpCtx := mpolyCtxPtrs_unpack (by framecalc using hFG :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
            have hmSl := fmpzMpolySlotsAt_split_head (n := maxGens.toNat - OutGs.length) (by omega)
              (by framecalc using hmUnpCtx :
                (FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
                  (maxGens.toNat - OutGs.length) ⋆ _) ml)
            obtain ⟨ar1, ml3, har1, hExtAr1, hsNv, hsAl, hsLn, hml3Eq, hml3⟩ :=
              mpolySlot_init_nv0 hnv64 harL (arPtr := arenaPtr) (ar := arL)
                (by framecalc using hmSl : (FlintArenaAt arenaPtr arL ⋆
                   FmpzMpolySlot (outPtr + BitVec.ofNat 64 (40 * OutGs.length)) ⋆ _) ml)
            rw [hOutAddr]; refine ⟨hsNv, hsAl, hsLn, ?_⟩
            have hml3Eq' : storeMem (storeMem (storeMem ml i64
                (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 32) (BitVec.ofNat 64 nv))
                i64 (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 24) 0)
                i64 (outPtr + BitVec.ofNat 64 (40 * OutGs.length) + 16) 0 = ml3 := hml3Eq.symm
            rw [hml3Eq']
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine buchberger_loop1_append_spec hkIn hstL hExtL har1
              (ArenaState.Extends.trans hArL hExtAr1) hnv64 hCntLt hGNv hGNz hInAll hOutInv hEq1
              hBackG (by framecalc using hml3)
              (fun ml4 hPr => by
                fbranch hzS hnzS; · exact absurd hzS (by decide)
                wp_unfold; rw [hOutAddr]; exact wp_call_spec hPrim hPr)
              (fun st' ar' m' hst' hExt' har' hAr' hm' =>
                have hQ0 := hRet0Col st' ar' OutGs m' hst' hExt' har' hAr' hOutLe
                  (fun g hg => by rw [(hOutInv g hg).1]; exact hnv64) hm'
                ⟨by fbranch h1 h2; exact hQ0; exact absurd rfl h2,
                 by fbranch h1 h2; exact hQ0; exact absurd rfl h2⟩)
              (fun st2 ar2 P' ml5 hst2 hExt2 har2 hAr2 hInv' hEq' hm5 => by
                fbranch hzP hnzP; · exact absurd hzP (by decide)
                apply hJ1.1 (cnt + 1#64, ()) ml5
                refine hBack (cnt + 1#64) (k + 1#64) ml5 (by omega)
                  ⟨st2, ar2, OutGs ++ [P'], hst2, hExt2, har2, hAr2, by omega, by simp [hCnt1],
                   by simp; omega, hInv', by rw [hk1]; exact hEq', hm5⟩)
        · have hGNil : G.terms = [] := by
            have h0 : (BitVec.ofNat 64 G.terms.length).toNat = 0 := by
              have : (0 : BitVec 64).toNat = 0 := rfl; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
            exact List.eq_nil_of_length_eq_zero h0
          have hGZero : G = mpolyZero nv := by
            cases hG : G with | mk gnv gts =>
              simp only [hG] at hGNv hGNil; simp only [mpolyZero, hGNv, hGNil]
          apply hJ1.1 (cnt, ()) ml
          refine hBack cnt (k + 1#64) ml (by omega)
            ⟨stL, arL, OutGs, hstL, hExtL, harL, hArL, by omega, hCntEq, hOutLe, hOutInv,
             by rw [hk1]; exact buchberger_loop1_ideal_skip hkIn hInAll hOutInv hGZero hEq1, hml⟩
      · have hkEq : k.toNat = InGs.length := by omega
        rw [hkEq, List.take_of_length_le (Nat.le_refl _)] at hEq1
        have hmUnp0 := mpolyCtxPtrs_unpack (by framecalc using hml :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine buchberger_alloc_pair_spec harL hArL (by framecalc using hmUnp0)
          (fun _ _ hSpec => wp_call_spec hAlloc hSpec)
          (fun spPtr remPtr arF mRem hZero harF hArF hmF => by
            have hQ0 := hRet0Col stL arF OutGs mRem hstL hExtL harF hArF hOutLe
              (fun g hg => by rw [(hOutInv g hg).1]; exact hnv64) hmF
            rcases hZero with rfl | rfl
            · fbranch h1 h2; exact hQ0; exact absurd rfl h2
            · fbranch h1 h2; exact hQ0; fbranch h3 h4; exact hQ0; exact absurd rfl h4)
          (fun spPtr remPtr arB mRem hSpNe hRemNe harB hArB hmRem => by
            fbranch h1 h2; · exact absurd h1 hSpNe
            fbranch h3 h4; · exact absurd h3 hRemNe
            obtain ⟨hs0, hs1, hs2, hs3, hs4, hr0, hr1, hr2, hr3, hr4, dSpI, dRemI, hInitFC⟩ :=
              buchberger_init_two_slots (nv := nv) hmRem
            wp_unfold; refine ⟨hs0, hs1, hs2, hs3, hs4, hr0, hr1, hr2, hr3, hr4, ?_⟩
            generalize hmInit2Eq : storeMem (storeMem (storeMem (storeMem (storeMem
              (storeMem (storeMem (storeMem (storeMem (storeMem mRem i64 spPtr 0#64)
                i64 (spPtr + 8#64) 0#64) i64 (spPtr + 16#64) 0#64)
                i64 (spPtr + 24#64) 0#64) i64 (spPtr + 32#64) (BitVec.ofNat 64 nv))
              i64 remPtr 0#64) i64 (remPtr + 8#64) 0#64) i64 (remPtr + 16#64) 0#64)
              i64 (remPtr + 24#64) 0#64) i64 (remPtr + 32#64) (BitVec.ofNat 64 nv) =
              mInit2 at hInitFC ⊢
            have hRet0SR : ∀ st' ar' Out' dS dR m', st'.Wf → st.Extends st' → ar'.Wf →
                ar.Extends ar' → Out'.length ≤ maxGens.toNat → (∀ g ∈ Out', g.nvars < 2 ^ 64) →
                (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot spPtr) dS ⋆
                 WithDom (FmpzMpolySlot remPtr) dR ⋆ FmpzMpolyArrayAt st' outPtr Out' ⋆
                 FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length))
                   (maxGens.toNat - Out'.length) ⋆
                 cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' →
                Q (0#64, ()) m' := fun st' ar' Out' dS dR m' hst' hExt' har' hAr' hle hnvO hm' => by
              obtain ⟨_, dO', hwfF, hExtF, hmDO⟩ := buchberger_ret0_sr_pack har' hle hnvO hm'
              exact (hQ 0#64 st' _ [] dO' m' (Or.inl rfl) hst' hExt' hwfF
                (ArenaState.Extends.trans hAr' hExtF)).2 rfl hmDO
            have hRetOkSR : ∀ (rc : BitVec 64) st' ar' Out' dS dR m', (rc = 1#64 ∨ rc = 2#64) →
                st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → Out'.length ≤ maxGens.toNat →
                (∀ g ∈ Out', g.nvars = nv ∧ g.terms ≠ []) → IdealEquivQ InGs Out' →
                (rc = 1#64 → IsGroebnerBasis Out' nv) →
                (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot spPtr) dS ⋆
                 WithDom (FmpzMpolySlot remPtr) dR ⋆ FmpzMpolyArrayAt st' outPtr Out' ⋆
                 FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * Out'.length))
                   (maxGens.toNat - Out'.length) ⋆
                 cell64 outLenPtr (BitVec.ofNat 64 Out'.length) ⋆
                 FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' → Q (rc, ()) m' :=
              fun rc st' ar' Out' dS dR m' hrc hst' hExt' har' hAr' hle hInv hEq hGB hm' => by
                obtain ⟨_, dO', hwfF, hExtF, hmDO⟩ := buchberger_retOk_sr_pack har' hm'
                exact (hQ rc st' _ Out' dO' m' (Or.inr hrc) hst' hExt' hwfF
                  (ArenaState.Extends.trans hAr' hExtF)).1 hrc hle hInv hEq hGB hmDO
            fwhile_vars (μ := fun _ j => maxGens.toNat - j.toNat)
              (inv := fun cntO j mO => buchbergerLoop2Inv ctxPtr outPtr outLenPtr inPtr spPtr remPtr
                wLen st ar nv maxGens.toNat InGs R cntO j
                (fun OutO jN => ∀ i' j', i' < j' → j' < jN → PairStrictStdRep OutO nv i' j') mO)
            · rintro ⟨stO, arO, OutO, dSpO, dRemO, hstO, hExtO, harO, hArO, hCntO, hOutOLe,
                hPairsO, hOutOInv, hEqO, hmO⟩
              have hBackOuter := hBack
              fbranch hjLt hjGe
              · have hjOutO : j.toNat < OutO.length := by omega
                have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                wp_unfold
                fwhile_vars (μ := fun _ i => j.toNat - i.toNat)
                  (inv := fun cntJ i mJ => buchbergerLoop2Inv ctxPtr outPtr outLenPtr inPtr spPtr
                    remPtr wLen st ar nv maxGens.toNat InGs R cntJ i
                    (fun OutJ iN => j.toNat < OutJ.length ∧ iN ≤ j.toNat ∧
                      ∀ i' j', i' < j' → (j' < j.toNat ∨ (j' = j.toNat ∧ i' < iN)) →
                        PairStrictStdRep OutJ nv i' j') mJ)
                · rintro ⟨stJ, arJ, OutJ, dSpJ, dRemJ, hstJ, hExtJ, harJ, hArJ, hCntJ,
                    hOutJLe, ⟨hjOut, hiLeJ, hPairsJ⟩, hOutJInv, hEqJ, hmJ⟩
                  fbranch hiLt hiGe
                  · have hijLt : i.toNat < j.toNat := hiLt
                    have hiOutJ : i.toNat < OutJ.length := Nat.lt_trans hijLt hjOut
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    let Gi := OutJ[i.toNat]'hiOutJ; let Gj := OutJ[j.toNat]'hjOut
                    have hGiInv := hOutJInv Gi (List.getElem_mem hiOutJ)
                    have hGjInv := hOutJInv Gj (List.getElem_mem hjOut)
                    have hOutJCan : ∀ g ∈ OutJ, g.nvars = nv ∧ mpolyIsCanonical g :=
                      fun g hg => ⟨(hOutJInv g hg).1, (hOutJInv g hg).2.2⟩
                    obtain ⟨eI, eJ, lti, ltj, F2, htiH, htjH, hSpNv, hldEI, hldEJ, hDisjMk, hmRe2,
                        hBack2⟩ :=
                      buchberger_disjoint_spoly_prep hijLt hjOut hnv64 hOutJInv
                        (by framecalc using hmJ : (FmpzMpolyArrayAt stJ outPtr OutJ ⋆ _) mJ)
                    have haI : outPtr + i * 40 = outPtr + BitVec.ofNat 64 (40 * i.toNat) := by
                      bv_omega
                    have haJ : outPtr + j * 40 = outPtr + BitVec.ofNat 64 (40 * j.toNat) := by
                      bv_omega
                    wp_unfold; intro J2 hJ2
                    wp_unfold; rw [haI, haJ]; refine ⟨eI, hldEI, eJ, hldEJ, ?_⟩
                    refine wp_call_spec hDisj (hDisjMk _ _ ?_)
                    fbranch hDisjZ hDisjNz
                    · wp_unfold; rw [haI, haJ]
                      refine wp_call_spec hSPoly ?_; dsimp only [vals, Arg.val]
                      refine ⟨stJ, arJ, Gi, Gj, dSpJ, _, hstJ, harJ,
                        hGiInv.1.trans hGjInv.1.symm, by rw [hGiInv.1]; exact hnv56,
                        by framecalc using hmRe2, ?_⟩
                      dsimp only; intro rcSP st1 ar1 dSp1 m1 hrcSP hst1 hExt1 har1 hExtAr1
                      have hExtJ1 := PoolState.Extends.trans hExtJ hExt1
                      have hArJ1 := ArenaState.Extends.trans hArJ hExtAr1
                      refine ⟨fun h1SP hm1 => ?_, fun h0SP hm1 => ?_⟩
                      · subst h1SP; fbranch hzSP hnzSP; · exact absurd hzSP (by decide)
                        have hm1In := fmpzMpolyArrayAt_mono_sep_local hExt1
                          (by framecalc using hm1 : (FmpzMpolyArrayAt stJ inPtr InGs ⋆ _) m1)
                        have hm1Out := hBack2 st1 _ m1 hExt1 (by framecalc using hm1In)
                        have hSpAt1 : (FmpzMpolyAt st1 spPtr (mpolySPoly Gi Gj) ⋆ _) m1 :=
                          withDom_elim (by framecalc using hm1Out :
                            (WithDom (FmpzMpolyAt st1 spPtr (mpolySPoly Gi Gj)) dSp1 ⋆ _) m1)
                        obtain ⟨hSpLenLt, hSpCan, _, hldSpLen⟩ := buchberger_load_nvars_len hSpAt1
                        intro J3 hJ3
                        wp_unfold; refine ⟨BitVec.ofNat 64 (mpolySPoly Gi Gj).terms.length,
                          hldSpLen, ?_⟩
                        fbranch hSpPos hSpZ
                        · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                          refine ⟨st1, ar1, mpolySPoly Gi Gj, OutJ, 0#64, dRemJ, _, hst1, har1,
                            by rw [hSpNv]; exact hnv56, hCntJ,
                            fun g hg => (hOutJInv g hg).1.trans hSpNv.symm,
                            by simp only [Spec.optCell64, show (0 : BitVec 64) = 0#64 from rfl,
                                 ↓reduceIte, sep_emp]; framecalc using hSpAt1, ?_⟩
                          dsimp only
                          intro rcD st2 ar2 dDiv Rem dRem2 m2 hrcD hst2 hExt2 har2 hExtAr2
                          have hExtJ2 := PoolState.Extends.trans hExtJ1 hExt2
                          have hArJ2 := ArenaState.Extends.trans hArJ1 hExtAr2
                          refine ⟨fun h1D ⟨QsD, hDivSpec, hLeadQs⟩ hm2 => ?_, fun h0D hm2 => ?_⟩
                          · subst h1D; fbranch hzD hnzD; · exact absurd hzD (by decide)
                            simp only [optScaleOutAt, show (0 : BitVec 64) = 0#64 from rfl,
                              ↓reduceIte, sep_emp] at hm2
                            have hm2In := fmpzMpolyArrayAt_mono_sep_local hExt2
                              (by framecalc using hm2 : (FmpzMpolyArrayAt st1 inPtr InGs ⋆ _) m2)
                            obtain ⟨dSp2, hm2SpD⟩ := withDom_intro (sep_mono
                              (P' := FmpzMpolySlot spPtr)
                              (fun _ h => fmpzMpolyAt_to_slot_local (by rw [hSpNv]; exact hnv64) h)
                              (by framecalc using hm2In :
                                (FmpzMpolyAt st2 spPtr (mpolySPoly Gi Gj) ⋆ _) m2))
                            have hRemAt2 := withDom_elim (by framecalc using hm2SpD :
                              (WithDom (FmpzMpolyAt st2 remPtr Rem) dRem2 ⋆ _) m2)
                            obtain ⟨hRemLenLt, _, _, hldRemLen⟩ := buchberger_load_nvars_len hRemAt2
                            have hRemNv : Rem.nvars = nv := hDivSpec.2.2.1.trans hSpNv
                            have hRemCan : mpolyIsCanonical Rem := hDivSpec.2.2.2.1
                            intro J4 hJ4
                            wp_unfold; refine ⟨BitVec.ofNat 64 Rem.terms.length, hldRemLen, ?_⟩
                            fbranch hRemPos hRemZ
                            · have hRemNz : Rem.terms ≠ [] := by
                                intro hNil; simp only [hNil, List.length_nil,
                                  show (0#64 : BitVec 64).toNat = 0 from rfl] at hRemPos; omega
                              fbranch hFull2 hRoom2
                              · have hRemSl := withDom_mono_pred
                                  (fun _ h =>
                                    fmpzMpolyAt_to_slot_local (by rw [hRemNv]; exact hnv64) h)
                                  (by framecalc using hm2SpD :
                                    (WithDom (FmpzMpolyAt st2 remPtr Rem) dRem2 ⋆ _) m2)
                                obtain ⟨hstL2, hmL2⟩ := store_cell64 (a := outLenPtr) (m := m2)
                                  cntJ (by framecalc using hRemSl)
                                refine ⟨hstL2, ?_⟩
                                generalize hmL2Eq : storeMem m2 i64 outLenPtr cntJ = mL2 at hmL2 ⊢
                                have hCntJbv : cntJ = BitVec.ofNat 64 OutJ.length := by
                                  rw [hCntJ]; simp
                                rw [hCntJbv] at hmL2
                                exact hRetOkSR 2#64 st2 ar2 OutJ dSp2 dRem2 mL2 (Or.inr rfl)
                                  hst2 hExtJ2 har2 hArJ2 hOutJLe
                                  (fun g hg => ⟨(hOutJInv g hg).1, (hOutJInv g hg).2.1⟩)
                                  hEqJ (fun h => absurd h (by decide)) (by framecalc using hmL2)
                              · have hCntJLt : OutJ.length < maxGens.toNat := by omega
                                have hCntJ1 : (cntJ + 1#64).toNat = OutJ.length + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]; omega
                                have hOutAddr2 : outPtr + cntJ * 40 =
                                    outPtr + BitVec.ofNat 64 (40 * OutJ.length) := by
                                  rw [hCntJ]; bv_omega
                                obtain ⟨p2, a2, ar3, m3, har3, hExtAr3, hsNv2, hsAl2, hsLn2,
                                    hm3Eq, hldAr3, hm3⟩ :=
                                  buchberger_loop2_init_slot hnv64 har2 hCntJLt
                                    (by framecalc using hRemAt2 :
                                      (FlintPolyCtxAt ctxPtr st2 ar2 ⋆
                                       FmpzMpolySlotsAt
                                         (outPtr + BitVec.ofNat 64 (40 * OutJ.length))
                                         (maxGens.toNat - OutJ.length) ⋆ _) m2)
                                rw [hOutAddr2]; refine ⟨hsNv2, hsAl2, hsLn2, ?_⟩
                                rw [← hm3Eq]; refine ⟨a2, hldAr3, ?_⟩
                                refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                                refine buchberger_loop2_append_spec hijLt hjOut hst2 hExtJ2 har3
                                  (ArenaState.Extends.trans hArJ2 hExtAr3) hnv64 hCntJLt hRemNv
                                  hRemNz hRemCan hSpNv hSpCan hDivSpec hLeadQs hInAll hOutJInv hEqJ
                                  hPairsJ (by framecalc using hm3)
                                  (fun m4 hldPl4 hPr => by
                                    fbranch hzS2 hnzS2; · exact absurd hzS2 (by decide)
                                    wp_unfold; rw [hOutAddr2]
                                    exact ⟨p2, hldPl4, wp_call_spec hPrim hPr⟩)
                                  (fun st' ar' dR' m' hst' hExt' har' hAr' hm' =>
                                    have hQ0 := hRet0SR st' ar' OutJ dSp2 dR' m' hst' hExt' har'
                                      hAr' hOutJLe
                                      (fun g hg => by rw [(hOutJInv g hg).1]; exact hnv64) hm'
                                    ⟨by fbranch h1 h2; exact hQ0; exact absurd rfl h2,
                                     by fbranch h1 h2; exact hQ0; exact absurd rfl h2⟩)
                                  (fun st3 ar4 P' dR3 m5 hst3 hExt3 har4 hAr4 hInv' hEq'
                                      hPr' hm5 => by
                                    fbranch hzP2 hnzP2; · exact absurd hzP2 (by decide)
                                    apply hJ4.1 (cntJ + 1#64, ()) m5
                                    apply hJ3.1 (cntJ + 1#64, ()) m5
                                    apply hJ2.1 (cntJ + 1#64, ()) m5
                                    refine hBack (cntJ + 1#64) (i + 1#64) m5 (by omega)
                                      ⟨st3, ar4, OutJ ++ [P'], dSp2, dR3, hst3, hExt3, har4, hAr4,
                                       by simp [hCntJ1], by simp; omega,
                                       ⟨by simp; omega, by omega, by rw [hi1]; exact hPr'⟩,
                                       hInv', hEq', hm5⟩)
                            · have hRemSl := withDom_mono_pred
                                (fun _ h =>
                                  fmpzMpolyAt_to_slot_local (by rw [hRemNv]; exact hnv64) h)
                                (by framecalc using hm2SpD :
                                  (WithDom (FmpzMpolyAt st2 remPtr Rem) dRem2 ⋆ _) m2)
                              have hPairCur := buchberger_rem_zero_pair hiOutJ hjOut hRemNv
                                hRemLenLt hRemZ hOutJInv hDivSpec hLeadQs
                              apply hJ4.1 (cntJ, ()) m2; apply hJ3.1 (cntJ, ()) m2
                              apply hJ2.1 (cntJ, ()) m2
                              refine hBack cntJ (i + 1#64) m2 (by omega)
                                ⟨st2, ar2, OutJ, dSp2, dRem2, hst2, hExtJ2, har2, hArJ2, hCntJ,
                                 hOutJLe, ⟨hjOut, by omega,
                                   by rw [hi1]; exact buchberger_pairs_step hPairsJ hPairCur⟩,
                                 hOutJInv, hEqJ, by framecalc using hRemSl⟩
                          · subst h0D; fbranch hzD hnzD
                            · simp only [Spec.optCell64, show (0 : BitVec 64) = 0#64 from rfl,
                                ↓reduceIte, sep_emp] at hm2
                              have hm2In := fmpzMpolyArrayAt_mono_sep_local hExt2
                                (by framecalc using hm2 : (FmpzMpolyArrayAt st1 inPtr InGs ⋆ _) m2)
                              obtain ⟨dSp2, hm2SpD⟩ := withDom_intro (sep_mono
                                (P' := FmpzMpolySlot spPtr)
                                (fun _ h =>
                                  fmpzMpolyAt_to_slot_local (by rw [hSpNv]; exact hnv64) h)
                                (by framecalc using hm2In :
                                  (FmpzMpolyAt st2 spPtr (mpolySPoly Gi Gj) ⋆ _) m2))
                              exact hRet0SR st2 ar2 OutJ dSp2 dRem2 m2 hst2 hExtJ2 har2 hArJ2
                                hOutJLe (fun g hg => by rw [(hOutJInv g hg).1]; exact hnv64)
                                (by framecalc using hm2SpD)
                            · exact absurd rfl hnzD
                        · have hPairCur := buchberger_spoly_zero_pair hiOutJ hjOut hSpLenLt hSpZ
                            hOutJInv
                          have hSpSl := withDom_mono_pred
                            (fun _ h => fmpzMpolyAt_to_slot_local (by rw [hSpNv]; exact hnv64) h)
                            (by framecalc using hm1Out :
                              (WithDom (FmpzMpolyAt st1 spPtr (mpolySPoly Gi Gj)) dSp1 ⋆ _) m1)
                          apply hJ3.1 (cntJ, ()) m1; apply hJ2.1 (cntJ, ()) m1
                          refine hBack cntJ (i + 1#64) m1 (by omega)
                            ⟨st1, ar1, OutJ, dSp1, dRemJ, hst1, hExtJ1, har1, hArJ1, hCntJ,
                             hOutJLe, ⟨hjOut, by omega,
                               by rw [hi1]; exact buchberger_pairs_step hPairsJ hPairCur⟩,
                             hOutJInv, hEqJ, by framecalc using hSpSl⟩
                      · subst h0SP; fbranch hzSP hnzSP
                        · have hm1In := fmpzMpolyArrayAt_mono_sep_local hExt1
                            (by framecalc using hm1 : (FmpzMpolyArrayAt stJ inPtr InGs ⋆ _) m1)
                          have hm1Out := hBack2 st1 _ m1 hExt1 (by framecalc using hm1In)
                          exact hRet0SR st1 ar1 OutJ dSp1 dRemJ m1 hst1 hExtJ1 har1 hArJ1 hOutJLe
                            (fun g hg => by rw [(hOutJInv g hg).1]; exact hnv64)
                            (by framecalc using hm1Out)
                        · exact absurd rfl hnzSP
                    · have hPairCur := buchberger_disjoint_pair hiOutJ hjOut (by omega) htiH htjH
                        hDisjNz hOutJInv
                      apply hJ2.1 (cntJ, ()) mJ
                      refine hBack cntJ (i + 1#64) mJ (by omega)
                        ⟨stJ, arJ, OutJ, dSpJ, dRemJ, hstJ, hExtJ, harJ, hArJ, hCntJ, hOutJLe,
                         ⟨hjOut, by omega,
                           by rw [hi1]; exact buchberger_pairs_step hPairsJ hPairCur⟩,
                         hOutJInv, hEqJ, hmJ⟩
                  · refine hBackOuter cntJ (j + 1#64) mJ (by omega)
                      ⟨stJ, arJ, OutJ, dSpJ, dRemJ, hstJ, hExtJ, harJ, hArJ, hCntJ, hOutJLe,
                       by rw [hj1]; exact buchberger_inner_exit_pairs hiGe hPairsJ,
                       hOutJInv, hEqJ, hmJ⟩
                · wp_unfold
                  refine hJ cntO 0#64 mO
                    ⟨stO, arO, OutO, dSpO, dRemO, hstO, hExtO, harO, hArO, hCntO, hOutOLe,
                     ⟨hjOutO, Nat.zero_le _, fun i' j' hi'j' hC =>
                       hC.elim (hPairsO i' j' hi'j') (fun h => by simp at h)⟩,
                     hOutOInv, hEqO, hmO⟩
              · obtain ⟨hstL1, hmL1⟩ := store_cell64 (a := outLenPtr) (m := mO) cntO
                  (by framecalc using hmO)
                refine ⟨hstL1, ?_⟩; wp_unfold
                generalize hmL1Eq : storeMem mO i64 outLenPtr cntO = mL1 at hmL1 ⊢
                have hCntObv : cntO = BitVec.ofNat 64 OutO.length := by rw [hCntO]; simp
                rw [hCntObv] at hmL1
                exact hRetOkSR 1#64 stO arO OutO dSpO dRemO mL1 (Or.inl rfl) hstO hExtO harO hArO
                  hOutOLe (fun g hg => ⟨(hOutOInv g hg).1, (hOutOInv g hg).2.1⟩) hEqO
                  (fun _ => buchberger_criterion OutO nv
                    (fun g hg => ⟨(hOutOInv g hg).1, (hOutOInv g hg).2.2, (hOutOInv g hg).2.1⟩)
                    (fun i' j' hi'j' hj' => hPairsO i' j' hi'j' (by omega)))
                  (by framecalc using hmL1)
            · wp_unfold
              refine hJ cnt 1#64 mInit2
                ⟨stL, arB, OutGs, dSpI, dRemI, hstL, hExtL, harB, hArB, hCntEq, hOutLe,
                 fun i' j' hi'j' hj' => by have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; omega,
                 hOutInv, hEq1, hInitFC⟩)
    · wp_unfold
      refine hJ 0#64 0#64 m
        ⟨st, ar, [], hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
         Nat.zero_le _, rfl, Nat.zero_le _, (fun _ h => nomatch h),
         ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, hmInit⟩

#assert_std3 fmpz_mpoly_buchberger_wp

end

end LeanQbe.T.Examples.Flint.Proofs
