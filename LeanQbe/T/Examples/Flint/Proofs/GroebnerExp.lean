/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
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
# FrameCalc WP Proofs for Gröbner Exponent Primitives (`Flint/Proofs/GroebnerExp.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
1. `mpoly_exp_lcm_wp` (`mpoly_exp_lcm` → `mpolyExpLcmSpec`)
2. `mpoly_exp_disjoint_wp` (`mpoly_exp_disjoint` → `mpolyExpDisjointSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec

public section

private theorem mpolyExpDisjoint_iff (a b : MpolyExp) :
    mpolyExpDisjoint a b = true ↔
    a.length = b.length ∧
    ∀ (k : Nat) (h1 : k < a.length) (h2 : k < b.length), a[k]'h1 = 0 ∨ b[k]'h2 = 0 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [mpolyExpDisjoint]
    | cons _ _ => simp [mpolyExpDisjoint]
  | cons x xs ih =>
    cases b with
    | nil => simp [mpolyExpDisjoint]
    | cons y ys =>
      simp only [mpolyExpDisjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ih ys]
      constructor
      · rintro ⟨hxy, hlen, hall⟩
        refine ⟨by simp [hlen], fun k h1 h2 => ?_⟩
        cases k with
        | zero => exact hxy
        | succ k' => exact hall k' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      · rintro ⟨hlen, hall⟩
        refine ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), Nat.succ.inj hlen,
          fun k h1 h2 => hall (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

private theorem mpolyExpLcm_getElem (a b : MpolyExp) (h : a.length = b.length)
    (k : Nat) (hk : k < a.length) :
    (mpolyExpLcm a b)[k]'(by rw [mpolyExpLcm_length a b h]; exact hk) =
    Nat.max (a[k]'hk) (b[k]'(by omega)) := by
  induction a generalizing b k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys (Nat.succ.inj h) k' (Nat.lt_of_succ_lt_succ hk)

theorem mpoly_exp_lcm_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpLcmSpec xs m Q X → Func.wp Γ mpoly_exp_lcm.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨old, ea, eb, R, hlo, hla, hlb, hua, hub, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_lcm, mpoly_exp_lcm_body]
  by_cases hnv0 : nvars.toNat = 0
  · have hea0 : ea = [] := List.eq_nil_of_length_eq_zero (by omega)
    have heb0 : eb = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hold0 : old = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hea0; subst heb0; subst hold0
    fwhile_vars (μ := fun v => nvars.toNat - v.toNat) (inv := fun v ml => v = 0#64 ∧ ml = m)
    · rintro ⟨rfl, rfl⟩
      fbranch hlt hge
      · omega
      · exact hQ ml (by simpa [mpolyExpLcm] using hm)
    · fsteps_straight; exact hJ 0#64 m ⟨rfl, rfl⟩
  · simp only [optExpArrayAt, hnv0, ↓reduceIte] at hm hQ
    fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
      (inv := fun v ml =>
        ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat)
          (hdsLen : dsL.length = nvars.toNat),
          (∀ k, (hk : k < v.toNat) →
            dsL[k]'(by omega) = BitVec.ofNat 32 (Nat.max (ea[k]'(by omega)) (eb[k]'(by omega)))) ∧
          (array (t := i32) dstPtr dsL ⋆
           array (t := i32) aPtr (ea.map (BitVec.ofNat 32)) ⋆
           array (t := i32) bPtr (eb.map (BitVec.ofNat 32)) ⋆ R) ml)
    · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
      fbranch hvlt hvge
      · have hlda : loadVal ml i32 (aPtr + v * 4#64) =
            some ((ea.map (BitVec.ofNat 32))[v.toNat]'(by simp [hla]; omega)) :=
          array32_load_idx (by simp [hla]; omega) (fperm% hml)
        have hldb : loadVal ml i32 (bPtr + v * 4#64) =
            some ((eb.map (BitVec.ofNat 32))[v.toNat]'(by simp [hlb]; omega)) :=
          array32_load_idx (by simp [hlb]; omega) (fperm% hml)
        let av : BitVec 32 := BitVec.ofNat 32 (ea[v.toNat]'(by omega))
        let bv : BitVec 32 := BitVec.ofNat 32 (eb[v.toNat]'(by omega))
        have hav : av.toNat = ea[v.toNat]'(by omega) := by
          simp only [av, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (hua _ (List.getElem_mem _))
        have hbv : bv.toNat = eb[v.toNat]'(by omega) := by
          simp only [bv, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (hub _ (List.getElem_mem _))
        have hlda' : loadVal ml i32 (aPtr + v * 4#64) = some av := by
          simpa only [List.getElem_map] using hlda
        have hldb' : loadVal ml i32 (bPtr + v * 4#64) = some bv := by
          simpa only [List.getElem_map] using hldb
        let mv : BitVec 32 := if bv ≤ av then av else bv
        have hmv : mv = BitVec.ofNat 32 (Nat.max (ea[v.toNat]'(by omega))
            (eb[v.toNat]'(by omega))) := by
          by_cases hge1 : bv ≤ av
          · have hnat : eb[v.toNat]'(by omega) ≤ ea[v.toNat]'(by omega) := by
              have := BitVec.le_def.mp hge1; omega
            simp only [mv, hge1, ↓reduceIte, av, Nat.max_eq_left hnat]
          · have hnat : ea[v.toNat]'(by omega) ≤ eb[v.toNat]'(by omega) := by
              have : ¬ bv.toNat ≤ av.toNat := fun h => hge1 (BitVec.le_def.mpr h)
              omega
            simp only [mv, hge1, ↓reduceIte, bv, Nat.max_eq_right hnat]
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        fsteps_straight; refine ⟨av, hlda', ?_⟩; fsteps_straight; refine ⟨bv, hldb', ?_⟩
        intro Js hJs
        have hJ1 : ∀ (x : Val i32) (ml' : Mem 64), ml' = ml ∧ x = mv → Js.1 (x, ()) ml' := by
          rintro x ml' ⟨rfl, rfl⟩
          apply hJs.1 (mv, ()) ml'
          obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := mv) (by omega)
            (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml')
          fsteps_straight; refine ⟨hst, ?_⟩; fsteps_straight
          refine hBack (v + 1#64) (storeMem ml' i32 (dstPtr + v * 4#64) mv) (by omega)
            ⟨dsL.set v.toNat mv, by omega, by simp [hdsLen], fun k hk => ?_, fperm% hml1⟩
          by_cases hkv : k < v.toNat
          · rw [List.getElem_set_ne (by omega)]; exact hpref k hkv
          · have hkEq : k = v.toNat := by omega
            subst hkEq
            rw [List.getElem_set_self (by rw [List.length_set]; omega), hmv]
        fbranch hgeB hltB
        · exact hJ1 av ml ⟨rfl, by simp [mv, BitVec.le_def.mpr (by omega)]⟩
        · exact hJ1 bv ml ⟨rfl, by
            have hnotge : ¬ bv ≤ av := fun h => by have := BitVec.le_def.mp h; omega
            simp [mv, hnotge]⟩
      · have hveq : v.toNat = nvars.toNat := by omega
        have hdsEq : dsL = (mpolyExpLcm ea eb).map (BitVec.ofNat 32) := by
          apply List.ext_getElem
          · simp [hdsLen, mpolyExpLcm_length ea eb (hla.trans hlb.symm), hla]
          · intro k h1 h2
            rw [hpref k (by omega), List.getElem_map,
              mpolyExpLcm_getElem ea eb (hla.trans hlb.symm) k (by omega)]
        rw [hdsEq] at hml
        exact hQ ml hml
    · fsteps_straight
      exact hJ 0#64 m ⟨old, Nat.zero_le _, hlo, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

theorem mpoly_exp_disjoint_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpDisjointSpec xs m Q X → Func.wp Γ mpoly_exp_disjoint.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, R, hla, hlb, hua, hub, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_disjoint, mpoly_exp_disjoint_body]
  by_cases hnv0 : nvars.toNat = 0
  · have hea0 : ea = [] := List.eq_nil_of_length_eq_zero (by omega)
    have heb0 : eb = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hea0; subst heb0
    fwhile_vars (μ := fun v => nvars.toNat - v.toNat) (inv := fun v ml => v = 0#64 ∧ ml = m)
    · rintro ⟨rfl, rfl⟩
      fbranch hlt hge
      · omega
      · simpa [mpolyExpDisjoint] using hQ
    · fsteps_straight; exact hJ 0#64 m ⟨rfl, rfl⟩
  · simp only [optExpArrayAt, hnv0, ↓reduceIte] at hm
    fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
      (inv := fun v ml =>
        ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
        ∀ k, (hk : k < v.toNat) → ea[k]'(by omega) = 0 ∨ eb[k]'(by omega) = 0)
    · rintro ⟨rfl, hvle, hpref⟩
      fbranch hvlt hvge
      · have hlda : loadVal ml i32 (aPtr + v * 4#64) =
            some ((ea.map (BitVec.ofNat 32))[v.toNat]'(by simp [hla]; omega)) :=
          array32_load_idx (by simp [hla]; omega) (fperm% hm)
        have hldb : loadVal ml i32 (bPtr + v * 4#64) =
            some ((eb.map (BitVec.ofNat 32))[v.toNat]'(by simp [hlb]; omega)) :=
          array32_load_idx (by simp [hlb]; omega) (fperm% hm)
        let av : BitVec 32 := BitVec.ofNat 32 (ea[v.toNat]'(by omega))
        let bv : BitVec 32 := BitVec.ofNat 32 (eb[v.toNat]'(by omega))
        have hav : av.toNat = ea[v.toNat]'(by omega) := by
          simp only [av, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (hua _ (List.getElem_mem _))
        have hbv : bv.toNat = eb[v.toNat]'(by omega) := by
          simp only [bv, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (hub _ (List.getElem_mem _))
        have hlda' : loadVal ml i32 (aPtr + v * 4#64) = some av := by
          simpa only [List.getElem_map] using hlda
        have hldb' : loadVal ml i32 (bPtr + v * 4#64) = some bv := by
          simpa only [List.getElem_map] using hldb
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        intro Js hJs
        have hJ1 : (ea[v.toNat]'(by omega) = 0 ∨ eb[v.toNat]'(by omega) = 0) → Js.1 () ml := by
          intro hdisj
          apply hJs.1 () ml
          fsteps_straight
          refine hBack (v + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
          by_cases hkv : k < v.toNat
          · exact hpref k hkv
          · have hkEq : k = v.toNat := by omega
            subst hkEq
            exact hdisj
        fsteps_straight; refine ⟨av, hlda', ?_⟩
        fbranch haNz haZ
        · fsteps_straight; refine ⟨bv, hldb', ?_⟩
          fbranch hbNz hbZ
          · have hfalse : mpolyExpDisjoint ea eb = false := by
              cases hd : mpolyExpDisjoint ea eb with
              | false => rfl
              | true =>
                have ⟨_, hall⟩ := (mpolyExpDisjoint_iff ea eb).mp hd
                rcases hall v.toNat (by omega) (by omega) with ha0 | hb0
                · have : av = 0#32 := BitVec.eq_of_toNat_eq (by rw [hav, ha0]; rfl)
                  exact absurd this haNz
                · have : bv = 0#32 := BitVec.eq_of_toNat_eq (by rw [hbv, hb0]; rfl)
                  exact absurd this hbNz
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ
            exact hQ
          · exact hJ1 (Or.inr (by rw [← hbv, hbZ]; rfl))
        · exact hJ1 (Or.inl (by rw [← hav, haZ]; rfl))
      · have htrue : mpolyExpDisjoint ea eb = true := by
          rw [mpolyExpDisjoint_iff]
          exact ⟨hla.trans hlb.symm, fun k h1 h2 => hpref k (by omega)⟩
        simp only [htrue, ↓reduceIte] at hQ
        exact hQ
    · fsteps_straight
      exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

#assert_std3 mpoly_exp_lcm_wp
#assert_std3 mpoly_exp_disjoint_wp

end

end LeanQbe.T.Examples.Flint.Proofs
