/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.RurCheck
public import LeanQbe.T.Examples.BRep.Query.Spec.RurCheck
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckMath
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckSignWp
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckD5Wp
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs — Modular Composition & Proof-Carrying RUR Verifier (`Fns 7–13`)
  (`BRep/Query/Proofs/RurCheckWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`fperm`, `framecalc using`, `wp_loop_inv`, `c0_grind`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for Functions `7`–`13` of `BRep/Query/Src/RurCheck.lean`:
7.  `brep_rur_mul_mod_wp`: modular univariate product `(a * b) mod mod`.
8.  `brep_rur_pow_mod_wp`: modular univariate exponentiation `base^exp mod mod`.
9.  `brep_rur_compose_term_mod_wp`: modular sparse term substitution.
10. `brep_rur_compose_poly_mod_wp`: modular sparse multivariate polynomial substitution.
11. `brep_rur_check_eqs_wp`: equation-list modular zero checker.
12. `brep_rur_check_ineqs_wp`: inequality-list exact D5 sign checker.
13. `brep_rur_check_root_wp`: top-level proof-carrying RUR root verifier composing with
    `Flint.Proofs.rur_check_root_sound_rem` via `rur_check_root_sound_from_checks`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Array Monotonicity & Index-Focus Helpers (`VarPow`, `Term`, `Poly`, `Ineq`, `Coords`) -/

private theorem rur_varPowArrayAt_split {p : BitVec 64} :
    ∀ (es : List RurVarPowModel) (i : Nat) (hi : i < es.length),
      RurVarPowArrayAt p es =
        (RurVarPowAt (p + BitVec.ofNat 64 (16 * i)) (es[i]'hi) ⋆
         (RurVarPowArrayAt p (es.take i) ⋆
          RurVarPowArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (es.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | vp :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, RurVarPowArrayAt]
      change (RurVarPowAt p vp ⋆ RurVarPowArrayAt (p + 16#64) rest) m =
        (RurVarPowAt p vp ⋆ (emp ⋆ RurVarPowArrayAt (p + 16#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | vp :: rest, i + 1, hi => by
      have ih := rur_varPowArrayAt_split (p := p + 16#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 16#64 + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 16#64 + BitVec.ofNat 64 (16 * (i + 1)) =
          p + BitVec.ofNat 64 (16 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (RurVarPowAt p vp ⋆ RurVarPowArrayAt (p + 16#64) rest) m =
        (RurVarPowAt (p + BitVec.ofNat 64 (16 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((RurVarPowAt p vp ⋆ RurVarPowArrayAt (p + 16#64) (rest.take i)) ⋆
          RurVarPowArrayAt (p + BitVec.ofNat 64 (16 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem rur_varPowArrayAt_loads {p : BitVec 64} {es : List RurVarPowModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RurVarPowArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let vp := es[k.toNat]'hk
    let q := p + k * (16 : BitVec 64)
    vp.varIdx < 2 ^ 64 ∧ vp.exp < 2 ^ 64 ∧
    loadVal m i64 q = some (BitVec.ofNat 64 vp.varIdx) ∧
    loadVal m i64 (q + 8#64) = some (BitVec.ofNat 64 vp.exp) := by
  dsimp only
  have hptr : p + k * (16 : BitVec 64) = p + BitVec.ofNat 64 (16 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  have hsp := rur_varPowArrayAt_split (p := p) es k.toNat hk
  have hm1 : (RurVarPowAt (p + BitVec.ofNat 64 (16 * k.toNat)) (es[k.toNat]'hk) ⋆
      (RurVarPowArrayAt p (es.take k.toNat) ⋆
       RurVarPowArrayAt (p + BitVec.ofNat 64 (16 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mV, mR, hu, hd, ⟨hv, he, hcells⟩, hmR⟩
  have h0 := sep_iff.mpr ⟨mV, mR, hu, hd, hcells, hmR⟩
  exact ⟨hv, he, loadVal_cell64 (by framecalc using h0), loadVal_cell64 (by framecalc using h0)⟩

private theorem rur_fmpqPolyArrayAt_mono {st st' : PoolState} {p : BitVec 64}
    (hExt : st.Extends st') :
    ∀ (xs : List FmpqPoly) (m : Mem 64), FmpqPolyArrayAt st p xs m → FmpqPolyArrayAt st' p xs m
  | [], _, hm => hm
  | h :: rest, m, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpqPolyAt.mono hExt h1,
      rur_fmpqPolyArrayAt_mono hExt rest m2 h2⟩

private theorem rur_fmpqPolyArrayAt_mono_sep {st st' : PoolState} {p : BitVec 64}
    {xs : List FmpqPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (FmpqPolyArrayAt st p xs ⋆ R) m) :
    (FmpqPolyArrayAt st' p xs ⋆ R) m :=
  rur_sep_lift_l (fun m0 h => rur_fmpqPolyArrayAt_mono hExt xs m0 h) hm

private theorem rur_fmpqPolyArrayAt_split {st : PoolState} {p : BitVec 64} :
    ∀ (xs : List FmpqPoly) (i : Nat) (hi : i < xs.length),
      FmpqPolyArrayAt st p xs =
        (FmpqPolyAt st (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆
         (FmpqPolyArrayAt st p (xs.take i) ⋆
          FmpqPolyArrayAt st (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | h :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, FmpqPolyArrayAt]
      change (FmpqPolyAt st p h ⋆ FmpqPolyArrayAt st (p + 32#64) rest) m =
        (FmpqPolyAt st p h ⋆ (emp ⋆ FmpqPolyArrayAt st (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | h :: rest, i + 1, hi => by
      have ih := rur_fmpqPolyArrayAt_split (st := st) (p := p + 32#64) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (FmpqPolyAt st p h ⋆ FmpqPolyArrayAt st (p + 32#64) rest) m =
        (FmpqPolyAt st (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((FmpqPolyAt st p h ⋆ FmpqPolyArrayAt st (p + 32#64) (rest.take i)) ⋆
          FmpqPolyArrayAt st (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem rur_termAt_mono {st st' : PoolState} {p : BitVec 64} {t : RurTermModel}
    {m : Mem 64} (hExt : st.Extends st') (hm : RurTermAt st p t m) : RurTermAt st' p t m := by
  rcases hm with ⟨ePtr, hlen, hsep⟩
  have h1 := rur_bigRatAtRat_mono_sep hExt
    (by framecalc using hsep : (BigRat.AtRat st p t.coeff ⋆ _) m)
  exact ⟨ePtr, hlen, by fperm h1⟩

private theorem rur_termArrayAt_mono {st st' : PoolState} {p : BitVec 64}
    (hExt : st.Extends st') :
    ∀ (ts : List RurTermModel) (m : Mem 64), RurTermArrayAt st p ts m → RurTermArrayAt st' p ts m
  | [], _, hm => hm
  | t :: rest, m, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_termAt_mono hExt h1,
      rur_termArrayAt_mono hExt rest m2 h2⟩

private theorem rur_termArrayAt_split {st : PoolState} {p : BitVec 64} :
    ∀ (ts : List RurTermModel) (i : Nat) (hi : i < ts.length),
      RurTermArrayAt st p ts =
        (RurTermAt st (p + BitVec.ofNat 64 (32 * i)) (ts[i]'hi) ⋆
         (RurTermArrayAt st p (ts.take i) ⋆
          RurTermArrayAt st (p + BitVec.ofNat 64 (32 * (i + 1))) (ts.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, RurTermArrayAt]
      change (RurTermAt st p t ⋆ RurTermArrayAt st (p + 32#64) rest) m =
        (RurTermAt st p t ⋆ (emp ⋆ RurTermArrayAt st (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | t :: rest, i + 1, hi => by
      have ih := rur_termArrayAt_split (st := st) (p := p + 32#64) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (RurTermAt st p t ⋆ RurTermArrayAt st (p + 32#64) rest) m =
        (RurTermAt st (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((RurTermAt st p t ⋆ RurTermArrayAt st (p + 32#64) (rest.take i)) ⋆
          RurTermArrayAt st (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem rur_polyAt_mono {st st' : PoolState} {p : BitVec 64} {P : RurPolyModel}
    {m : Mem 64} (hExt : st.Extends st') (hm : RurPolyAt st p P m) : RurPolyAt st' p P m := by
  rcases hm with ⟨tPtr, hlen, hsep⟩
  have h1 := rur_sep_lift_l (fun m0 h => rur_termArrayAt_mono hExt P m0 h)
    (by framecalc using hsep : (RurTermArrayAt st tPtr P ⋆ _) m)
  exact ⟨tPtr, hlen, by fperm h1⟩

private theorem rur_polyArrayAt_mono {st st' : PoolState} {p : BitVec 64}
    (hExt : st.Extends st') :
    ∀ (ps : List RurPolyModel) (m : Mem 64), RurPolyArrayAt st p ps m → RurPolyArrayAt st' p ps m
  | [], _, hm => hm
  | P :: rest, m, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_polyAt_mono hExt h1,
      rur_polyArrayAt_mono hExt rest m2 h2⟩

private theorem rur_polyArrayAt_split {st : PoolState} {p : BitVec 64} :
    ∀ (ps : List RurPolyModel) (i : Nat) (hi : i < ps.length),
      RurPolyArrayAt st p ps =
        (RurPolyAt st (p + BitVec.ofNat 64 (16 * i)) (ps[i]'hi) ⋆
         (RurPolyArrayAt st p (ps.take i) ⋆
          RurPolyArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (ps.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | P :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, RurPolyArrayAt]
      change (RurPolyAt st p P ⋆ RurPolyArrayAt st (p + 16#64) rest) m =
        (RurPolyAt st p P ⋆ (emp ⋆ RurPolyArrayAt st (p + 16#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | P :: rest, i + 1, hi => by
      have ih := rur_polyArrayAt_split (st := st) (p := p + 16#64) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 16#64 + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 16#64 + BitVec.ofNat 64 (16 * (i + 1)) =
          p + BitVec.ofNat 64 (16 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (RurPolyAt st p P ⋆ RurPolyArrayAt st (p + 16#64) rest) m =
        (RurPolyAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((RurPolyAt st p P ⋆ RurPolyArrayAt st (p + 16#64) (rest.take i)) ⋆
          RurPolyArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem rur_ineqAt_mono {st st' : PoolState} {p : BitVec 64} {iq : RurIneqModel}
    {m : Mem 64} (hExt : st.Extends st') (hm : RurIneqAt st p iq m) : RurIneqAt st' p iq m := by
  rcases hm with ⟨hk, hsep⟩
  exact ⟨hk, rur_sep_lift_l (fun _ h => rur_polyAt_mono hExt h) hsep⟩

private theorem rur_ineqArrayAt_mono {st st' : PoolState} {p : BitVec 64}
    (hExt : st.Extends st') :
    ∀ (qs : List RurIneqModel) (m : Mem 64), RurIneqArrayAt st p qs m → RurIneqArrayAt st' p qs m
  | [], _, hm => hm
  | iq :: rest, m, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_ineqAt_mono hExt h1,
      rur_ineqArrayAt_mono hExt rest m2 h2⟩

private theorem rur_ineqArrayAt_split {st : PoolState} {p : BitVec 64} :
    ∀ (qs : List RurIneqModel) (i : Nat) (hi : i < qs.length),
      RurIneqArrayAt st p qs =
        (RurIneqAt st (p + BitVec.ofNat 64 (24 * i)) (qs[i]'hi) ⋆
         (RurIneqArrayAt st p (qs.take i) ⋆
          RurIneqArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (qs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | iq :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, RurIneqArrayAt]
      change (RurIneqAt st p iq ⋆ RurIneqArrayAt st (p + 24#64) rest) m =
        (RurIneqAt st p iq ⋆ (emp ⋆ RurIneqArrayAt st (p + 24#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | iq :: rest, i + 1, hi => by
      have ih := rur_ineqArrayAt_split (st := st) (p := p + 24#64) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 24#64 + BitVec.ofNat 64 (24 * i) = p + BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 24#64 + BitVec.ofNat 64 (24 * (i + 1)) =
          p + BitVec.ofNat 64 (24 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (RurIneqAt st p iq ⋆ RurIneqArrayAt st (p + 24#64) rest) m =
        (RurIneqAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((RurIneqAt st p iq ⋆ RurIneqArrayAt st (p + 24#64) (rest.take i)) ⋆
          RurIneqArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem rur_certAt_mono {st st' : PoolState} {p : BitVec 64}
    {eqs : List RurPolyModel} {ineqs : List RurIneqModel} {coords : List FmpqPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : BrepRurCertAt st p eqs ineqs coords m) :
    BrepRurCertAt st' p eqs ineqs coords m := by
  rcases hm with ⟨ep, ip, cp, he, hi, hc, hsep⟩
  have h1 := rur_sep_lift_l (fun m0 h => rur_polyArrayAt_mono hExt eqs m0 h)
    (by framecalc using hsep : (RurPolyArrayAt st ep eqs ⋆ _) m)
  have h2 := rur_sep_lift_l (fun m0 h => rur_ineqArrayAt_mono hExt ineqs m0 h)
    (by framecalc using h1 : (RurIneqArrayAt st ip ineqs ⋆ _) m)
  have h3 := rur_fmpqPolyArrayAt_mono_sep hExt
    (by framecalc using h2 : (FmpqPolyArrayAt st cp coords ⋆ _) m)
  exact ⟨ep, ip, cp, he, hi, hc, by fperm h3⟩

/-! ## 2. Function 7: `brep_rur_mul_mod_wp` -/

public theorem brep_rur_mul_mod_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec) :
    ∀ xs m Q X, brepRurMulModSpec xs m Q X → Func.wp Γ brep_rur_mul_mod.body xs m Q X := by
  dsimp [brep_rur_mul_mod]
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, modPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, A, B, M, allocRes, allocA, allocB, allocM, dRes, dA, dB, dM, R,
     hStWf, hArWf, hResNe, _hMnorm, _hMge2, hm, hQ⟩
  obtain ⟨hALt, hLdALen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hm : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m)
  obtain ⟨hBLt, hLdBLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hm : (WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  have hCapNat : (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + (1 : BitVec 64)).toNat =
      A.length + B.length + 1 := by
    have ha : (BitVec.ofNat 64 A.length).toNat = A.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb : (BitVec.ofNat 64 B.length).toNat = B.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, ha, hb, h1, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆ cell64 ctxPtr poolPtr ⋆
      cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
      WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hm; fperm hm
  unfold Func.wp brep_rur_mul_mod_body; wp_unfold
  refine ⟨BitVec.ofNat 64 A.length, hLdALen, BitVec.ofNat 64 B.length, hLdBLen,
    arenaPtr, loadVal_cell64 (by framecalc using hUnp0), ?_⟩
  apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
  dsimp only; intro prod ar1 m1 hAr1Wf hArExt1 hAlP
  rcases hAlP with ⟨rfl, _, hm1⟩ | ⟨_, hPne, _, hm1⟩
  · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    exact (hQ 0#64 st ar1 allocRes dRes m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf
      hArExt1).2 rfl (by unfold FlintPolyCtxPtrs; framecalc using hm1)
  · wp_unfold; refine ⟨fun h0 => absurd h0 hPne, fun _ => ?_⟩
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar1, A, B,
      (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + (1 : BitVec 64)).toNat, allocA, allocB,
      inRange prod (32 + 8 *
        (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + (1 : BitVec 64)).toNat), dA, dB,
      WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R,
      hStWf, hAr1Wf, by unfold FlintPolyCtxPtrs; framecalc using hm1, ?_⟩
    dsimp only; intro rcMul st2 ar2 alP2 dP2 m2 _ hSt2Wf hStExt2 hAr2Wf hArExt12 _ _
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    constructor
    · intro _ hm2; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
      have hM2 := rur_withDom_atCap_mono_sep hStExt2 (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m2)
      apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st2, ar2, qPolyMul A B, M, allocRes, alP2, allocM, dRes, dP2, dM,
        WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ R,
        hSt2Wf, hAr2Wf, hResNe, by fperm hM2, ?_⟩
      dsimp only; intro rcRem st3 ar3 alRes3 dRes3 m3 _ hSt3Wf hStExt23 hAr3Wf hArExt23 _ _
      have hStExt03 := PoolState.Extends.trans hStExt2 hStExt23
      have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
      constructor
      · intro _ Rp hDiv hm3; wp_unfold
        have hA3 := rur_withDom_atCap_mono_sep hStExt23 (by framecalc using hm3 :
          (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3)
        have hB3 := rur_withDom_atCap_mono_sep hStExt23 (by framecalc using hA3 :
          (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3)
        have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hB3 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
           WithDom (FmpqPolyAtCap st3 prod (qPolyMul A B) alP2) dP2 ⋆ _) m3)
        exact (hQ 1#64 st3 (ar3.retire dP2) alRes3 dRes3 m3 (Or.inr rfl) hSt3Wf hStExt03
          (ArenaState.Wf.retire hAr3Wf)
          (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dP2))).1
          rfl Rp hDiv (by fperm hRet)
      · intro _ hm3; wp_unfold
        have hA3 := rur_withDom_atCap_mono_sep hStExt23 (by framecalc using hm3 :
          (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3)
        have hB3 := rur_withDom_atCap_mono_sep hStExt23 (by framecalc using hA3 :
          (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3)
        have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hB3 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
           WithDom (FmpqPolyAtCap st3 prod (qPolyMul A B) alP2) dP2 ⋆ _) m3)
        exact (hQ 0#64 st3 (ar3.retire dP2) alRes3 dRes3 m3 (Or.inl rfl) hSt3Wf hStExt03
          (ArenaState.Wf.retire hAr3Wf)
          (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dP2))).2
          rfl (by fperm hRet)
    · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hM2 := rur_withDom_atCap_mono_sep hStExt2 (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m2)
      have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hM2 :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
         WithDom (FmpqPolySlotCap prod alP2) dP2 ⋆ _) m2)
      exact (hQ 0#64 st2 (ar2.retire dP2) allocRes dRes m2 (Or.inl rfl) hSt2Wf hStExt2
        (ArenaState.Wf.retire hAr2Wf)
        (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dP2))).2
        rfl (by fperm hRet)

/-! ## 3. Function 8: `brep_rur_pow_mod_wp` -/

public theorem brep_rur_pow_mod_wp (Γ : Env)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hMulMod : Γ.Has "brep_rur_mul_mod" brepRurMulModSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec) :
    ∀ xs m Q X, brepRurPowModSpec xs m Q X → Func.wp Γ brep_rur_pow_mod.body xs m Q X := by
  dsimp [brep_rur_pow_mod]
  rintro ⟨ctxPtr, resPtr, basePtr, exp, modPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, Base, M, allocRes, allocM, dRes, dM, R,
     hStWf, hArWf, hResNe, hMnorm, hMge2, hm, hQ⟩
  obtain ⟨allocB, dB, hmB⟩ := rur_at_to_withDom_atCap
    (by framecalc using hm : (FmpqPolyAt st basePtr Base ⋆ _) m)
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hmB : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m)
  have hMLenNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolyAtCap st basePtr Base allocB) dB ⋆
      WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hmB; fperm hmB
  unfold Func.wp brep_rur_pow_mod_body; wp_unfold
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp0), ?_⟩
  apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val]
  refine ⟨st, ar, allocRes, dRes, _, hStWf, hArWf, by framecalc using hUnp0, ?_⟩
  dsimp only; intro rcOne ar1 alRes1 dRes1 m1 _ hAr1Wf hArExt1 _ _
  constructor
  · intro _ hm1; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    obtain ⟨_, hLdM1⟩ := rur_fmpqPolyAtCap_load_len
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m1)
    refine ⟨BitVec.ofNat 64 M.length, hLdM1, ?_⟩
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar1, _, hAr1Wf, by omega, by omega, by framecalc using hm1, ?_⟩
    dsimp only; intro tmp ar2 m2 hAr2Wf hArExt12 hAlT
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    rcases hAlT with ⟨rfl, _, hm2⟩ | ⟨_, hTne, _, hm2⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st resPtr qPolyOne alRes1) dRes1 ⋆ _) m2)
      have hB := rur_withDom_atCap_to_at (by framecalc using hSl :
        (WithDom (FmpqPolyAtCap st basePtr Base allocB) dB ⋆ _) m2)
      exact (hQ 0#64 st ar2 alRes1 dRes1 m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr2Wf
        hArExt02).2 rfl (by unfold FlintPolyCtxPtrs; framecalc using hB)
    · wp_unfold; refine ⟨fun h0 => absurd h0 hTne, fun _ => ?_⟩
      refine wp_loop_inv
        (fun (k, ()) ml =>
          k.toNat ≤ exp.toNat ∧
          ∃ (stC : PoolState) (arC : ArenaState) (alResC alTmpC : Nat)
            (dResC dTmpC : BitVec 64 → Prop) (Acc : FmpqPoly),
            stC.Wf ∧ st.Extends stC ∧ arC.Wf ∧ ar.Extends arC ∧
            (∃ Qk : FmpqPoly, qPolyDivremSpec Qk Acc (rurPolyPow Base k.toNat) M) ∧
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
             WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
             WithDom (FmpqPolySlotCap tmp alTmpC) dTmpC ⋆
             WithDom (FmpqPolyAtCap stC basePtr Base allocB) dB ⋆
             WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ R) ml)
        (fun (k, ()) _ => exp.toNat - k.toNat)
        (fun _ hJ => by
          wp_unfold
          exact hJ (0#64, ()) m2 ⟨Nat.zero_le _, st, ar2, alRes1,
            (BitVec.ofNat 64 M.length).toNat, dRes1,
            inRange tmp (32 + 8 * (BitVec.ofNat 64 M.length).toNat), qPolyOne,
            hStWf, PoolState.Extends.refl st, hAr2Wf, hArExt02,
            ⟨[], rur_divrem_one hMnorm hMge2⟩, by unfold FlintPolyCtxPtrs; framecalc using hm2⟩)
        (fun _ ⟨k, ⟨⟩⟩ ml ⟨hkLe, stC, arC, alResC, alTmpC, dResC, dTmpC, Acc,
          hStCWf, hStExtC, hArCWf, hArExtC, ⟨Qk, hDivK⟩, hmL⟩ ih => ?_)
      wp_unfold; constructor
      · intro hkLtBv
        have hkLt : k.toNat < exp.toNat := by c0_grind
        apply wp_call_of_spec; apply hMulMod; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, stC, arC, Acc, Base, M, alTmpC, alResC, allocB, allocM,
          dTmpC, dResC, dB, dM, R, hStCWf, hArCWf, hTne, hMnorm, hMge2, by fperm hmL, ?_⟩
        dsimp only; intro rcM st1 ar1 alTmp1 dTmp1 m1 _ hSt1Wf hStExt1 hAr1Wf hArExt1
        have hStExt01 := PoolState.Extends.trans hStExtC hStExt1
        have hArExt01 := ArenaState.Extends.trans hArExtC hArExt1
        constructor
        · intro _ Acc' ⟨Qstep, hDivStep⟩ hm1; wp_unfold
          refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
          have hResSl := rur_withDom_atCap_to_slotCap (by framecalc using hm1 :
            (WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆ _) m1)
          have hResNeT : resPtr ≠ tmp := rur_slotCap_atCap_ne (by framecalc using hResSl :
            (WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
             WithDom (FmpqPolyAtCap st1 tmp Acc' alTmp1) dTmp1 ⋆ _) m1)
          have hUnp1 : (FlintArenaAt arenaPtr ar1 ⋆
              WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
              WithDom (FmpqPolyAtCap st1 tmp Acc' alTmp1) dTmp1 ⋆
              cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st1 ⋆
              WithDom (FmpqPolyAtCap st1 basePtr Base allocB) dB ⋆
              WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R) m1 := by
            unfold FlintPolyCtxPtrs at hResSl; fperm hResSl
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          refine ⟨st1, ar1, Acc', alResC, alTmp1, dResC, dTmp1,
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st1 ⋆
            WithDom (FmpqPolyAtCap st1 basePtr Base allocB) dB ⋆
            WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R,
            hSt1Wf, hAr1Wf, ?_, ?_⟩
          · unfold FmpqPolyUnaryCapPre; simp only [hResNeT, ↓reduceIte]; fperm hUnp1
          · dsimp only; intro rcS ar2 alRes2 dRes2 m2 _ hAr2Wf hArExt2 _ _
            have hArExt02 := ArenaState.Extends.trans hArExt01 hArExt2
            constructor
            · intro _ hm2; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm2
              simp only [hResNeT, ↓reduceIte] at hm2
              have hTmpSl := rur_withDom_atCap_to_slotCap (by framecalc using hm2 :
                (WithDom (FmpqPolyAtCap st1 tmp Acc' alTmp1) dTmp1 ⋆ _) m2)
              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                change (k + 1#64).toNat = k.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := exp.isLt; omega)]
              have hDivNext := rur_divrem_pow_succ hDivK hDivStep
              exact ih (k + 1, ()) m2 (by dsimp only; rw [hk1]; omega)
                ⟨by rw [hk1]; omega, st1, ar2, alRes2, alTmp1, dRes2, dTmp1, Acc',
                 hSt1Wf, hStExt01, hAr2Wf, hArExt02, by rw [hk1]; exact hDivNext,
                 by unfold FlintPolyCtxPtrs; framecalc using hTmpSl⟩
            · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm2
              simp only [hResNeT, ↓reduceIte] at hm2
              have hRet := rur_retire_withDom (by framecalc using hm2 :
                (FlintArenaAt arenaPtr ar2 ⋆
                 WithDom (FmpqPolyAtCap st1 tmp Acc' alTmp1) dTmp1 ⋆ _) m2)
              have hB := rur_withDom_atCap_to_at (by framecalc using hRet :
                (WithDom (FmpqPolyAtCap st1 basePtr Base allocB) dB ⋆ _) m2)
              exact (hQ 0#64 st1 (ar2.retire dTmp1) alRes2 dRes2 m2 (Or.inl rfl) hSt1Wf hStExt01
                (ArenaState.Wf.retire hAr2Wf)
                (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dTmp1))).2
                rfl (by unfold FlintPolyCtxPtrs; framecalc using hB)
        · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hm1 :
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆
             WithDom (FmpqPolySlotCap tmp alTmp1) dTmp1 ⋆ _) m1)
          have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hRet :
            (WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆ _) m1)
          have hB := rur_withDom_atCap_to_at (by framecalc using hSl :
            (WithDom (FmpqPolyAtCap st1 basePtr Base allocB) dB ⋆ _) m1)
          exact (hQ 0#64 st1 (ar1.retire dTmp1) alResC dResC m1 (Or.inl rfl) hSt1Wf hStExt01
            (ArenaState.Wf.retire hAr1Wf)
            (ArenaState.Extends.trans hArExt01 (ArenaState.Extends.retire ar1 dTmp1))).2
            rfl (by fperm hB)
      · intro hkGeBv
        have hkEq : k.toNat = exp.toNat := by
          have : ¬ k.toNat < exp.toNat := by c0_grind
          omega
        rw [hkEq] at hDivK
        have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hmL :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
           WithDom (FmpqPolySlotCap tmp alTmpC) dTmpC ⋆ _) ml)
        have hB := rur_withDom_atCap_to_at (by framecalc using hRet :
          (WithDom (FmpqPolyAtCap stC basePtr Base allocB) dB ⋆ _) ml)
        exact (hQ 1#64 stC (arC.retire dTmpC) alResC dResC ml (Or.inr rfl) hStCWf hStExtC
          (ArenaState.Wf.retire hArCWf)
          (ArenaState.Extends.trans hArExtC (ArenaState.Extends.retire arC dTmpC))).1
          rfl Acc ⟨Qk, hDivK⟩ (by fperm hB)
  · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hB := rur_withDom_atCap_to_at (by framecalc using hm1 :
      (WithDom (FmpqPolyAtCap st basePtr Base allocB) dB ⋆ _) m1)
    exact (hQ 0#64 st ar1 alRes1 dRes1 m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf
      hArExt1).2 rfl (by unfold FlintPolyCtxPtrs; framecalc using hB)

/-! ## 4. Function 9: `brep_rur_compose_term_mod_wp` -/

public theorem brep_rur_compose_term_mod_wp (Γ : Env)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hPowMod : Γ.Has "brep_rur_pow_mod" brepRurPowModSpec)
    (hMulMod : Γ.Has "brep_rur_mul_mod" brepRurMulModSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hScaleFrac : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec) :
    ∀ xs m Q X, brepRurComposeTermModSpec xs m Q X →
      Func.wp Γ brep_rur_compose_term_mod.body xs m Q X := by
  dsimp [brep_rur_compose_term_mod]
  rintro ⟨ctxPtr, resPtr, termPtr, coordsPtr, nvars, modPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, t, coords, M, allocRes, allocM, dRes, dM, R,
     hStWf, hArWf, hResNe, hNvars, hNvars56, hMnorm, hMge2, hm, hQ⟩
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hm : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m)
  have hMLenNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      RurTermAt st termPtr t ⋆ FmpqPolyArrayAt st coordsPtr coords ⋆
      WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hm; fperm hm
  unfold Func.wp brep_rur_compose_term_mod_body; wp_unfold
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp0), ?_⟩
  apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val]
  refine ⟨st, ar, allocRes, dRes, _, hStWf, hArWf, by framecalc using hUnp0, ?_⟩
  dsimp only; intro rcOne ar1 alRes1 dRes1 m1 _ hAr1Wf hArExt1 _ _
  constructor
  · intro _ hm1; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    obtain ⟨_, hLdM1⟩ := rur_fmpqPolyAtCap_load_len
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m1)
    refine ⟨BitVec.ofNat 64 M.length, hLdM1, ?_⟩
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar1, _, hAr1Wf, by omega, by omega, by framecalc using hm1, ?_⟩
    dsimp only; intro pw ar2 m2 hAr2Wf hArExt12 hAlPw
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    rcases hAlPw with ⟨rfl, _, hm2⟩ | ⟨_, hPwNe, _, hm2⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st resPtr qPolyOne alRes1) dRes1 ⋆ _) m2)
      exact (hQ 0#64 st ar2 alRes1 dRes1 m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr2Wf
        hArExt02).2 (by decide) (by unfold FlintPolyCtxPtrs; framecalc using hSl)
    · wp_unfold; refine ⟨fun h0 => absurd h0 hPwNe, fun _ => ?_⟩
      apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
      refine ⟨ar2, _, hAr2Wf, by omega, by omega, by framecalc using hm2, ?_⟩
      dsimp only; intro prod ar3 m3 hAr3Wf hArExt23 hAlPr
      have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
      rcases hAlPr with ⟨rfl, _, hm3⟩ | ⟨_, hPrNe, _, hm3⟩
      · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
        have hRet := rur_retire_withDom (by framecalc using hm3 :
          (FlintArenaAt arenaPtr ar3 ⋆
           WithDom (FmpqPolySlotCap pw (BitVec.ofNat 64 M.length).toNat)
             (inRange pw (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆ _) m3)
        have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hRet :
          (WithDom (FmpqPolyAtCap st resPtr qPolyOne alRes1) dRes1 ⋆ _) m3)
        exact (hQ 0#64 st (ar3.retire _) alRes1 dRes1 m3 (Or.inl rfl) hStWf
          (PoolState.Extends.refl st) (ArenaState.Wf.retire hAr3Wf)
          (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire _ _))).2 (by decide)
          (by unfold FlintPolyCtxPtrs; framecalc using hSl)
      · wp_unfold; refine ⟨fun h0 => absurd h0 hPrNe, fun _ => ?_⟩
        rcases sep_iff.mp (by framecalc using hm3 : (RurTermAt st termPtr t ⋆ _) m3) with
          ⟨mT, mRT, huT, hdT, ⟨ePtr, hExps56, hTcells⟩, hmRT⟩
        have hFlat3 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar3 ⋆
            WithDom (FmpqPolyAtCap st resPtr qPolyOne alRes1) dRes1 ⋆
            WithDom (FmpqPolySlotCap pw (BitVec.ofNat 64 M.length).toNat)
              (inRange pw (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆
            WithDom (FmpqPolySlotCap prod (BitVec.ofNat 64 M.length).toNat)
              (inRange prod (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆
            BigRat.AtRat st termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
            cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
            RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt st coordsPtr coords ⋆
            WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m3 := by
          have h0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, hTcells, hmRT⟩
          unfold FlintPolyCtxPtrs; fperm h0
        have hExpsNat : (BitVec.ofNat 64 t.exps.length).toNat = t.exps.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hRepackT : ∀ {stX : PoolState} {mX : Mem 64} {Rx : Mem 64 → Prop},
            (BigRat.AtRat stX termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
             cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
             RurVarPowArrayAt ePtr t.exps ⋆ Rx) mX →
            (RurTermAt stX termPtr t ⋆ Rx) mX := by
          intro stX mX Rx hmX
          have hGrp : ((BigRat.AtRat stX termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
              cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
              RurVarPowArrayAt ePtr t.exps) ⋆ Rx) mX := by fperm hmX
          exact rur_sep_lift_l (fun _ h => ⟨ePtr, hExps56, h⟩) hGrp
        refine ⟨ePtr, loadVal_cell64 (by framecalc using hFlat3),
          BitVec.ofNat 64 t.exps.length, loadVal_cell64 (by framecalc using hFlat3), ?_⟩
        refine wp_loop_inv
          (fun (k, ()) ml =>
            k.toNat ≤ t.exps.length ∧
            (∀ (j : Nat) (hj : j < k.toNat) (hjL : j < t.exps.length),
              (t.exps[j]'hjL).varIdx < coords.length) ∧
            ∃ (stC : PoolState) (arC : ArenaState) (alResC alPwC alPrC : Nat)
              (dResC dPwC dPrC : BitVec 64 → Prop) (Acc : FmpqPoly),
              stC.Wf ∧ st.Extends stC ∧ arC.Wf ∧ ar.Extends arC ∧
              (∃ Qk : FmpqPoly, qPolyDivremSpec Qk Acc
                (rurComposeExps (t.exps.take k.toNat) coords) M) ∧
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
               WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
               WithDom (FmpqPolySlotCap pw alPwC) dPwC ⋆
               WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆
               BigRat.AtRat stC termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
               cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
               RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt stC coordsPtr coords ⋆
               WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ R) ml)
          (fun (k, ()) _ => t.exps.length - k.toNat)
          (fun _ hJ => by
            wp_unfold
            exact hJ (0#64, ()) m3 ⟨Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega,
              st, ar3, alRes1, (BitVec.ofNat 64 M.length).toNat, (BitVec.ofNat 64 M.length).toNat,
              dRes1, inRange pw (32 + 8 * (BitVec.ofNat 64 M.length).toNat),
              inRange prod (32 + 8 * (BitVec.ofNat 64 M.length).toNat), qPolyOne,
              hStWf, PoolState.Extends.refl st, hAr3Wf, hArExt03,
              ⟨[], rur_divrem_one hMnorm hMge2⟩, hFlat3⟩)
          (fun _ ⟨k, ⟨⟩⟩ ml ⟨hkLe, hVarsOk, stC, arC, alResC, alPwC, alPrC, dResC, dPwC, dPrC,
            Acc, hStCWf, hStExtC, hArCWf, hArExtC, ⟨Qk, hDivK⟩, hmL⟩ ih => ?_)
        wp_unfold; constructor
        · intro hkLtBv
          have hkLt : k.toNat < t.exps.length := by
            have : k.toNat < (BitVec.ofNat 64 t.exps.length).toNat := by c0_grind
            omega
          obtain ⟨hVlt64, hElt64, hLdV, hLdE⟩ := rur_varPowArrayAt_loads
            (by framecalc using hmL : (RurVarPowArrayAt ePtr t.exps ⋆ _) ml) k hkLt
          let vp := t.exps[k.toNat]'hkLt
          have hVnat : (BitVec.ofNat 64 vp.varIdx).toNat = vp.varIdx := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVlt64]
          have hEnat : (BitVec.ofNat 64 vp.exp).toNat = vp.exp := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hElt64]
          have h16eq : ePtr + k * 16 = ePtr + k * (16 : BitVec 64) := rfl
          have h8eq : ePtr + k * 16 + 8 = ePtr + k * (16 : BitVec 64) + 8#64 := rfl
          refine ⟨BitVec.ofNat 64 vp.varIdx, by rw [h16eq]; exact hLdV,
            BitVec.ofNat 64 vp.exp, by rw [h8eq]; exact hLdE, ?_⟩
          constructor
          · intro _hVge
            have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hmL :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
               WithDom (FmpqPolySlotCap pw alPwC) dPwC ⋆ _) ml)
            have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC _ ⋆
               WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆ _) ml)
            have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hRet2 :
              (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆ _) ml)
            have hT := hRepackT (mX := ml) (by framecalc using hSl)
            exact (hQ 2#64 stC ((arC.retire dPwC).retire dPrC) alResC dResC ml
              (Or.inr (Or.inr rfl)) hStCWf hStExtC
              (ArenaState.Wf.retire (ArenaState.Wf.retire hArCWf))
              (ArenaState.Extends.trans hArExtC (ArenaState.Extends.trans
                (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
              (by decide) (by fperm hT)
          · intro hVltBv
            have hVlt : vp.varIdx < coords.length := by
              have : (BitVec.ofNat 64 vp.varIdx).toNat < nvars.toNat := by c0_grind
              omega
            have hPtrV : coordsPtr + BitVec.ofNat 64 vp.varIdx * (32 : BitVec 64) =
                coordsPtr + BitVec.ofNat 64 (32 * vp.varIdx) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, hVnat, show (32 : BitVec 64).toNat = 32 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega)]
            have hSplitC := rur_fmpqPolyArrayAt_split (st := stC) (p := coordsPtr) coords
              vp.varIdx hVlt
            have hmSp : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
                WithDom (FmpqPolySlotCap pw alPwC) dPwC ⋆
                FmpqPolyAt stC (coordsPtr + BitVec.ofNat 64 (32 * vp.varIdx))
                  (coords[vp.varIdx]'hVlt) ⋆
                WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆
                (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
                 WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆
                 BigRat.AtRat stC termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                 cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                 RurVarPowArrayAt ePtr t.exps ⋆
                 FmpqPolyArrayAt stC coordsPtr (coords.take vp.varIdx) ⋆
                 FmpqPolyArrayAt stC (coordsPtr + BitVec.ofNat 64 (32 * (vp.varIdx + 1)))
                   (coords.drop (vp.varIdx + 1)) ⋆ R)) ml := by
              rw [hSplitC] at hmL; fperm hmL
            apply wp_call_of_spec; apply hPowMod; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, stC, arC, coords[vp.varIdx]'hVlt, M, alPwC, allocM,
              dPwC, dM, _, hStCWf, hArCWf, hPwNe, hMnorm, hMge2, by rw [hPtrV]; exact hmSp, ?_⟩
            dsimp only; intro rcPw st1 ar1 alPw1 dPw1 m1 _ hSt1Wf hStExt1 hAr1Wf hArExt1
            have hStExt01 := PoolState.Extends.trans hStExtC hStExt1
            have hArExt01 := ArenaState.Extends.trans hArExtC hArExt1
            have hRestC1 : ∀ {PwP : Mem 64 → Prop},
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ PwP ⋆
                 FmpqPolyAt st1 (coordsPtr + BitVec.ofNat 64 vp.varIdx * 32)
                   (coords[vp.varIdx]'hVlt) ⋆
                 WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆
                 (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
                  WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆
                  BigRat.AtRat stC termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                  cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                  RurVarPowArrayAt ePtr t.exps ⋆
                  FmpqPolyArrayAt stC coordsPtr (coords.take vp.varIdx) ⋆
                  FmpqPolyArrayAt stC (coordsPtr + BitVec.ofNat 64 (32 * (vp.varIdx + 1)))
                    (coords.drop (vp.varIdx + 1)) ⋆ R)) m1 →
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ PwP ⋆
                 WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆
                 WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆
                 BigRat.AtRat st1 termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                 cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                 RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆
                 WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R) m1 := by
              intro PwP hm1
              rw [hPtrV] at hm1
              have h1 := rur_withDom_atCap_mono_sep hStExt1 (by framecalc using hm1 :
                (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆ _) m1)
              have h2 := rur_bigRatAtRat_mono_sep hStExt1 (by framecalc using h1 :
                (BigRat.AtRat stC termPtr t.coeff ⋆ _) m1)
              have h3 := rur_fmpqPolyArrayAt_mono_sep hStExt1 (by framecalc using h2 :
                (FmpqPolyArrayAt stC coordsPtr (coords.take vp.varIdx) ⋆ _) m1)
              have h4 := rur_fmpqPolyArrayAt_mono_sep hStExt1 (by framecalc using h3 :
                (FmpqPolyArrayAt stC (coordsPtr + BitVec.ofNat 64 (32 * (vp.varIdx + 1)))
                  (coords.drop (vp.varIdx + 1)) ⋆ _) m1)
              have hSp1 := rur_fmpqPolyArrayAt_split (st := st1) (p := coordsPtr) coords
                vp.varIdx hVlt
              have hPackC : ((FmpqPolyAt st1 (coordsPtr + BitVec.ofNat 64 (32 * vp.varIdx))
                  (coords[vp.varIdx]'hVlt) ⋆
                  (FmpqPolyArrayAt st1 coordsPtr (coords.take vp.varIdx) ⋆
                   FmpqPolyArrayAt st1 (coordsPtr + BitVec.ofNat 64 (32 * (vp.varIdx + 1)))
                     (coords.drop (vp.varIdx + 1)))) ⋆
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ PwP ⋆
                   WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆
                   WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆
                   BigRat.AtRat st1 termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                   cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                   RurVarPowArrayAt ePtr t.exps ⋆
                   WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R)) m1 := by fperm h4
              rw [← hSp1] at hPackC; fperm hPackC
            constructor
            · intro _ PwP ⟨Qpw, hDivPw⟩ hm1; wp_unfold
              refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
              have hm1c := hRestC1 hm1
              apply wp_call_of_spec; apply hMulMod; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, arenaPtr, st1, ar1, Acc, PwP, M, alPrC, alResC, alPw1, allocM,
                dPrC, dResC, dPw1, dM,
                BigRat.AtRat st1 termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆ R,
                hSt1Wf, hAr1Wf, hPrNe, hMnorm, hMge2, by fperm hm1c, ?_⟩
              dsimp only; intro rcM st2 ar2 alPr2 dPr2 m2 _ hSt2Wf hStExt12 hAr2Wf hArExt12
              have hStExt02 := PoolState.Extends.trans hStExt01 hStExt12
              have hArExt02 := ArenaState.Extends.trans hArExt01 hArExt12
              constructor
              · intro _ Acc' ⟨Qmul, hDivMul⟩ hm2; wp_unfold
                refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                have hResSl := rur_withDom_atCap_to_slotCap (by framecalc using hm2 :
                  (WithDom (FmpqPolyAtCap st2 resPtr Acc alResC) dResC ⋆ _) m2)
                have hResNePr : resPtr ≠ prod := rur_slotCap_atCap_ne (by framecalc using hResSl :
                  (WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
                   WithDom (FmpqPolyAtCap st2 prod Acc' alPr2) dPr2 ⋆ _) m2)
                have hUnp2 : (FlintArenaAt arenaPtr ar2 ⋆
                    WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
                    WithDom (FmpqPolyAtCap st2 prod Acc' alPr2) dPr2 ⋆
                    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                    BiPool.At poolPtr st2 ⋆ WithDom (FmpqPolyAtCap st2 pw PwP alPw1) dPw1 ⋆
                    WithDom (FmpqPolyAtCap st2 modPtr M allocM) dM ⋆
                    BigRat.AtRat st1 termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                    cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                    RurVarPowArrayAt ePtr t.exps ⋆
                    FmpqPolyArrayAt st1 coordsPtr coords ⋆ R) m2 := by
                  unfold FlintPolyCtxPtrs at hResSl; fperm hResSl
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                refine ⟨st2, ar2, Acc', alResC, alPr2, dResC, dPr2,
                  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                  BiPool.At poolPtr st2 ⋆ WithDom (FmpqPolyAtCap st2 pw PwP alPw1) dPw1 ⋆
                  WithDom (FmpqPolyAtCap st2 modPtr M allocM) dM ⋆
                  BigRat.AtRat st1 termPtr t.coeff ⋆ cell64 (termPtr + 16#64) ePtr ⋆
                  cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                  RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆ R,
                  hSt2Wf, hAr2Wf, ?_, ?_⟩
                · unfold FmpqPolyUnaryCapPre; simp only [hResNePr, ↓reduceIte]; fperm hUnp2
                · dsimp only; intro rcS ar3 alRes3 dRes3 m3 _ hAr3Wf hArExt23 _ _
                  have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
                  constructor
                  · intro _ hm3; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm3
                    simp only [hResNePr, ↓reduceIte] at hm3
                    have hPwSl := rur_withDom_atCap_to_slotCap (by framecalc using hm3 :
                      (WithDom (FmpqPolyAtCap st2 pw PwP alPw1) dPw1 ⋆ _) m3)
                    have hPrSl := rur_withDom_atCap_to_slotCap (by framecalc using hPwSl :
                      (WithDom (FmpqPolyAtCap st2 prod Acc' alPr2) dPr2 ⋆ _) m3)
                    have hBr3 := rur_bigRatAtRat_mono_sep hStExt12 (by framecalc using hPrSl :
                      (BigRat.AtRat st1 termPtr t.coeff ⋆ _) m3)
                    have hCo3 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hBr3 :
                      (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m3)
                    have hk1 : (k + 1).toNat = k.toNat + 1 := by
                      change (k + 1#64).toNat = k.toNat + 1
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hGetD : coords.getD vp.varIdx qPolyZero = coords[vp.varIdx]'hVlt := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hVlt]
                    rw [hEnat, ← hGetD] at hDivPw
                    obtain ⟨Qnx, hDivNx⟩ := rur_divrem_mul_step hDivK hDivPw hDivMul
                    have hDivTake : ∃ Qx, qPolyDivremSpec Qx Acc'
                        (rurComposeExps (t.exps.take (k + 1).toNat) coords) M := by
                      rw [hk1, List.take_succ_eq_append_getElem hkLt]
                      exact ⟨Qnx, rur_divrem_of_norm_eq
                        (rur_composeExps_snoc (t.exps.take k.toNat) vp coords).symm hDivNx⟩
                    refine ih (k + 1, ()) m3 (by dsimp only; rw [hk1]; omega)
                      ⟨by rw [hk1]; omega, fun j hj hjL => ?_, st2, ar3, alRes3, alPw1, alPr2,
                       dRes3, dPw1, dPr2, Acc', hSt2Wf, hStExt02, hAr3Wf, hArExt03, hDivTake,
                       by unfold FlintPolyCtxPtrs; framecalc using hCo3⟩
                    rw [hk1] at hj
                    by_cases hjEq : j = k.toNat
                    · subst hjEq; exact hVlt
                    · exact hVarsOk j (by omega) hjL
                  · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm3
                    simp only [hResNePr, ↓reduceIte] at hm3
                    have hRet1 := rur_retire_withDom (by framecalc using hm3 :
                      (FlintArenaAt arenaPtr ar3 ⋆
                       WithDom (FmpqPolyAtCap st2 pw PwP alPw1) dPw1 ⋆ _) m3)
                    have hRet2 := rur_retire_withDom (by framecalc using hRet1 :
                      (FlintArenaAt arenaPtr _ ⋆
                       WithDom (FmpqPolyAtCap st2 prod Acc' alPr2) dPr2 ⋆ _) m3)
                    have hBr3 := rur_bigRatAtRat_mono_sep hStExt12 (by framecalc using hRet2 :
                      (BigRat.AtRat st1 termPtr t.coeff ⋆ _) m3)
                    have hCo3 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hBr3 :
                      (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m3)
                    have hT := hRepackT (mX := m3) (by framecalc using hCo3)
                    exact (hQ 0#64 st2 ((ar3.retire dPw1).retire dPr2) alRes3 dRes3 m3 (Or.inl rfl)
                      hSt2Wf hStExt02 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr3Wf))
                      (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.trans
                        (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
                      (by decide) (by unfold FlintPolyCtxPtrs; framecalc using hT)
              · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hm2 :
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
                   WithDom (FmpqPolyAtCap st2 pw PwP alPw1) dPw1 ⋆ _) m2)
                have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
                   WithDom (FmpqPolySlotCap prod alPr2) dPr2 ⋆ _) m2)
                have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hRet2 :
                  (WithDom (FmpqPolyAtCap st2 resPtr Acc alResC) dResC ⋆ _) m2)
                have hBr2 := rur_bigRatAtRat_mono_sep hStExt12 (by framecalc using hSl :
                  (BigRat.AtRat st1 termPtr t.coeff ⋆ _) m2)
                have hCo2 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hBr2 :
                  (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m2)
                have hT := hRepackT (mX := m2) (by framecalc using hCo2)
                exact (hQ 0#64 st2 ((ar2.retire dPw1).retire dPr2) alResC dResC m2 (Or.inl rfl)
                  hSt2Wf hStExt02 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr2Wf))
                  (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.trans
                    (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
                  (by decide) (by fperm hT)
            · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
              have hm1c := hRestC1 hm1
              have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hm1c :
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆
                 WithDom (FmpqPolySlotCap pw alPw1) dPw1 ⋆ _) m1)
              have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 _ ⋆
                 WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆ _) m1)
              have hSl := rur_withDom_atCap_to_slotCap (by framecalc using hRet2 :
                (WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆ _) m1)
              have hT := hRepackT (mX := m1) (by framecalc using hSl)
              exact (hQ 0#64 st1 ((ar1.retire dPw1).retire dPrC) alResC dResC m1 (Or.inl rfl)
                hSt1Wf hStExt01 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr1Wf))
                (ArenaState.Extends.trans hArExt01 (ArenaState.Extends.trans
                  (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
                (by decide) (by fperm hT)
        · intro hkGeBv
          have hkEq : k.toNat = t.exps.length := by
            have : ¬ k.toNat < (BitVec.ofNat 64 t.exps.length).toNat := by c0_grind
            omega
          rw [hkEq, List.take_length] at hDivK
          have hTVars : rurTermVarsOk coords.length t := by
            intro vp hvp
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvp
            exact hVarsOk j (by omega) hj
          have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hmL :
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
             WithDom (FmpqPolySlotCap pw alPwC) dPwC ⋆ _) ml)
          have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC _ ⋆
             WithDom (FmpqPolySlotCap prod alPrC) dPrC ⋆ _) ml)
          let arRet := (arC.retire dPwC).retire dPrC
          have hArRetWf : arRet.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire hArCWf)
          have hArRetExt : ar.Extends arRet := ArenaState.Extends.trans hArExtC
            (ArenaState.Extends.trans
              (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))
          rcases sep_iff.mp (by framecalc using hRet2 :
              (BigRat.AtRat stC termPtr t.coeff ⋆ _) ml) with
            ⟨mC, mRC, huC, hdC, ⟨hCn, hCd, hCcells, hDenCn, hDenCd⟩, hmRC⟩
          have hFlatC :
              (BiPool.At poolPtr stC ⋆ WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
              cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
              FlintArenaAt arenaPtr arRet ⋆ cell64 termPtr hCn ⋆ cell64 (termPtr + 8#64) hCd ⋆
              cell64 (termPtr + 16#64) ePtr ⋆
              cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
              RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt stC coordsPtr coords ⋆
              WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ R) ml := by
            have h0 := sep_iff.mpr ⟨mC, mRC, huC, hdC, hCcells, hmRC⟩
            unfold FlintPolyCtxPtrs at h0; fperm h0
          refine ⟨poolPtr, loadVal_cell64 (by framecalc using hFlatC),
            hCn, loadVal_cell64 (by framecalc using hFlatC),
            hCd, loadVal_cell64 (by framecalc using hFlatC), ?_⟩
          let brC := BigRat.ofRat t.coeff
          apply wp_call_of_spec; apply hScaleFrac; dsimp only [vals, Arg.val]
          refine ⟨stC, Acc, brC.num, (brC.den : Int), alResC, dResC, _,
            hStCWf, hDenCn, hDenCd, by fperm hFlatC, ?_⟩
          dsimp only; intro rcSc stF mF _ hStFWf hStExtCF
          have hStExt0F := PoolState.Extends.trans hStExtC hStExtCF
          have hPackF : ∀ {ResP : Mem 64 → Prop},
              (BiPool.At poolPtr stF ⋆ ResP ⋆
               (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                FlintArenaAt arenaPtr arRet ⋆ cell64 termPtr hCn ⋆ cell64 (termPtr + 8#64) hCd ⋆
                cell64 (termPtr + 16#64) ePtr ⋆
                cell64 (termPtr + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
                RurVarPowArrayAt ePtr t.exps ⋆ FmpqPolyArrayAt stC coordsPtr coords ⋆
                WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ R)) mF →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF arRet ⋆ ResP ⋆
               RurTermAt stF termPtr t ⋆ FmpqPolyArrayAt stF coordsPtr coords ⋆
               WithDom (FmpqPolyAtCap stF modPtr M allocM) dM ⋆ R) mF := by
            intro ResP hmF
            have hBrF := rur_sep_lift_l (P' := BigRat.AtRat stF termPtr t.coeff)
              (fun _ h => ⟨hCn, hCd, h, BigInt.Denotes.mono hStExtCF hDenCn,
                BigInt.Denotes.mono hStExtCF hDenCd⟩)
              (by framecalc using hmF : ((cell64 termPtr hCn ⋆ cell64 (termPtr + 8#64) hCd) ⋆ _) mF)
            have hTF := hRepackT (mX := mF) (by framecalc using hBrF)
            have hCoF := rur_fmpqPolyArrayAt_mono_sep hStExtCF (by framecalc using hTF :
              (FmpqPolyArrayAt stC coordsPtr coords ⋆ _) mF)
            have hMF := rur_withDom_atCap_mono_sep hStExtCF (by framecalc using hCoF :
              (WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ _) mF)
            unfold FlintPolyCtxPtrs; fperm hMF
          constructor
          · intro _ _hDz hmF; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
            have hRatEq : ((brC.num : Rat) / ((brC.den : Int) : Rat)) = t.coeff := by
              rw [Rat.intCast_natCast, ← rur_bigRat_toRat_eq brC, BigRat.toRat_ofRat]
            rw [hRatEq] at hmF
            obtain ⟨Qf, hDivF⟩ := rur_divrem_scale t.coeff hDivK
            exact (hQ 1#64 stF arRet alResC dResC mF (Or.inr (Or.inl rfl)) hStFWf hStExt0F hArRetWf
              hArRetExt).1 rfl hTVars (qPolyScale t.coeff Acc) ⟨Qf, hDivF⟩ (hPackF (by fperm hmF))
          · intro _ hmF; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            exact (hQ 0#64 stF arRet alResC dResC mF (Or.inl rfl) hStFWf hStExt0F hArRetWf
              hArRetExt).2 (by decide) (hPackF (by fperm hmF))
  · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    exact (hQ 0#64 st ar1 alRes1 dRes1 m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf
      hArExt1).2 (by decide) (by unfold FlintPolyCtxPtrs; framecalc using hm1)

/-! ## 5. Function 10: `brep_rur_compose_poly_mod_wp` -/

public theorem brep_rur_compose_poly_mod_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hTermMod : Γ.Has "brep_rur_compose_term_mod" brepRurComposeTermModSpec)
    (hAdd : Γ.Has "fmpq_poly_add" fmpqPolyAddCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec) :
    ∀ xs m Q X, brepRurComposePolyModSpec xs m Q X →
      Func.wp Γ brep_rur_compose_poly_mod.body xs m Q X := by
  dsimp [brep_rur_compose_poly_mod]
  rintro ⟨ctxPtr, resPtr, polyPtr, coordsPtr, nvars, modPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, coords, M, dRes, R,
     hStWf, hArWf, hResNe, hNvars, hNvars56, hMnorm, hMge2, hCtx, hQ⟩
  obtain ⟨allocRes, hResC⟩ := rur_withDom_slot_to_slotCap
    (by framecalc using hCtx : (WithDom (FmpqPolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨allocM, dM, hModC⟩ := rur_at_to_withDom_atCap
    (by framecalc using hResC : (FmpqPolyAt st modPtr M ⋆ _) m)
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hModC : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m)
  have hMLenNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hUnp0 : (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      FlintArenaAt arenaPtr ar ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ RurPolyAt st polyPtr P ⋆ FmpqPolyArrayAt st coordsPtr coords ⋆
      WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hModC; fperm hModC
  unfold Func.wp brep_rur_compose_poly_mod_body; wp_unfold
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp0), ?_⟩
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, allocRes, dRes, _, hStWf, by fperm hUnp0, ?_⟩
  dsimp only; intro m1 hm1
  obtain ⟨_, hLdM1⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m1)
  refine ⟨BitVec.ofNat 64 M.length, hLdM1, ?_⟩
  apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hm1, ?_⟩
  dsimp only; intro tv ar1 m2 hAr1Wf hArExt1 hAlTv
  rcases hAlTv with ⟨rfl, _, hm2⟩ | ⟨_, hTvNe, _, hm2⟩
  · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hSl := rur_withDom_slotCap_to_withDom_slot (rur_withDom_atCap_to_slotCap
      (by framecalc using hm2 : (WithDom (FmpqPolyAtCap st resPtr qPolyZero allocRes) dRes ⋆ _) m2))
    have hM := rur_withDom_atCap_to_at (by framecalc using hSl :
      (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m2)
    exact (hQ 0#64 st ar1 dRes m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1).2
      (by decide) (by unfold FlintPolyCtxPtrs; framecalc using hM)
  · wp_unfold; refine ⟨fun h0 => absurd h0 hTvNe, fun _ => ?_⟩
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar1, _, hAr1Wf, by omega, by omega, by framecalc using hm2, ?_⟩
    dsimp only; intro sumPtr ar2 m3 hAr2Wf hArExt12 hAlSum
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    rcases hAlSum with ⟨rfl, _, hm3⟩ | ⟨_, hSumNe, _, hm3⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hRet := rur_retire_withDom (by framecalc using hm3 :
        (FlintArenaAt arenaPtr ar2 ⋆
         WithDom (FmpqPolySlotCap tv (BitVec.ofNat 64 M.length).toNat)
           (inRange tv (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆ _) m3)
      have hSl := rur_withDom_slotCap_to_withDom_slot (rur_withDom_atCap_to_slotCap
        (by framecalc using hRet :
          (WithDom (FmpqPolyAtCap st resPtr qPolyZero allocRes) dRes ⋆ _) m3))
      have hM := rur_withDom_atCap_to_at (by framecalc using hSl :
        (WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ _) m3)
      exact (hQ 0#64 st (ar2.retire _) dRes m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        (ArenaState.Wf.retire hAr2Wf)
        (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire _ _))).2
        (by decide) (by unfold FlintPolyCtxPtrs; framecalc using hM)
    · wp_unfold; refine ⟨fun h0 => absurd h0 hSumNe, fun _ => ?_⟩
      rcases sep_iff.mp (by framecalc using hm3 : (RurPolyAt st polyPtr P ⋆ _) m3) with
        ⟨mP, mRP, huP, hdP, ⟨tPtr, hP56, hPcells⟩, hmRP⟩
      have hFlat3 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆
          WithDom (FmpqPolyAtCap st resPtr qPolyZero allocRes) dRes ⋆
          WithDom (FmpqPolySlotCap tv (BitVec.ofNat 64 M.length).toNat)
            (inRange tv (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆
          WithDom (FmpqPolySlotCap sumPtr (BitVec.ofNat 64 M.length).toNat)
            (inRange sumPtr (32 + 8 * (BitVec.ofNat 64 M.length).toNat)) ⋆
          cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
          RurTermArrayAt st tPtr P ⋆ FmpqPolyArrayAt st coordsPtr coords ⋆
          WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m3 := by
        have h0 := sep_iff.mpr ⟨mP, mRP, huP, hdP, hPcells, hmRP⟩
        unfold FlintPolyCtxPtrs; fperm h0
      have hPnat : (BitVec.ofNat 64 P.length).toNat = P.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hRepackP : ∀ {stX : PoolState} {arX : ArenaState} {mX : Mem 64} {ResP : Mem 64 → Prop},
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆ ResP ⋆
           cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
           RurTermArrayAt stX tPtr P ⋆ FmpqPolyArrayAt stX coordsPtr coords ⋆
           WithDom (FmpqPolyAtCap stX modPtr M allocM) dM ⋆ R) mX →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆ ResP ⋆ RurPolyAt stX polyPtr P ⋆
           FmpqPolyArrayAt stX coordsPtr coords ⋆ FmpqPolyAt stX modPtr M ⋆ R) mX := by
        intro stX arX mX ResP hmX
        have hM := rur_withDom_atCap_to_at (by framecalc using hmX :
          (WithDom (FmpqPolyAtCap stX modPtr M allocM) dM ⋆ _) mX)
        have hGrp : ((cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
            RurTermArrayAt stX tPtr P) ⋆
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆ ResP ⋆
             FmpqPolyArrayAt stX coordsPtr coords ⋆ FmpqPolyAt stX modPtr M ⋆ R)) mX := by fperm hM
        have hP := rur_sep_lift_l (P' := RurPolyAt stX polyPtr P) (fun _ h => ⟨tPtr, hP56, h⟩) hGrp
        fperm hP
      refine ⟨tPtr, loadVal_cell64 (by framecalc using hFlat3),
        BitVec.ofNat 64 P.length, loadVal_cell64 (by framecalc using hFlat3), ?_⟩
      refine wp_loop_inv
        (fun (k, ()) ml =>
          k.toNat ≤ P.length ∧
          (∀ (j : Nat) (hj : j < k.toNat) (hjL : j < P.length),
            rurTermVarsOk coords.length (P[j]'hjL)) ∧
          ∃ (stC : PoolState) (arC : ArenaState) (alResC alTvC alSumC : Nat)
            (dResC dTvC dSumC : BitVec 64 → Prop) (Acc : FmpqPoly),
            stC.Wf ∧ st.Extends stC ∧ arC.Wf ∧ ar.Extends arC ∧
            (∃ Qk : FmpqPoly, qPolyDivremSpec Qk Acc
              (rurComposePoly (P.take k.toNat) coords) M) ∧
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
             WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
             WithDom (FmpqPolySlotCap tv alTvC) dTvC ⋆
             WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆
             cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
             RurTermArrayAt stC tPtr P ⋆ FmpqPolyArrayAt stC coordsPtr coords ⋆
             WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆ R) ml)
        (fun (k, ()) _ => P.length - k.toNat)
        (fun _ hJ => by
          wp_unfold
          exact hJ (0#64, ()) m3 ⟨Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega,
            st, ar2, allocRes, (BitVec.ofNat 64 M.length).toNat, (BitVec.ofNat 64 M.length).toNat,
            dRes, inRange tv (32 + 8 * (BitVec.ofNat 64 M.length).toNat),
            inRange sumPtr (32 + 8 * (BitVec.ofNat 64 M.length).toNat), qPolyZero,
            hStWf, PoolState.Extends.refl st, hAr2Wf, hArExt02,
            ⟨[], rur_divrem_zero hMnorm hMge2⟩, hFlat3⟩)
        (fun _ ⟨k, ⟨⟩⟩ ml ⟨hkLe, hVarsOk, stC, arC, alResC, alTvC, alSumC, dResC, dTvC, dSumC,
          Acc, hStCWf, hStExtC, hArCWf, hArExtC, ⟨Qk, hDivK⟩, hmL⟩ ih => ?_)
      wp_unfold; constructor
      · intro hkLtBv
        have hkLt : k.toNat < P.length := by
          have : k.toNat < (BitVec.ofNat 64 P.length).toNat := by c0_grind
          omega
        have hPtrK : tPtr + k * (32 : BitVec 64) = tPtr + BitVec.ofNat 64 (32 * k.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
        have hSpT := rur_termArrayAt_split (st := stC) (p := tPtr) P k.toNat hkLt
        have hmSp : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
            WithDom (FmpqPolySlotCap tv alTvC) dTvC ⋆
            RurTermAt stC (tPtr + BitVec.ofNat 64 (32 * k.toNat)) (P[k.toNat]'hkLt) ⋆
            FmpqPolyArrayAt stC coordsPtr coords ⋆
            WithDom (FmpqPolyAtCap stC modPtr M allocM) dM ⋆
            (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
             WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆
             cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
             RurTermArrayAt stC tPtr (P.take k.toNat) ⋆
             RurTermArrayAt stC (tPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
               (P.drop (k.toNat + 1)) ⋆ R)) ml := by
          rw [hSpT] at hmL; fperm hmL
        apply wp_call_of_spec; apply hTermMod; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, stC, arC, P[k.toNat]'hkLt, coords, M, alTvC, allocM, dTvC, dM,
          _, hStCWf, hArCWf, hTvNe, hNvars, hNvars56, hMnorm, hMge2, by rw [hPtrK]; exact hmSp, ?_⟩
        dsimp only; intro rcT st1 ar1 alTv1 dTv1 m1 hRcT hSt1Wf hStExt1 hAr1Wf hArExt1
        have hStExt01 := PoolState.Extends.trans hStExtC hStExt1
        have hArExt01 := ArenaState.Extends.trans hArExtC hArExt1
        have hRestT1 : ∀ {TvP : Mem 64 → Prop},
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ TvP ⋆
             RurTermAt st1 (tPtr + k * 32) (P[k.toNat]'hkLt) ⋆
             FmpqPolyArrayAt st1 coordsPtr coords ⋆
             WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆
             (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆
              WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆
              cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
              RurTermArrayAt stC tPtr (P.take k.toNat) ⋆
              RurTermArrayAt stC (tPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
                (P.drop (k.toNat + 1)) ⋆ R)) m1 →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ TvP ⋆
             WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆
             WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆
             cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
             RurTermArrayAt st1 tPtr P ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆
             WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R) m1 := by
          intro TvP hm1
          rw [hPtrK] at hm1
          have h1 := rur_withDom_atCap_mono_sep hStExt1 (by framecalc using hm1 :
            (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆ _) m1)
          have h2 := rur_sep_lift_l (P' := RurTermArrayAt st1 tPtr (P.take k.toNat))
            (fun m0 h => rur_termArrayAt_mono hStExt1 _ m0 h)
            (by framecalc using h1 : (RurTermArrayAt stC tPtr (P.take k.toNat) ⋆ _) m1)
          have h3 := rur_sep_lift_l
            (P' := RurTermArrayAt st1 (tPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
              (P.drop (k.toNat + 1)))
            (fun m0 h => rur_termArrayAt_mono hStExt1 _ m0 h)
            (by framecalc using h2 :
              (RurTermArrayAt stC (tPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
                (P.drop (k.toNat + 1)) ⋆ _) m1)
          have hSp1 := rur_termArrayAt_split (st := st1) (p := tPtr) P k.toNat hkLt
          have hPackT : ((RurTermAt st1 (tPtr + BitVec.ofNat 64 (32 * k.toNat)) (P[k.toNat]'hkLt) ⋆
              (RurTermArrayAt st1 tPtr (P.take k.toNat) ⋆
               RurTermArrayAt st1 (tPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
                 (P.drop (k.toNat + 1)))) ⋆
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ TvP ⋆
               WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆
               WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆
               cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
               FmpqPolyArrayAt st1 coordsPtr coords ⋆
               WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R)) m1 := by fperm h3
          rw [← hSp1] at hPackT; fperm hPackT
        constructor
        · intro _ hTVarsK TvP ⟨Qt, hDivT⟩ hm1; wp_unfold
          refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
          have hm1t := hRestT1 hm1
          apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, arenaPtr, st1, ar1, Acc, TvP, alSumC, alResC, alTv1, dSumC, dResC, dTv1,
            cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
            RurTermArrayAt st1 tPtr P ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆
            WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R,
            hSt1Wf, hAr1Wf, by fperm hm1t, ?_⟩
          dsimp only; intro rcA st2 ar2 alSum2 dSum2 m2 _ hSt2Wf hStExt12 hAr2Wf hArExt12 _ _
          have hStExt02 := PoolState.Extends.trans hStExt01 hStExt12
          have hArExt02 := ArenaState.Extends.trans hArExt01 hArExt12
          constructor
          · intro _ hm2; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
            have hResSl := rur_withDom_atCap_to_slotCap (by framecalc using hm2 :
              (WithDom (FmpqPolyAtCap st2 resPtr Acc alResC) dResC ⋆ _) m2)
            have hResNeS : resPtr ≠ sumPtr := rur_slotCap_atCap_ne (by framecalc using hResSl :
              (WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
               WithDom (FmpqPolyAtCap st2 sumPtr (qPolyAdd Acc TvP) alSum2) dSum2 ⋆ _) m2)
            have hUnp2 : (FlintArenaAt arenaPtr ar2 ⋆
                WithDom (FmpqPolySlotCap resPtr alResC) dResC ⋆
                WithDom (FmpqPolyAtCap st2 sumPtr (qPolyAdd Acc TvP) alSum2) dSum2 ⋆
                cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
                WithDom (FmpqPolyAtCap st2 tv TvP alTv1) dTv1 ⋆
                cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
                RurTermArrayAt st1 tPtr P ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆
                WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R) m2 := by
              unfold FlintPolyCtxPtrs at hResSl; fperm hResSl
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
            refine ⟨st2, ar2, qPolyAdd Acc TvP, alResC, alSum2, dResC, dSum2,
              cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
              WithDom (FmpqPolyAtCap st2 tv TvP alTv1) dTv1 ⋆
              cell64 polyPtr tPtr ⋆ cell64 (polyPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
              RurTermArrayAt st1 tPtr P ⋆ FmpqPolyArrayAt st1 coordsPtr coords ⋆
              WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ R,
              hSt2Wf, hAr2Wf, ?_, ?_⟩
            · unfold FmpqPolyUnaryCapPre; simp only [hResNeS, ↓reduceIte]; fperm hUnp2
            · dsimp only; intro rcS ar3 alRes3 dRes3 m3 _ hAr3Wf hArExt23 _ _
              have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
              constructor
              · intro _ hm3; wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm3
                simp only [hResNeS, ↓reduceIte] at hm3
                have hTvSl := rur_withDom_atCap_to_slotCap (by framecalc using hm3 :
                  (WithDom (FmpqPolyAtCap st2 tv TvP alTv1) dTv1 ⋆ _) m3)
                have hSumSl := rur_withDom_atCap_to_slotCap (by framecalc using hTvSl :
                  (WithDom (FmpqPolyAtCap st2 sumPtr (qPolyAdd Acc TvP) alSum2) dSum2 ⋆ _) m3)
                have hTa3 := rur_sep_lift_l (P' := RurTermArrayAt st2 tPtr P)
                  (fun m0 h => rur_termArrayAt_mono hStExt12 P m0 h)
                  (by framecalc using hSumSl : (RurTermArrayAt st1 tPtr P ⋆ _) m3)
                have hCo3 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hTa3 :
                  (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m3)
                have hM3 := rur_withDom_atCap_mono_sep hStExt12 (by framecalc using hCo3 :
                  (WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ _) m3)
                have hk1 : (k + 1).toNat = k.toNat + 1 := by
                  change (k + 1#64).toNat = k.toNat + 1
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                obtain ⟨Qnx, hDivNx⟩ := rur_divrem_add hMnorm hMge2 hDivK hDivT
                have hDivTake : ∃ Qx, qPolyDivremSpec Qx (qPolyAdd Acc TvP)
                    (rurComposePoly (P.take (k + 1).toNat) coords) M := by
                  rw [hk1, List.take_succ_eq_append_getElem hkLt]
                  exact ⟨Qnx, rur_divrem_of_norm_eq
                    (rur_composePoly_snoc (P.take k.toNat) (P[k.toNat]'hkLt) coords).symm hDivNx⟩
                refine ih (k + 1, ()) m3 (by dsimp only; rw [hk1]; omega)
                  ⟨by rw [hk1]; omega, fun j hj hjL => ?_, st2, ar3, alRes3, alTv1, alSum2,
                   dRes3, dTv1, dSum2, qPolyAdd Acc TvP, hSt2Wf, hStExt02, hAr3Wf, hArExt03,
                   hDivTake, by unfold FlintPolyCtxPtrs; framecalc using hM3⟩
                rw [hk1] at hj
                by_cases hjEq : j = k.toNat
                · subst hjEq; exact hTVarsK
                · exact hVarsOk j (by omega) hjL
              · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm3
                simp only [hResNeS, ↓reduceIte] at hm3
                have hRet1 := rur_retire_withDom (by framecalc using hm3 :
                  (FlintArenaAt arenaPtr ar3 ⋆
                   WithDom (FmpqPolyAtCap st2 tv TvP alTv1) dTv1 ⋆ _) m3)
                have hRet2 := rur_retire_withDom (by framecalc using hRet1 :
                  (FlintArenaAt arenaPtr _ ⋆
                   WithDom (FmpqPolyAtCap st2 sumPtr (qPolyAdd Acc TvP) alSum2) dSum2 ⋆ _) m3)
                have hSl := rur_withDom_slotCap_to_withDom_slot (by framecalc using hRet2 :
                  (WithDom (FmpqPolySlotCap resPtr alRes3) dRes3 ⋆ _) m3)
                have hTa3 := rur_sep_lift_l (P' := RurTermArrayAt st2 tPtr P)
                  (fun m0 h => rur_termArrayAt_mono hStExt12 P m0 h)
                  (by framecalc using hSl : (RurTermArrayAt st1 tPtr P ⋆ _) m3)
                have hCo3 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hTa3 :
                  (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m3)
                have hM3 := rur_withDom_atCap_mono_sep hStExt12 (by framecalc using hCo3 :
                  (WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ _) m3)
                have hP := hRepackP (mX := m3) (ResP := WithDom (FmpqPolySlot resPtr) dRes3)
                  (by unfold FlintPolyCtxPtrs; framecalc using hM3)
                exact (hQ 0#64 st2 ((ar3.retire dTv1).retire dSum2) dRes3 m3 (Or.inl rfl) hSt2Wf
                  hStExt02 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr3Wf))
                  (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.trans
                    (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
                  (by decide) (by fperm hP)
          · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hm2 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
               WithDom (FmpqPolyAtCap st2 tv TvP alTv1) dTv1 ⋆ _) m2)
            have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
               WithDom (FmpqPolySlotCap sumPtr alSum2) dSum2 ⋆ _) m2)
            have hSl := rur_withDom_slotCap_to_withDom_slot (rur_withDom_atCap_to_slotCap
              (by framecalc using hRet2 :
                (WithDom (FmpqPolyAtCap st2 resPtr Acc alResC) dResC ⋆ _) m2))
            have hTa2 := rur_sep_lift_l (P' := RurTermArrayAt st2 tPtr P)
              (fun m0 h => rur_termArrayAt_mono hStExt12 P m0 h)
              (by framecalc using hSl : (RurTermArrayAt st1 tPtr P ⋆ _) m2)
            have hCo2 := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hTa2 :
              (FmpqPolyArrayAt st1 coordsPtr coords ⋆ _) m2)
            have hM2 := rur_withDom_atCap_mono_sep hStExt12 (by framecalc using hCo2 :
              (WithDom (FmpqPolyAtCap st1 modPtr M allocM) dM ⋆ _) m2)
            have hP := hRepackP (mX := m2) (ResP := WithDom (FmpqPolySlot resPtr) dResC)
              (by framecalc using hM2)
            exact (hQ 0#64 st2 ((ar2.retire dTv1).retire dSum2) dResC m2 (Or.inl rfl) hSt2Wf
              hStExt02 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr2Wf))
              (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.trans
                (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
              (by decide) (by fperm hP)
        · intro hRcNe1 hm1; wp_unfold; refine ⟨fun _ => ?_, fun heq => absurd heq hRcNe1⟩
          have hm1t := hRestT1 hm1
          have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hm1t :
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆
             WithDom (FmpqPolySlotCap tv alTv1) dTv1 ⋆ _) m1)
          have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 _ ⋆
             WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆ _) m1)
          have hSl := rur_withDom_slotCap_to_withDom_slot (rur_withDom_atCap_to_slotCap
            (by framecalc using hRet2 :
              (WithDom (FmpqPolyAtCap st1 resPtr Acc alResC) dResC ⋆ _) m1))
          have hP := hRepackP (mX := m1) (ResP := WithDom (FmpqPolySlot resPtr) dResC)
            (by framecalc using hSl)
          exact (hQ rcT st1 ((ar1.retire dTv1).retire dSumC) dResC m1 hRcT hSt1Wf hStExt01
            (ArenaState.Wf.retire (ArenaState.Wf.retire hAr1Wf))
            (ArenaState.Extends.trans hArExt01 (ArenaState.Extends.trans
              (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).2
            hRcNe1 (by fperm hP)
      · intro hkGeBv
        have hkEq : k.toNat = P.length := by
          have : ¬ k.toNat < (BitVec.ofNat 64 P.length).toNat := by c0_grind
          omega
        rw [hkEq, List.take_length] at hDivK
        have hPVars : rurPolyVarsOk coords.length P := by
          intro t' ht'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
          exact hVarsOk j (by omega) hj
        have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hmL :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
           WithDom (FmpqPolySlotCap tv alTvC) dTvC ⋆ _) ml)
        have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC _ ⋆
           WithDom (FmpqPolySlotCap sumPtr alSumC) dSumC ⋆ _) ml)
        have hAt := rur_withDom_atCap_to_withDom_at (by framecalc using hRet2 :
          (WithDom (FmpqPolyAtCap stC resPtr Acc alResC) dResC ⋆ _) ml)
        have hP := hRepackP (mX := ml) (ResP := WithDom (FmpqPolyAt stC resPtr Acc) dResC)
          (by framecalc using hAt)
        exact (hQ 1#64 stC ((arC.retire dTvC).retire dSumC) dResC ml (Or.inr (Or.inl rfl)) hStCWf
          hStExtC (ArenaState.Wf.retire (ArenaState.Wf.retire hArCWf))
          (ArenaState.Extends.trans hArExtC (ArenaState.Extends.trans
            (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))).1
          rfl hPVars Acc ⟨Qk, hDivK⟩ (by fperm hP)

/-! ## 6. Function 11: `brep_rur_check_eqs_wp` -/

public theorem brep_rur_check_eqs_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hCompPoly : Γ.Has "brep_rur_compose_poly_mod" brepRurComposePolyModSpec)
    (hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec) :
    ∀ xs m Q X, brepRurCheckEqsSpec xs m Q X → Func.wp Γ brep_rur_check_eqs.body xs m Q X := by
  dsimp [brep_rur_check_eqs]
  rintro ⟨ctxPtr, nfPtr, certPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, F, eqs, ineqs, coords, R, hStWf, hArWf, hCtx, hQ⟩
  obtain ⟨Pz, allocM, dM, hWf, hNf⟩ := rur_fieldAt_unpack_minPoly
    (by framecalc using hCtx : (BrepRurFieldAt st nfPtr F ⋆ _) m)
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hNf : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m)
  have hMGe2 : 2 ≤ F.minPoly.length := hWf.2.1
  have hMLenNat : (BitVec.ofNat 64 F.minPoly.length).toNat = F.minPoly.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNfBack := rur_fieldAt_repack_minPoly hWf (PoolState.Extends.refl st) (m := m)
    (by framecalc using hNf)
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆ cell64 ctxPtr poolPtr ⋆
      cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      BrepRurFieldAt st nfPtr F ⋆ BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hNfBack; fperm hNfBack
  unfold Func.wp brep_rur_check_eqs_body; wp_unfold
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp0),
    BitVec.ofNat 64 F.minPoly.length, hLdMLen, ?_⟩
  apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
  dsimp only; intro remPtr ar1 m1 hAr1Wf hArExt1 hAlRem
  rcases hAlRem with ⟨rfl, _, hm1⟩ | ⟨_, hRemNe, _, hm1⟩
  · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    exact hQ 2#64 st ar1 m1 (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1
      (fun h => absurd h (by decide)) (by unfold FlintPolyCtxPtrs; framecalc using hm1)
  · wp_unfold; refine ⟨fun h0 => absurd h0 hRemNe, fun _ => ?_⟩
    have hRemSl := rur_withDom_slotCap_to_withDom_slot (by framecalc using hm1 :
      (WithDom (FmpqPolySlotCap remPtr (BitVec.ofNat 64 F.minPoly.length).toNat)
        (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆ _) m1)
    rcases sep_iff.mp (by framecalc using hRemSl :
        (BrepRurCertAt st certPtr eqs ineqs coords ⋆ _) m1) with
      ⟨mCert, mRC, huC, hdC, ⟨eqPtr, ineqPtr, coordPtr, hEq56, hIq56, hCo56, hCertCells⟩, hmRC⟩
    have hFlat1 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar1 ⋆
        WithDom (FmpqPolySlot remPtr)
          (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆
        BrepRurFieldAt st nfPtr F ⋆
        cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
        cell64 (certPtr + 16#64) ineqPtr ⋆
        cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
        cell64 (certPtr + 32#64) coordPtr ⋆
        cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
        RurPolyArrayAt st eqPtr eqs ⋆ RurIneqArrayAt st ineqPtr ineqs ⋆
        FmpqPolyArrayAt st coordPtr coords ⋆ R) m1 := by
      have h0 := sep_iff.mpr ⟨mCert, mRC, huC, hdC, hCertCells, hmRC⟩
      unfold FlintPolyCtxPtrs; fperm h0
    have hEqNat : (BitVec.ofNat 64 eqs.length).toNat = eqs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCoNat : (BitVec.ofNat 64 coords.length).toNat = coords.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hRetireFinish : ∀ {stX : PoolState} {arX : ArenaState} {dRemX : BitVec 64 → Prop}
        {mX : Mem 64}, arX.Wf → ar.Extends arX →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆ WithDom (FmpqPolySlot remPtr) dRemX ⋆
         BrepRurFieldAt stX nfPtr F ⋆
         cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
         cell64 (certPtr + 16#64) ineqPtr ⋆
         cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
         cell64 (certPtr + 32#64) coordPtr ⋆
         cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
         RurPolyArrayAt stX eqPtr eqs ⋆ RurIneqArrayAt stX ineqPtr ineqs ⋆
         FmpqPolyArrayAt stX coordPtr coords ⋆ R) mX →
        ∃ arF : ArenaState, arF.Wf ∧ ar.Extends arF ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arF ⋆ BrepRurFieldAt stX nfPtr F ⋆
           BrepRurCertAt stX certPtr eqs ineqs coords ⋆ R) mX := by
      intro stX arX dRemX mX hAW hAE hmX
      have hRet := rur_ctxPtrs_retire_withDom (by framecalc using hmX :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆
         WithDom (FmpqPolySlot remPtr) dRemX ⋆ _) mX)
      have hGrp : ((cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
          cell64 (certPtr + 16#64) ineqPtr ⋆
          cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
          cell64 (certPtr + 32#64) coordPtr ⋆
          cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
          RurPolyArrayAt stX eqPtr eqs ⋆ RurIneqArrayAt stX ineqPtr ineqs ⋆
          FmpqPolyArrayAt stX coordPtr coords) ⋆
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX (arX.retire dRemX) ⋆
           BrepRurFieldAt stX nfPtr F ⋆ R)) mX := by
        fperm hRet
      have hCert := rur_sep_lift_l (P' := BrepRurCertAt stX certPtr eqs ineqs coords)
        (fun _ h => ⟨eqPtr, ineqPtr, coordPtr, hEq56, hIq56, hCo56, h⟩) hGrp
      exact ⟨arX.retire dRemX, ArenaState.Wf.retire hAW,
        ArenaState.Extends.trans hAE (ArenaState.Extends.retire arX _), by fperm hCert⟩
    refine ⟨eqPtr, loadVal_cell64 (by framecalc using hFlat1),
      BitVec.ofNat 64 eqs.length, loadVal_cell64 (by framecalc using hFlat1),
      coordPtr, loadVal_cell64 (by framecalc using hFlat1),
      BitVec.ofNat 64 coords.length, loadVal_cell64 (by framecalc using hFlat1), ?_⟩
    refine wp_loop_inv
      (fun (j, ()) ml =>
        j.toNat ≤ eqs.length ∧
        (∀ (i : Nat) (hi : i < j.toNat) (hiL : i < eqs.length),
          rurPolyVarsOk coords.length (eqs[i]'hiL) ∧
          ∃ q : FmpqPoly, qPolyDivremSpec q [] (rurComposePoly (eqs[i]'hiL) coords) F.minPoly) ∧
        ∃ (stC : PoolState) (arC : ArenaState) (dRemC : BitVec 64 → Prop),
          stC.Wf ∧ st.Extends stC ∧ arC.Wf ∧ ar.Extends arC ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆ WithDom (FmpqPolySlot remPtr) dRemC ⋆
           BrepRurFieldAt stC nfPtr F ⋆
           cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
           cell64 (certPtr + 16#64) ineqPtr ⋆
           cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
           cell64 (certPtr + 32#64) coordPtr ⋆
           cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
           RurPolyArrayAt stC eqPtr eqs ⋆ RurIneqArrayAt stC ineqPtr ineqs ⋆
           FmpqPolyArrayAt stC coordPtr coords ⋆ R) ml)
      (fun (j, ()) _ => eqs.length - j.toNat)
      (fun _ hJ => by
        wp_unfold
        exact hJ (0#64, ()) m1 ⟨Nat.zero_le _, fun i hi _ => by change i < 0 at hi; omega,
          st, ar1, inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat),
          hStWf, PoolState.Extends.refl st, hAr1Wf, hArExt1, hFlat1⟩)
      (fun _ ⟨j, ⟨⟩⟩ ml ⟨hjLe, hEqsOk, stC, arC, dRemC, hStCWf, hStExtC, hArCWf, hArExtC,
        hmL⟩ ih => ?_)
    wp_unfold; constructor
    · intro hjLtBv
      have hjLt : j.toNat < eqs.length := by
        have : j.toNat < (BitVec.ofNat 64 eqs.length).toNat := by c0_grind
        omega
      have hPtrJ : eqPtr + j * (16 : BitVec 64) = eqPtr + BitVec.ofNat 64 (16 * j.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have hSpE := rur_polyArrayAt_split (st := stC) (p := eqPtr) eqs j.toNat hjLt
      rcases sep_iff.mp (by framecalc using hmL : (BrepRurFieldAt stC nfPtr F ⋆ _) ml) with
        ⟨mNfC, mRNfC, huN, hdN, ⟨PzC, hWfC, hmNfBody⟩, hmRNfC⟩
      have hmUnp : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stC arC ⋆
          WithDom (FmpqPolySlot remPtr) dRemC ⋆
          RurPolyAt stC (eqPtr + BitVec.ofNat 64 (16 * j.toNat)) (eqs[j.toNat]'hjLt) ⋆
          FmpqPolyArrayAt stC coordPtr coords ⋆ FmpqPolyAt stC nfPtr F.minPoly ⋆
          (QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
           BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆
           cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
           cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
           cell64 (certPtr + 16#64) ineqPtr ⋆
           cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
           cell64 (certPtr + 32#64) coordPtr ⋆
           cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
           RurPolyArrayAt stC eqPtr (eqs.take j.toNat) ⋆
           RurPolyArrayAt stC (eqPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
             (eqs.drop (j.toNat + 1)) ⋆
           RurIneqArrayAt stC ineqPtr ineqs ⋆ R)) ml := by
        have h0 := sep_iff.mpr ⟨mNfC, mRNfC, huN, hdN, hmNfBody, hmRNfC⟩
        rw [hSpE] at h0; fperm h0
      apply wp_call_of_spec; apply hCompPoly; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, stC, arC, eqs[j.toNat]'hjLt, coords, F.minPoly, dRemC, _,
        hStCWf, hArCWf, hRemNe, hCoNat.symm, hCo56, hWfC.1.1, hWfC.2.1,
        by rw [hPtrJ]; exact hmUnp, ?_⟩
      dsimp only; intro rcC st1 ar1 dRem1 m1 hRcC hSt1Wf hStExt1 hAr1Wf hArExt1
      have hStExt01 := PoolState.Extends.trans hStExtC hStExt1
      have hArExt01 := ArenaState.Extends.trans hArExtC hArExt1
      have hRestAll : ∀ {RemP : Mem 64 → Prop},
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ RemP ⋆
           RurPolyAt st1 (eqPtr + j * 16) (eqs[j.toNat]'hjLt) ⋆
           FmpqPolyArrayAt st1 coordPtr coords ⋆ FmpqPolyAt st1 nfPtr F.minPoly ⋆
           (QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
            BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆
            cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
            cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
            cell64 (certPtr + 16#64) ineqPtr ⋆
            cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
            cell64 (certPtr + 32#64) coordPtr ⋆
            cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
            RurPolyArrayAt stC eqPtr (eqs.take j.toNat) ⋆
            RurPolyArrayAt stC (eqPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
              (eqs.drop (j.toNat + 1)) ⋆
            RurIneqArrayAt stC ineqPtr ineqs ⋆ R)) m1 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ RemP ⋆ BrepRurFieldAt st1 nfPtr F ⋆
           cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
           cell64 (certPtr + 16#64) ineqPtr ⋆
           cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
           cell64 (certPtr + 32#64) coordPtr ⋆
           cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
           RurPolyArrayAt st1 eqPtr eqs ⋆ RurIneqArrayAt st1 ineqPtr ineqs ⋆
           FmpqPolyArrayAt st1 coordPtr coords ⋆ R) m1 := by
        intro RemP hm1
        rw [hPtrJ] at hm1
        have h1 := rur_sep_lift_l (P' := QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)))
          (fun _ h => rur_qqbarIsoAt_mono hStExt1 h)
          (by framecalc using hm1 :
            (QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆ _) m1)
        have h2 := rur_bigRatAtRat_mono_sep hStExt1 (by framecalc using h1 :
          (BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ _) m1)
        have h3 := rur_bigRatAtRat_mono_sep hStExt1 (by framecalc using h2 :
          (BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆ _) m1)
        have h4 := rur_sep_lift_l (P' := RurPolyArrayAt st1 eqPtr (eqs.take j.toNat))
          (fun m0 h => rur_polyArrayAt_mono hStExt1 _ m0 h)
          (by framecalc using h3 : (RurPolyArrayAt stC eqPtr (eqs.take j.toNat) ⋆ _) m1)
        have h5 := rur_sep_lift_l
          (P' := RurPolyArrayAt st1 (eqPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
            (eqs.drop (j.toNat + 1)))
          (fun m0 h => rur_polyArrayAt_mono hStExt1 _ m0 h)
          (by framecalc using h4 :
            (RurPolyArrayAt stC (eqPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
              (eqs.drop (j.toNat + 1)) ⋆ _) m1)
        have h6 := rur_sep_lift_l (P' := RurIneqArrayAt st1 ineqPtr ineqs)
          (fun m0 h => rur_ineqArrayAt_mono hStExt1 _ m0 h)
          (by framecalc using h5 : (RurIneqArrayAt stC ineqPtr ineqs ⋆ _) m1)
        have hSp1 := rur_polyArrayAt_split (st := st1) (p := eqPtr) eqs j.toNat hjLt
        have hGrpE : ((RurPolyAt st1 (eqPtr + BitVec.ofNat 64 (16 * j.toNat)) (eqs[j.toNat]'hjLt) ⋆
            (RurPolyArrayAt st1 eqPtr (eqs.take j.toNat) ⋆
             RurPolyArrayAt st1 (eqPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
               (eqs.drop (j.toNat + 1)))) ⋆
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ RemP ⋆
             FmpqPolyAt st1 nfPtr F.minPoly ⋆
             QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
             BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
             cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
             cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
             cell64 (certPtr + 16#64) ineqPtr ⋆
             cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
             cell64 (certPtr + 32#64) coordPtr ⋆
             cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
             RurIneqArrayAt st1 ineqPtr ineqs ⋆ FmpqPolyArrayAt st1 coordPtr coords ⋆ R)) m1 := by
          fperm h6
        rw [← hSp1] at hGrpE
        have hGrpNf : ((FmpqPolyAt st1 nfPtr F.minPoly ⋆
            QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
            BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
            cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ RemP ⋆
             cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
             cell64 (certPtr + 16#64) ineqPtr ⋆
             cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
             cell64 (certPtr + 32#64) coordPtr ⋆
             cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
             RurPolyArrayAt st1 eqPtr eqs ⋆ RurIneqArrayAt st1 ineqPtr ineqs ⋆
             FmpqPolyArrayAt st1 coordPtr coords ⋆ R)) m1 := by fperm hGrpE
        have hNf' := rur_sep_lift_l (P' := BrepRurFieldAt st1 nfPtr F)
          (fun _ h => ⟨PzC, hWfC, h⟩) hGrpNf
        fperm hNf'
      constructor
      · intro _ hVarsJ Rp ⟨Qj, hDivJ⟩ hm1; wp_unfold
        refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
          ⟨fun hne => absurd rfl hne, fun _ => ?_⟩⟩
        have hm1r := hRestAll hm1
        have hAtR := withDom_elim (by framecalc using hm1r :
          (WithDom (FmpqPolyAt st1 remPtr Rp) dRem1 ⋆ _) m1)
        apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
        refine ⟨st1, Rp, _, hSt1Wf, hAtR, ?_⟩
        dsimp only; wp_unfold
        have hSl1 := rur_withDom_at_to_slot (by framecalc using hm1r :
          (WithDom (FmpqPolyAt st1 remPtr Rp) dRem1 ⋆ _) m1)
        constructor
        · intro _
          obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetireFinish hAr1Wf hArExt01 (by fperm hSl1)
          exact hQ 0#64 st1 arF m1 (Or.inl rfl) hSt1Wf hStExt01 hArFWf hArFExt
            (fun h => absurd h (by decide)) hFin
        · intro hNz
          have hRnil : Rp = [] := by
            by_cases h0 : Rp = []
            · exact h0
            · simp [h0] at hNz
          rw [hRnil] at hDivJ
          have hj1 : (j + 1).toNat = j.toNat + 1 := by
            change (j + 1#64).toNat = j.toNat + 1
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine ih (j + 1, ()) m1 (by dsimp only; rw [hj1]; omega)
            ⟨by rw [hj1]; omega, fun i hi hiL => ?_, st1, ar1, dRem1, hSt1Wf, hStExt01,
             hAr1Wf, hArExt01, by fperm hSl1⟩
          rw [hj1] at hi
          by_cases hiEq : i = j.toNat
          · subst hiEq; exact ⟨hVarsJ, Qj, hDivJ⟩
          · exact hEqsOk i (by omega) hiL
      · intro hRcNe1 hm1; wp_unfold
        have hm1r := hRestAll hm1
        obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetireFinish hAr1Wf hArExt01 hm1r
        constructor
        · intro _
          exact hQ 2#64 st1 arF m1 (Or.inr (Or.inr rfl)) hSt1Wf hStExt01 hArFWf hArFExt
            (fun h => absurd h (by decide)) hFin
        · intro _; constructor
          · intro _
            exact hQ 0#64 st1 arF m1 (Or.inl rfl) hSt1Wf hStExt01 hArFWf hArFExt
              (fun h => absurd h (by decide)) hFin
          · intro hEq1; exact absurd hEq1 hRcNe1
    · intro hjGeBv
      have hjEq : j.toNat = eqs.length := by
        have : ¬ j.toNat < (BitVec.ofNat 64 eqs.length).toNat := by c0_grind
        omega
      obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetireFinish hArCWf hArExtC hmL
      refine hQ 1#64 stC arF ml (Or.inr (Or.inl rfl)) hStCWf hStExtC hArFWf hArFExt ?_ hFin
      intro _ fj hfj
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfj
      exact hEqsOk i (by omega) hi

/-! ## 7. Function 12: `brep_rur_check_ineqs_wp` -/

private theorem rur_check_ineqs_rest_all
    {qctxPtr polyC arbC poolC arenaC scrPtr nfPtr certPtr eqPtr ineqPtr coordPtr sgnBox k :
      BitVec 64}
    {scrCap : Nat} {stC st1 : PoolState} {ar1 : ArenaState}
    {F : RurFieldModel} {PzC : FmpzPoly} {eqs : List RurPolyModel}
    {ineqs : List RurIneqModel} {coords : List FmpqPoly} {sgnC : BitVec 64}
    {RemP R : Mem 64 → Prop} {m1 : Mem 64}
    (hkLt : k.toNat < ineqs.length) (hScrLtC : scrCap < 2 ^ 58)
    (hStExt1 : stC.Extends st1) (hWfC : RurFieldAlgebraWf F)
    (hKind64 : (ineqs[k.toNat]'hkLt).kind < 2 ^ 64)
    (hPtrK : ineqPtr + k * (24 : BitVec 64) = ineqPtr + BitVec.ofNat 64 (24 * k.toNat))
    (hm1 : (FlintPolyCtxPtrs polyC poolC arenaC st1 ar1 ⋆ RemP ⋆
      RurPolyAt st1 (ineqPtr + k * 24) (ineqs[k.toNat]'hkLt).poly ⋆
      FmpqPolyArrayAt st1 coordPtr coords ⋆ FmpqPolyAt st1 nfPtr F.minPoly ⋆
      (cell64 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat) + 16#64)
        (BitVec.ofNat 64 (ineqs[k.toNat]'hkLt).kind) ⋆
       cell64 qctxPtr polyC ⋆ cell64 (qctxPtr + 8#64) arbC ⋆
       cell64 arbC poolC ⋆ cell64 (arbC + 8#64) scrPtr ⋆
       cell64 (arbC + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
       cell64 sgnBox sgnC ⋆
       QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
       cell64 (certPtr + 16#64) ineqPtr ⋆
       cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
       cell64 (certPtr + 32#64) coordPtr ⋆
       cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
       RurPolyArrayAt stC eqPtr eqs ⋆
       RurIneqArrayAt stC ineqPtr (ineqs.take k.toNat) ⋆
       RurIneqArrayAt stC (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
         (ineqs.drop (k.toNat + 1)) ⋆ R)) m1) :
    (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ RemP ⋆ cell64 sgnBox sgnC ⋆
     BrepRurFieldAt st1 nfPtr F ⋆
     cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
     cell64 (certPtr + 16#64) ineqPtr ⋆
     cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
     cell64 (certPtr + 32#64) coordPtr ⋆
     cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
     RurPolyArrayAt st1 eqPtr eqs ⋆ RurIneqArrayAt st1 ineqPtr ineqs ⋆
     FmpqPolyArrayAt st1 coordPtr coords ⋆ R) m1 := by
  let iq := ineqs[k.toNat]'hkLt
  rw [hPtrK] at hm1
  have h1 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyC)
    (arbPtr := arbC) (poolPtr := poolC) (arenaPtr := arenaC) (scrPtr := scrPtr)
    (st := st1) (ar := ar1) (m := m1) hScrLtC (by framecalc using hm1)
  have h2 := rur_sep_lift_l
    (P' := QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)))
    (fun _ h => rur_qqbarIsoAt_mono hStExt1 h)
    (by framecalc using h1 : (QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆ _) m1)
  have h3 := rur_bigRatAtRat_mono_sep hStExt1 (by framecalc using h2 :
    (BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ _) m1)
  have h4 := rur_bigRatAtRat_mono_sep hStExt1 (by framecalc using h3 :
    (BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆ _) m1)
  have h5 := rur_sep_lift_l (P' := RurPolyArrayAt st1 eqPtr eqs)
    (fun m0 h => rur_polyArrayAt_mono hStExt1 _ m0 h)
    (by framecalc using h4 : (RurPolyArrayAt stC eqPtr eqs ⋆ _) m1)
  have h6 := rur_sep_lift_l (P' := RurIneqArrayAt st1 ineqPtr (ineqs.take k.toNat))
    (fun m0 h => rur_ineqArrayAt_mono hStExt1 _ m0 h)
    (by framecalc using h5 : (RurIneqArrayAt stC ineqPtr (ineqs.take k.toNat) ⋆ _) m1)
  have h7 := rur_sep_lift_l
    (P' := RurIneqArrayAt st1 (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
      (ineqs.drop (k.toNat + 1)))
    (fun m0 h => rur_ineqArrayAt_mono hStExt1 _ m0 h)
    (by framecalc using h6 :
      (RurIneqArrayAt stC (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
        (ineqs.drop (k.toNat + 1)) ⋆ _) m1)
  have hGrpIq : ((RurPolyAt st1 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq.poly ⋆
      cell64 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat) + 16#64) (BitVec.ofNat 64 iq.kind)) ⋆
      (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ RemP ⋆ cell64 sgnBox sgnC ⋆
       FmpqPolyAt st1 nfPtr F.minPoly ⋆
       QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
       cell64 (certPtr + 16#64) ineqPtr ⋆
       cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
       cell64 (certPtr + 32#64) coordPtr ⋆
       cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
       RurPolyArrayAt st1 eqPtr eqs ⋆
       RurIneqArrayAt st1 ineqPtr (ineqs.take k.toNat) ⋆
       RurIneqArrayAt st1 (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
         (ineqs.drop (k.toNat + 1)) ⋆
       FmpqPolyArrayAt st1 coordPtr coords ⋆ R)) m1 := by fperm h7
  have hIq1 := rur_sep_lift_l
    (P' := RurIneqAt st1 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq)
    (fun _ h => ⟨hKind64, h⟩) hGrpIq
  have hSp1 := rur_ineqArrayAt_split (st := st1) (p := ineqPtr) ineqs k.toNat hkLt
  have hGrpArr : ((RurIneqAt st1 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq ⋆
      (RurIneqArrayAt st1 ineqPtr (ineqs.take k.toNat) ⋆
       RurIneqArrayAt st1 (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
         (ineqs.drop (k.toNat + 1)))) ⋆
      (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ RemP ⋆ cell64 sgnBox sgnC ⋆
       FmpqPolyAt st1 nfPtr F.minPoly ⋆
       QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
       cell64 (certPtr + 16#64) ineqPtr ⋆
       cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
       cell64 (certPtr + 32#64) coordPtr ⋆
       cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
       RurPolyArrayAt st1 eqPtr eqs ⋆ FmpqPolyArrayAt st1 coordPtr coords ⋆ R)) m1 := by
    fperm hIq1
  rw [← hSp1] at hGrpArr
  have hGrpNf : ((FmpqPolyAt st1 nfPtr F.minPoly ⋆
      QqbarIsoAt st1 (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
      (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ RemP ⋆ cell64 sgnBox sgnC ⋆
       cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
       cell64 (certPtr + 16#64) ineqPtr ⋆
       cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
       cell64 (certPtr + 32#64) coordPtr ⋆
       cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
       RurPolyArrayAt st1 eqPtr eqs ⋆ RurIneqArrayAt st1 ineqPtr ineqs ⋆
       FmpqPolyArrayAt st1 coordPtr coords ⋆ R)) m1 := by fperm hGrpArr
  have hNf' := rur_sep_lift_l (P' := BrepRurFieldAt st1 nfPtr F)
    (fun _ h => ⟨PzC, hWfC, h⟩) hGrpNf
  fperm hNf'

public theorem brep_rur_check_ineqs_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hCompPoly : Γ.Has "brep_rur_compose_poly_mod" brepRurComposePolyModSpec)
    (hPrimSgn : Γ.Has "brep_nf_prim_sgn" brepNfPrimSgnSpec) :
    ∀ xs m Q X, brepRurCheckIneqsSpec xs m Q X → Func.wp Γ brep_rur_check_ineqs.body xs m Q X := by
  dsimp [brep_rur_check_ineqs]
  rintro ⟨qctxPtr, nfPtr, certPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, eqs, ineqs, coords, R,
     hStWf, hArWf, hScrPos, hScrFit, hm, hQ⟩
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨Pz, allocM, dM, hWf, hNf⟩ := rur_fieldAt_unpack_minPoly
    (by framecalc using hQ1 : (BrepRurFieldAt st nfPtr F ⋆ _) m)
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hNf : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m)
  have hMGe2 : 2 ≤ F.minPoly.length := hWf.2.1
  have hMLenNat : (BitVec.ofNat 64 F.minPoly.length).toNat = F.minPoly.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNfBack := rur_fieldAt_repack_minPoly hWf (PoolState.Extends.refl st) (m := m)
    (by framecalc using hNf)
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
      BrepRurFieldAt st nfPtr F ⋆ BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hNfBack; fperm hNfBack
  unfold Func.wp brep_rur_check_ineqs_body; wp_unfold
  refine ⟨polyPtr, loadVal_cell64 (by framecalc using hUnp0),
    arenaPtr, loadVal_cell64 (by framecalc using hUnp0),
    BitVec.ofNat 64 F.minPoly.length, hLdMLen, ?_⟩
  apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
  dsimp only; intro remPtr ar1 m1 hAr1Wf hArExt1 hAlRem
  rcases hAlRem with ⟨rfl, _, hm1⟩ | ⟨_, hRemNe, _, hm1⟩
  · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hCtx := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
      (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
      (st := st) (ar := ar1) (m := m1) hScrCapLt (by unfold FlintPolyCtxPtrs; framecalc using hm1)
    exact hQ 2#64 st ar1 m1 (Or.inr (Or.inr (Or.inl rfl))) hStWf (PoolState.Extends.refl st) hAr1Wf
      hArExt1 (fun h => absurd h (by decide)) (by fperm hCtx)
  · wp_unfold; refine ⟨fun h0 => absurd h0 hRemNe, fun _ => ?_⟩
    have hal8 :
        (((if (8 : BitVec 64).toNat = 0 then 8 else (8 : BitVec 64).toNat) + 7) / 8) * 8 = 8 := rfl
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar1, _, hAr1Wf, by framecalc using hm1, ?_⟩
    dsimp only; intro sgnBox m2 hAlSgn; rw [hal8] at hAlSgn
    rcases hAlSgn with ⟨rfl, hm2⟩ | ⟨_, hSgnNe, _, hAr2Wf, hArExt12, hm2⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hRet := rur_retire_withDom (by framecalc using hm2 :
        (FlintArenaAt arenaPtr ar1 ⋆
         WithDom (FmpqPolySlotCap remPtr (BitVec.ofNat 64 F.minPoly.length).toNat)
           (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆ _) m2)
      have hCtx := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
        (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
        (st := st) (ar := ar1.retire _) (m := m2) hScrCapLt
        (by unfold FlintPolyCtxPtrs; framecalc using hRet)
      exact hQ 2#64 st (ar1.retire _) m2 (Or.inr (Or.inr (Or.inl rfl))) hStWf
        (PoolState.Extends.refl st) (ArenaState.Wf.retire hAr1Wf)
        (ArenaState.Extends.trans hArExt1 (ArenaState.Extends.retire _ _))
        (fun h => absurd h (by decide)) (by fperm hCtx)
    · wp_unfold; refine ⟨fun h0 => absurd h0 hSgnNe, fun _ => ?_⟩
      let ar2 := ar1.bump 8
      have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
      have hRemSl := rur_withDom_slotCap_to_withDom_slot (by framecalc using hm2 :
        (WithDom (FmpqPolySlotCap remPtr (BitVec.ofNat 64 F.minPoly.length).toNat)
          (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆ _) m2)
      obtain ⟨initSgn, hSgnCell⟩ : ∃ w, (cell64 sgnBox w ⋆
          (FlintArenaAt arenaPtr ar2 ⋆
           WithDom (FmpqPolySlot remPtr)
             (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆
           cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
           cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
           cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
           BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
           BrepRurFieldAt st nfPtr F ⋆ BrepRurCertAt st certPtr eqs ineqs coords ⋆ R)) m2 := by
        rcases sep_iff.mp (by framecalc using hRemSl : (region sgnBox 8 ⋆ _) m2) with
          ⟨mS, mRS, huS, hdS, hRegS, hmRS⟩
        obtain ⟨w, hcw⟩ := rur_region8_to_cell64 hRegS
        exact ⟨w, by have h0 := sep_iff.mpr ⟨mS, mRS, huS, hdS, hcw, hmRS⟩; fperm h0⟩
      have hQctx2 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
        (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
        (st := st) (ar := ar2) (m := m2) hScrCapLt
        (by unfold FlintPolyCtxPtrs; framecalc using hSgnCell)
      rcases sep_iff.mp (by framecalc using hQctx2 :
          (BrepRurCertAt st certPtr eqs ineqs coords ⋆ _) m2) with
        ⟨mCert, mRC, huC, hdC, ⟨eqPtr, ineqPtr, coordPtr, hEq56, hIq56, hCo56, hCertCells⟩, hmRC⟩
      have hFlat2 : (QqbarCtxAt qctxPtr st ar2 scrPtr scrCap ⋆
          WithDom (FmpqPolySlot remPtr)
            (inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat)) ⋆
          cell64 sgnBox initSgn ⋆ BrepRurFieldAt st nfPtr F ⋆
          cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
          cell64 (certPtr + 16#64) ineqPtr ⋆
          cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
          cell64 (certPtr + 32#64) coordPtr ⋆
          cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
          RurPolyArrayAt st eqPtr eqs ⋆ RurIneqArrayAt st ineqPtr ineqs ⋆
          FmpqPolyArrayAt st coordPtr coords ⋆ R) m2 := by
        have h0 := sep_iff.mpr ⟨mCert, mRC, huC, hdC, hCertCells, hmRC⟩; fperm h0
      have hIqNat : (BitVec.ofNat 64 ineqs.length).toNat = ineqs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hCoNat : (BitVec.ofNat 64 coords.length).toNat = coords.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hRetireFinish : ∀ {stX : PoolState} {arX : ArenaState} {dRemX : BitVec 64 → Prop}
          {sgnX : BitVec 64} {mX : Mem 64}, arX.Wf → ar.Extends arX →
          (QqbarCtxAt qctxPtr stX arX scrPtr scrCap ⋆ WithDom (FmpqPolySlot remPtr) dRemX ⋆
           cell64 sgnBox sgnX ⋆ BrepRurFieldAt stX nfPtr F ⋆
           cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
           cell64 (certPtr + 16#64) ineqPtr ⋆
           cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
           cell64 (certPtr + 32#64) coordPtr ⋆
           cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
           RurPolyArrayAt stX eqPtr eqs ⋆ RurIneqArrayAt stX ineqPtr ineqs ⋆
           FmpqPolyArrayAt stX coordPtr coords ⋆ R) mX →
          ∃ arF : ArenaState, arF.Wf ∧ ar.Extends arF ∧
            (QqbarCtxAt qctxPtr stX arF scrPtr scrCap ⋆ BrepRurFieldAt stX nfPtr F ⋆
             BrepRurCertAt stX certPtr eqs ineqs coords ⋆ R) mX := by
        intro stX arX dRemX sgnX mX hAW hAE hmX
        have hR1 := rur_qqbarCtx_retire_withDom (by framecalc using hmX :
          (QqbarCtxAt qctxPtr stX arX scrPtr scrCap ⋆ WithDom (FmpqPolySlot remPtr) dRemX ⋆ _) mX)
        have hRegS := rur_sep_lift_l (P' := region sgnBox 8) (fun _ h => cell64_to_region h)
          (by framecalc using hR1 : (cell64 sgnBox sgnX ⋆ _) mX)
        have hR2 := rur_qqbarCtx_retire_region (by decide : 8 ≤ 2 ^ 64)
          (by framecalc using hRegS :
            (QqbarCtxAt qctxPtr stX (arX.retire dRemX) scrPtr scrCap ⋆ region sgnBox 8 ⋆ _) mX)
        have hGrp : ((cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
            cell64 (certPtr + 16#64) ineqPtr ⋆
            cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
            cell64 (certPtr + 32#64) coordPtr ⋆
            cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
            RurPolyArrayAt stX eqPtr eqs ⋆ RurIneqArrayAt stX ineqPtr ineqs ⋆
            FmpqPolyArrayAt stX coordPtr coords) ⋆
            (QqbarCtxAt qctxPtr stX ((arX.retire dRemX).retire (inRange sgnBox 8)) scrPtr scrCap ⋆
             BrepRurFieldAt stX nfPtr F ⋆ R)) mX := by fperm hR2
        have hCert := rur_sep_lift_l (P' := BrepRurCertAt stX certPtr eqs ineqs coords)
          (fun _ h => ⟨eqPtr, ineqPtr, coordPtr, hEq56, hIq56, hCo56, h⟩) hGrp
        exact ⟨(arX.retire dRemX).retire (inRange sgnBox 8),
          ArenaState.Wf.retire (ArenaState.Wf.retire hAW),
          ArenaState.Extends.trans hAE
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.retire _ _)), by fperm hCert⟩
      refine ⟨ineqPtr, loadVal_cell64 (by framecalc using hFlat2),
        BitVec.ofNat 64 ineqs.length, loadVal_cell64 (by framecalc using hFlat2),
        coordPtr, loadVal_cell64 (by framecalc using hFlat2),
        BitVec.ofNat 64 coords.length, loadVal_cell64 (by framecalc using hFlat2), ?_⟩
      refine wp_loop_inv
        (fun (k, ()) ml =>
          k.toNat ≤ ineqs.length ∧
          (∀ (i : Nat) (hi : i < k.toNat) (hiL : i < ineqs.length),
            let iq := ineqs[i]'hiL
            rurPolyVarsOk coords.length iq.poly ∧
            ∃ q r : FmpqPoly,
              qPolyDivremSpec q r (rurComposePoly iq.poly coords) F.minPoly ∧
              rurIneqKindHolds iq.kind (evalRatPolyCReal r F.theta)) ∧
          ∃ (stC : PoolState) (arC : ArenaState) (dRemC : BitVec 64 → Prop) (sgnC : BitVec 64),
            stC.Wf ∧ st.Extends stC ∧ arC.Wf ∧ ar.Extends arC ∧
            (QqbarCtxAt qctxPtr stC arC scrPtr scrCap ⋆ WithDom (FmpqPolySlot remPtr) dRemC ⋆
             cell64 sgnBox sgnC ⋆ BrepRurFieldAt stC nfPtr F ⋆
             cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
             cell64 (certPtr + 16#64) ineqPtr ⋆
             cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
             cell64 (certPtr + 32#64) coordPtr ⋆
             cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
             RurPolyArrayAt stC eqPtr eqs ⋆ RurIneqArrayAt stC ineqPtr ineqs ⋆
             FmpqPolyArrayAt stC coordPtr coords ⋆ R) ml)
        (fun (k, ()) _ => ineqs.length - k.toNat)
        (fun _ hJ => by
          wp_unfold
          exact hJ (0#64, ()) m2 ⟨Nat.zero_le _, fun i hi _ => by change i < 0 at hi; omega,
            st, ar2, inRange remPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat), initSgn,
            hStWf, PoolState.Extends.refl st, hAr2Wf, hArExt02, hFlat2⟩)
        (fun _ ⟨k, ⟨⟩⟩ ml ⟨hkLe, hIqsOk, stC, arC, dRemC, sgnC,
          hStCWf, hStExtC, hArCWf, hArExtC, hmL⟩ ih => ?_)
      wp_unfold; constructor
      · intro hkLtBv
        have hkLt : k.toNat < ineqs.length := by
          have : k.toNat < (BitVec.ofNat 64 ineqs.length).toNat := by c0_grind
          omega
        let iq := ineqs[k.toNat]'hkLt
        have hPtrK : ineqPtr + k * (24 : BitVec 64) = ineqPtr + BitVec.ofNat 64 (24 * k.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
        have hSpI := rur_ineqArrayAt_split (st := stC) (p := ineqPtr) ineqs k.toNat hkLt
        obtain ⟨polyC, arbC, poolC, arenaC, hScrLtC, hQC⟩ := rur_qqbarCtx_unpack_ptrs
          (by framecalc using hmL : (QqbarCtxAt qctxPtr stC arC scrPtr scrCap ⋆ _) ml)
        rcases sep_iff.mp (by framecalc using hQC : (BrepRurFieldAt stC nfPtr F ⋆ _) ml) with
          ⟨mNfC, mRNfC, huN, hdN, ⟨PzC, hWfC, hmNfBody⟩, hmRNfC⟩
        have hUnpIq0 : (RurIneqAt stC (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq ⋆
            (FlintPolyCtxPtrs polyC poolC arenaC stC arC ⋆ WithDom (FmpqPolySlot remPtr) dRemC ⋆
             FmpqPolyAt stC nfPtr F.minPoly ⋆ FmpqPolyArrayAt stC coordPtr coords ⋆
             cell64 qctxPtr polyC ⋆ cell64 (qctxPtr + 8#64) arbC ⋆
             cell64 arbC poolC ⋆ cell64 (arbC + 8#64) scrPtr ⋆
             cell64 (arbC + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
             cell64 sgnBox sgnC ⋆
             QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
             BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆
             cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
             cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
             cell64 (certPtr + 16#64) ineqPtr ⋆
             cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
             cell64 (certPtr + 32#64) coordPtr ⋆
             cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
             RurPolyArrayAt stC eqPtr eqs ⋆
             RurIneqArrayAt stC ineqPtr (ineqs.take k.toNat) ⋆
             RurIneqArrayAt stC (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
               (ineqs.drop (k.toNat + 1)) ⋆ R)) ml := by
          have h0 := sep_iff.mpr ⟨mNfC, mRNfC, huN, hdN, hmNfBody, hmRNfC⟩
          rw [hSpI] at h0; fperm h0
        rcases sep_iff.mp hUnpIq0 with ⟨mIq, mRIq, huI, hdI, ⟨hKind64, hIqBody⟩, hmRIq⟩
        have hKindNat : (BitVec.ofNat 64 iq.kind).toNat = iq.kind := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKind64]
        have hUnpIq : (FlintPolyCtxPtrs polyC poolC arenaC stC arC ⋆
            WithDom (FmpqPolySlot remPtr) dRemC ⋆
            RurPolyAt stC (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq.poly ⋆
            FmpqPolyArrayAt stC coordPtr coords ⋆ FmpqPolyAt stC nfPtr F.minPoly ⋆
            (cell64 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat) + 16#64) (BitVec.ofNat 64 iq.kind) ⋆
             cell64 qctxPtr polyC ⋆ cell64 (qctxPtr + 8#64) arbC ⋆
             cell64 arbC poolC ⋆ cell64 (arbC + 8#64) scrPtr ⋆
             cell64 (arbC + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
             cell64 sgnBox sgnC ⋆
             QqbarIsoAt stC (nfPtr + 32#64) PzC (F.theta, (0 : CReal)) ⋆
             BigRat.AtRat stC (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stC (nfPtr + 152#64) F.hi ⋆
             cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
             cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
             cell64 (certPtr + 16#64) ineqPtr ⋆
             cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
             cell64 (certPtr + 32#64) coordPtr ⋆
             cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
             RurPolyArrayAt stC eqPtr eqs ⋆
             RurIneqArrayAt stC ineqPtr (ineqs.take k.toNat) ⋆
             RurIneqArrayAt stC (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
               (ineqs.drop (k.toNat + 1)) ⋆ R)) ml := by
          have h0 := sep_iff.mpr ⟨mIq, mRIq, huI, hdI, hIqBody, hmRIq⟩; fperm h0
        refine ⟨polyC, loadVal_cell64 (by framecalc using hUnpIq), ?_⟩
        apply wp_call_of_spec; apply hCompPoly; dsimp only [vals, Arg.val]
        refine ⟨poolC, arenaC, stC, arC, iq.poly, coords, F.minPoly, dRemC, _,
          hStCWf, hArCWf, hRemNe, hCoNat.symm, hCo56, hWfC.1.1, hWfC.2.1,
          by rw [hPtrK]; exact hUnpIq, ?_⟩
        dsimp only; intro rcC st1 ar1 dRem1 m1 hRcC hSt1Wf hStExt1 hAr1Wf hArExt1
        have hStExt01 := PoolState.Extends.trans hStExtC hStExt1
        have hArExt01 := ArenaState.Extends.trans hArExtC hArExt1
        constructor
        · intro _ hVarsK Rp ⟨Qk, hDivK⟩ hm1; wp_unfold
          refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
            ⟨fun hne => absurd rfl hne, fun _ => ?_⟩⟩
          have hm1r := rur_check_ineqs_rest_all hkLt hScrLtC hStExt1 hWfC hKind64 hPtrK hm1
          apply wp_call_of_spec; apply hPrimSgn; dsimp only [vals, Arg.val]
          refine ⟨st1, ar1, scrPtr, scrCap, F, Rp, dRem1, sgnC,
            cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
            cell64 (certPtr + 16#64) ineqPtr ⋆
            cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
            cell64 (certPtr + 32#64) coordPtr ⋆
            cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
            RurPolyArrayAt st1 eqPtr eqs ⋆ RurIneqArrayAt st1 ineqPtr ineqs ⋆
            FmpqPolyArrayAt st1 coordPtr coords ⋆ R,
            hSt1Wf, hAr1Wf, hScrPos, hScrFit, hDivK.2.2.1, by fperm hm1r, ?_⟩
          dsimp only; intro rcS sgn2 st2 ar2 m2 hRcS hSt2Wf hStExt12 hAr2Wf hArExt12 hTri hm2
          have hStExt02 := PoolState.Extends.trans hStExt01 hStExt12
          have hArExt02 := ArenaState.Extends.trans hArExt01 hArExt12
          have hMono2 : (QqbarCtxAt qctxPtr st2 ar2 scrPtr scrCap ⋆
              WithDom (FmpqPolySlot remPtr) dRem1 ⋆ cell64 sgnBox sgn2 ⋆
              BrepRurFieldAt st2 nfPtr F ⋆
              cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
              cell64 (certPtr + 16#64) ineqPtr ⋆
              cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
              cell64 (certPtr + 32#64) coordPtr ⋆
              cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
              RurPolyArrayAt st2 eqPtr eqs ⋆ RurIneqArrayAt st2 ineqPtr ineqs ⋆
              FmpqPolyArrayAt st2 coordPtr coords ⋆ R) m2 := by
            have hSl := rur_withDom_at_to_slot (by framecalc using hm2 :
              (WithDom (FmpqPolyAt st2 remPtr Rp) dRem1 ⋆ _) m2)
            have hE := rur_sep_lift_l (P' := RurPolyArrayAt st2 eqPtr eqs)
              (fun m0 h => rur_polyArrayAt_mono hStExt12 _ m0 h)
              (by framecalc using hSl : (RurPolyArrayAt st1 eqPtr eqs ⋆ _) m2)
            have hI := rur_sep_lift_l (P' := RurIneqArrayAt st2 ineqPtr ineqs)
              (fun m0 h => rur_ineqArrayAt_mono hStExt12 _ m0 h)
              (by framecalc using hE : (RurIneqArrayAt st1 ineqPtr ineqs ⋆ _) m2)
            have hC := rur_fmpqPolyArrayAt_mono_sep hStExt12 (by framecalc using hI :
              (FmpqPolyArrayAt st1 coordPtr coords ⋆ _) m2)
            fperm hC
          have hLdKind : loadVal m2 i64 (ineqPtr + k * 24 + 16) =
              some (BitVec.ofNat 64 iq.kind) := by
            have h16 :
                ineqPtr + k * 24 + 16 = ineqPtr + BitVec.ofNat 64 (24 * k.toNat) + 16#64 := by
              rw [hPtrK]; rfl
            rw [h16]
            have hSp2 := rur_ineqArrayAt_split (st := st2) (p := ineqPtr) ineqs k.toNat hkLt
            have hmSp2 : (RurIneqAt st2 (ineqPtr + BitVec.ofNat 64 (24 * k.toNat)) iq ⋆
                (RurIneqArrayAt st2 ineqPtr (ineqs.take k.toNat) ⋆
                 RurIneqArrayAt st2 (ineqPtr + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                   (ineqs.drop (k.toNat + 1)) ⋆
                 QqbarCtxAt qctxPtr st2 ar2 scrPtr scrCap ⋆ WithDom (FmpqPolySlot remPtr) dRem1 ⋆
                 cell64 sgnBox sgn2 ⋆ BrepRurFieldAt st2 nfPtr F ⋆
                 cell64 certPtr eqPtr ⋆ cell64 (certPtr + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
                 cell64 (certPtr + 16#64) ineqPtr ⋆
                 cell64 (certPtr + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
                 cell64 (certPtr + 32#64) coordPtr ⋆
                 cell64 (certPtr + 40#64) (BitVec.ofNat 64 coords.length) ⋆
                 RurPolyArrayAt st2 eqPtr eqs ⋆ FmpqPolyArrayAt st2 coordPtr coords ⋆ R)) m2 := by
              rw [hSp2] at hMono2; fperm hMono2
            rcases sep_iff.mp hmSp2 with ⟨mI2, mRI2, huI2, hdI2, ⟨_, hIB2⟩, hmRI2⟩
            have h0 := sep_iff.mpr ⟨mI2, mRI2, huI2, hdI2, hIB2, hmRI2⟩
            exact loadVal_cell64 (by framecalc using h0)
          obtain ⟨arF, hArFWf, hArFExt, hFin2⟩ := hRetireFinish hAr2Wf hArExt02 hMono2
          wp_unfold; constructor
          · intro _
            exact hQ 2#64 st2 arF m2 (Or.inr (Or.inr (Or.inl rfl))) hSt2Wf hStExt02 hArFWf hArFExt
              (fun h => absurd h (by decide)) hFin2
          · intro _; constructor
            · intro _
              exact hQ 3#64 st2 arF m2 (Or.inr (Or.inr (Or.inr rfl))) hSt2Wf hStExt02 hArFWf
                hArFExt (fun h => absurd h (by decide)) hFin2
            · intro hRcS1
              have hTri2 := hTri hRcS1
              refine ⟨sgn2, loadVal_cell64 (by framecalc using hMono2),
                BitVec.ofNat 64 iq.kind, hLdKind, ?_⟩
              refine wp_join_state_pure (α := Unit) (fun _ => ())
                (fun _ => rurIneqKindHolds iq.kind (evalRatPolyCReal Rp F.theta))
                (fun _ _ hHolds => ?_) (fun _ hJ => ?_)
              · wp_unfold
                have hk1 : (k + 1).toNat = k.toNat + 1 := by
                  change (k + 1#64).toNat = k.toNat + 1
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ih (k + 1, ()) m2 (by dsimp only; rw [hk1]; omega)
                  ⟨by rw [hk1]; omega, fun i hi hiL => ?_, st2, ar2, dRem1, sgn2, hSt2Wf,
                   hStExt02, hAr2Wf, hArExt02, hMono2⟩
                rw [hk1] at hi
                by_cases hiEq : i = k.toNat
                · subst hiEq; exact ⟨hVarsK, Qk, Rp, hDivK, hHolds⟩
                · exact hIqsOk i (by omega) hiL
              · wp_unfold; constructor
                · intro hK0Bv
                  have hK0 : iq.kind = 0 := by
                    have h1 := congrArg BitVec.toNat hK0Bv; rwa [hKindNat] at h1
                  constructor
                  · intro _
                    exact hQ 0#64 st2 arF m2 (Or.inl rfl) hSt2Wf hStExt02 hArFWf hArFExt
                      (fun h => absurd h (by decide)) hFin2
                  · intro hSgn1
                    have hS1 : sgn2 = 1#64 := by
                      have hsext : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
                      rwa [hsext] at hSgn1
                    exact hJ () (rurIneqKindHolds_of_sgn hTri2 (Or.inl ⟨hK0, hS1⟩))
                · intro _
                  refine wp_join_state_pure (α := Unit) (fun _ => ())
                    (fun _ => rurIneqKindHolds iq.kind (evalRatPolyCReal Rp F.theta))
                    (fun _ _ hHolds => hJ () hHolds) (fun _ hJ2 => ?_)
                  wp_unfold; constructor
                  · intro hK1Bv
                    have hK1 : iq.kind = 1 := by
                      have h1 := congrArg BitVec.toNat hK1Bv; rwa [hKindNat] at h1
                    constructor
                    · intro _
                      exact hQ 0#64 st2 arF m2 (Or.inl rfl) hSt2Wf hStExt02 hArFWf hArFExt
                        (fun h => absurd h (by decide)) hFin2
                    · intro hSgnGe0
                      have hSgn01 : sgn2 = 0#64 ∨ sgn2 = 1#64 := by
                        by_cases h0 : sgn2 = 0#64
                        · exact Or.inl h0
                        · by_cases h1 : sgn2 = 1#64
                          · exact Or.inr h1
                          · exfalso
                            have hne0 : evalRatPolyCReal Rp F.theta ≠ 0 :=
                              fun hz => h0 (hTri2.1.mpr hz)
                            have hnotpos : ¬ (0 : CReal) < evalRatPolyCReal Rp F.theta :=
                              fun hp => h1 (hTri2.2.1.mpr hp)
                            have hlt : evalRatPolyCReal Rp F.theta < 0 := by
                              rcases CReal.le_total (evalRatPolyCReal Rp F.theta) 0 with hle | hge
                              · exact ⟨hle, hne0⟩
                              · exact absurd ⟨hge, hne0.symm⟩ hnotpos
                            have hm1 : sgn2 = BitVec.ofInt 64 (-1) := hTri2.2.2.mpr hlt
                            rw [hm1] at hSgnGe0
                            exact absurd hSgnGe0 (by decide)
                      exact hJ2 () (rurIneqKindHolds_of_sgn hTri2 (Or.inr (Or.inl ⟨hK1, hSgn01⟩)))
                  · intro _; constructor
                    · intro hK2Bv
                      have hK2 : iq.kind = 2 := by
                        have h1 := congrArg BitVec.toNat hK2Bv; rwa [hKindNat] at h1
                      constructor
                      · intro _
                        exact hQ 0#64 st2 arF m2 (Or.inl rfl) hSt2Wf hStExt02 hArFWf hArFExt
                          (fun h => absurd h (by decide)) hFin2
                      · intro hSgnNe0
                        have hNe0 : sgn2 ≠ 0#64 := by
                          have hsext : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
                          rwa [hsext] at hSgnNe0
                        exact hJ2 () (rurIneqKindHolds_of_sgn hTri2 (Or.inr (Or.inr ⟨hK2, hNe0⟩)))
                    · intro _
                      exact hQ 0#64 st2 arF m2 (Or.inl rfl) hSt2Wf hStExt02 hArFWf hArFExt
                        (fun h => absurd h (by decide)) hFin2
        · intro hRcNe1 hm1; wp_unfold
          have hm1r := rur_check_ineqs_rest_all hkLt hScrLtC hStExt1 hWfC hKind64 hPtrK hm1
          obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetireFinish hAr1Wf hArExt01 hm1r
          constructor
          · intro _
            exact hQ 2#64 st1 arF m1 (Or.inr (Or.inr (Or.inl rfl))) hSt1Wf hStExt01 hArFWf hArFExt
              (fun h => absurd h (by decide)) hFin
          · intro _; constructor
            · intro _
              exact hQ 0#64 st1 arF m1 (Or.inl rfl) hSt1Wf hStExt01 hArFWf hArFExt
                (fun h => absurd h (by decide)) hFin
            · intro hEq1; exact absurd hEq1 hRcNe1
      · intro hkGeBv
        have hkEq : k.toNat = ineqs.length := by
          have : ¬ k.toNat < (BitVec.ofNat 64 ineqs.length).toNat := by c0_grind
          omega
        obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetireFinish hArCWf hArExtC hmL
        refine hQ 1#64 stC arF ml (Or.inr (Or.inl rfl)) hStCWf hStExtC hArFWf hArFExt ?_ hFin
        intro _ iq hiq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hiq
        exact hIqsOk i (by omega) hi

/-! ## 8. Function 13: `brep_rur_check_root_wp` -/

/-- End-to-end FrameCalc V2.8 WP soundness for `brep_rur_check_root`:
composes `brep_rur_check_ivt`, `brep_rur_check_eqs`, `brep_rur_check_ineqs`, and
`rur_check_root_sound_from_checks` (invoking `Flint.Proofs.rur_check_root_sound_rem`) to certify
exact real semi-algebraic root existence `∃ θ ∈ [F.lo, F.hi], M(θ) = 0 ∧ SatisfiesSemiAlg`. -/
public theorem brep_rur_check_root_wp (Γ : Env)
    (hCheckIvt : Γ.Has "brep_rur_check_ivt" brepRurCheckIvtSpec)
    (hCheckEqs : Γ.Has "brep_rur_check_eqs" brepRurCheckEqsSpec)
    (hCheckIneqs : Γ.Has "brep_rur_check_ineqs" brepRurCheckIneqsSpec) :
    ∀ xs m Q X, brepRurCheckRootSpec xs m Q X → Func.wp Γ brep_rur_check_root.body xs m Q X := by
  dsimp [brep_rur_check_root]
  rintro ⟨qctxPtr, nfPtr, certPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, eqs, ineqs, coords, R,
     hStWf, hArWf, hScrPos, hScrFit, hIso, hm, hQ⟩
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  rcases sep_iff.mp (by framecalc using hQ1 : (BrepRurFieldAt st nfPtr F ⋆ _) m) with
    ⟨mNf, mRNf, huN, hdN, ⟨Pz, hWf, hmNfBody⟩, hmRNf⟩
  have hUnp0 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆
      BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
      (QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
       BrepRurCertAt st certPtr eqs ineqs coords ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mNf, mRNf, huN, hdN, hmNfBody, hmRNf⟩; fperm h0
  unfold Func.wp brep_rur_check_root_body; wp_unfold
  refine ⟨polyPtr, loadVal_cell64 (by framecalc using hUnp0), ?_⟩
  apply wp_call_of_spec; apply hCheckIvt; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, F.minPoly, F.lo, F.hi,
    BitVec.ofNat 64 (F.minPoly.length - 1), _, hStWf, hArWf, hUnp0, ?_⟩
  dsimp only; intro rcIvt st1 ar1 m1 hRcIvt hSt1Wf hStExt1 hAr1Wf hArExt1 hIvtOk hm1
  have hRepack1 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
      BrepRurFieldAt st1 nfPtr F ⋆ BrepRurCertAt st1 certPtr eqs ineqs coords ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R)) m1 := by
    have hQq1 := rur_sep_lift_l (P' := QqbarIsoAt st1 (nfPtr + 32#64) Pz (F.theta, (0 : CReal)))
      (fun _ h => rur_qqbarIsoAt_mono hStExt1 h)
      (by framecalc using hm1 :
        (QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆ _) m1)
    have hCert1 := rur_sep_lift_l (P' := BrepRurCertAt st1 certPtr eqs ineqs coords)
      (fun _ h => rur_certAt_mono hStExt1 h)
      (by framecalc using hQq1 : (BrepRurCertAt st certPtr eqs ineqs coords ⋆ _) m1)
    have hGrpNf : ((FmpqPolyAt st1 nfPtr F.minPoly ⋆
        QqbarIsoAt st1 (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        BigRat.AtRat st1 (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) F.hi ⋆
        cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
         BrepRurCertAt st1 certPtr eqs ineqs coords ⋆
         cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R)) m1 := by
      fperm hCert1
    have hNf1 := rur_sep_lift_l (P' := BrepRurFieldAt st1 nfPtr F) (fun _ h => ⟨Pz, hWf, h⟩) hGrpNf
    fperm hNf1
  wp_unfold; constructor
  · intro hIvtNe1
    have hQctx1 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
      (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
      (st := st1) (ar := ar1) (m := m1) hScrCapLt (by framecalc using hRepack1)
    have hRc4 : rcIvt = 0#64 ∨ rcIvt = 1#64 ∨ rcIvt = 2#64 ∨ rcIvt = 3#64 := by
      rcases hRcIvt with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact hQ rcIvt st1 ar1 m1 hRc4 hSt1Wf hStExt1 hAr1Wf hArExt1
      (fun h1 => absurd h1 hIvtNe1) (by fperm hQctx1)
  · intro hIvtEq1
    have hBr : RurBracketOk F.minPoly F.lo F.hi := (hIvtOk hIvtEq1).2.2
    apply wp_call_of_spec; apply hCheckEqs; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st1, ar1, F, eqs, ineqs, coords, _, hSt1Wf, hAr1Wf, hRepack1, ?_⟩
    dsimp only; intro rcEq st2 ar2 m2 hRcEq hSt2Wf hStExt12 hAr2Wf hArExt12 hEqsOk hm2
    have hStExt02 := PoolState.Extends.trans hStExt1 hStExt12
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    have hQctx2 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
      (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
      (st := st2) (ar := ar2) (m := m2) hScrCapLt (by framecalc using hm2)
    wp_unfold; constructor
    · intro hEqNe1
      have hRc4 : rcEq = 0#64 ∨ rcEq = 1#64 ∨ rcEq = 2#64 ∨ rcEq = 3#64 := by
        rcases hRcEq with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact hQ rcEq st2 ar2 m2 hRc4 hSt2Wf hStExt02 hAr2Wf hArExt02
        (fun h1 => absurd h1 hEqNe1) (by fperm hQctx2)
    · intro hEqEq1
      have hEqsCert := hEqsOk hEqEq1
      apply wp_call_of_spec; apply hCheckIneqs; dsimp only [vals, Arg.val]
      refine ⟨st2, ar2, scrPtr, scrCap, F, eqs, ineqs, coords, R,
        hSt2Wf, hAr2Wf, hScrPos, hScrFit, by fperm hQctx2, ?_⟩
      dsimp only; intro rcIq st3 ar3 m3 hRcIq hSt3Wf hStExt23 hAr3Wf hArExt23 hIneqsOk hm3
      have hStExt03 := PoolState.Extends.trans hStExt02 hStExt23
      have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
      wp_unfold
      refine hQ rcIq st3 ar3 m3 hRcIq hSt3Wf hStExt03 hAr3Wf hArExt03 ?_ hm3
      intro hIqEq1
      have hIneqsCert := hIneqsOk hIqEq1
      exact ⟨rur_check_root_sound_from_checks hIso hBr hEqsCert hIneqsCert,
        hBr, hEqsCert, hIneqsCert⟩

#assert_std3 brep_rur_mul_mod_wp
#assert_std3 brep_rur_pow_mod_wp
#assert_std3 brep_rur_compose_term_mod_wp
#assert_std3 brep_rur_compose_poly_mod_wp
#assert_std3 brep_rur_check_eqs_wp
#assert_std3 brep_rur_check_ineqs_wp
#assert_std3 brep_rur_check_root_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
