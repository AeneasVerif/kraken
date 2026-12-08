/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics

/-!
# CPC RARE Library A: Bool Rewrites

Verified Boolean RARE rewrite rules (`RewriteRule.Sound`) for CPC Phase 2 Library A.
Implements the 27 non-constructor `bool_*` DSL rules from `smtlib-cpc-0.1.0` plus
`bool_or_and_distrib` (cvc5 1.3.2 `Rewrites.eo`), compiling deterministically into a
verified RARE bytecode ROM (`SemRomSound`).
-/

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Bool

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops.Core

private theorem dynBool_eq_iff {tm : Wire.TheoryModel} {P Q : Prop} :
    (⟨SmtLib2.SmtSort.bool, P⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, Q⟩ ↔ P = Q := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    rfl

private theorem list_map_mkBool_inj {tm : Wire.TheoryModel} {ps qs : List Prop}
    (h : List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) ps =
      List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) qs) :
    ps = qs := by
  induction ps generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons _ _ => cases h
  | cons p ps ih =>
      cases qs with
      | nil => cases h
      | cons q qs =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [dynBool_eq_iff] at h
          rw [h.1, ih h.2]

private theorem list_map_mkBool_eq_iff {tm : Wire.TheoryModel} {ps qs : List Prop} :
    List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) ps =
      List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) qs ↔
      ps = qs :=
  ⟨list_map_mkBool_inj, fun h => by subst h; rfl⟩

private theorem list_map_mkBool_eq_cons_exists {tm : Wire.TheoryModel}
    {ps : List Prop} {x : Prop} {rest : List (Wire.DynVal tm.R tm.U tm.D)}
    (h : (⟨SmtLib2.SmtSort.bool, x⟩ : Wire.DynVal tm.R tm.U tm.D) :: rest =
      List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) ps) :
    ∃ qs, ps = x :: qs ∧
      rest = List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ :
        Wire.DynVal tm.R tm.U tm.D)) qs := by
  cases ps with
  | nil => cases h
  | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨hx, hrest⟩
      rw [dynBool_eq_iff] at hx
      exact ⟨qs, by rw [hx], hrest⟩

private theorem appvAndBool_cons {tm : Wire.TheoryModel} {se : Bool}
    {x P : Prop} {zs : List Prop}
    (h : AppvSemOp tm Wire.NodeOp.and se
      (⟨SmtLib2.SmtSort.bool, x⟩ ::
        List.map (fun Q => ⟨SmtLib2.SmtSort.bool, Q⟩) zs)
      ⟨SmtLib2.SmtSort.bool, P⟩) :
    P = boolVariadicFold Wire.NodeOp.and (x :: zs) := by
  rcases (appvSemOp_and_iff.mp h) with ⟨ps, hmap, hval⟩
  rw [dynBool_eq_iff] at hval
  have hps : ps = x :: zs := (list_map_mkBool_inj (by simpa [List.map_cons] using hmap)).symm
  simpa [hps] using hval

private theorem appvOrBool_cons {tm : Wire.TheoryModel} {se : Bool}
    {x P : Prop} {zs : List Prop}
    (h : AppvSemOp tm Wire.NodeOp.or se
      (⟨SmtLib2.SmtSort.bool, x⟩ ::
        List.map (fun Q => ⟨SmtLib2.SmtSort.bool, Q⟩) zs)
      ⟨SmtLib2.SmtSort.bool, P⟩) :
    P = boolVariadicFold Wire.NodeOp.or (x :: zs) := by
  rcases (appvSemOp_or_iff.mp h) with ⟨ps, hmap, hval⟩
  rw [dynBool_eq_iff] at hval
  have hps : ps = x :: zs := (list_map_mkBool_inj (by simpa [List.map_cons] using hmap)).symm
  simpa [hps] using hval

private theorem foldAnd_false_of_mem_not {xs ys zs : List Prop} {w : Prop} :
    boolVariadicFold Wire.NodeOp.and (xs ++ w :: (ys ++ (¬ w) :: zs)) = False := by
  simp only [boolVariadicFold_and_append, boolVariadicFold_and_cons, smtAnd]
  exact propext ⟨fun ⟨_, hw, _, hnw, _⟩ => hnw hw, False.elim⟩

private theorem foldAnd_false_of_not_mem {xs ys zs : List Prop} {w : Prop} :
    boolVariadicFold Wire.NodeOp.and (xs ++ (¬ w) :: (ys ++ w :: zs)) = False := by
  simp only [boolVariadicFold_and_append, boolVariadicFold_and_cons, smtAnd]
  exact propext ⟨fun ⟨_, hnw, _, hw, _⟩ => hnw hw, False.elim⟩

private theorem foldOr_true_of_mem_not {xs ys zs : List Prop} {w : Prop} :
    boolVariadicFold Wire.NodeOp.or (xs ++ w :: (ys ++ (¬ w) :: zs)) = True := by
  simp only [boolVariadicFold_or_append, boolVariadicFold_or_cons, smtOr]
  exact propext ⟨fun _ => trivial, fun _ => by by_cases hw : w <;> simp [hw]⟩

private theorem foldOr_true_of_not_mem {xs ys zs : List Prop} {w : Prop} :
    boolVariadicFold Wire.NodeOp.or (xs ++ (¬ w) :: (ys ++ w :: zs)) = True := by
  simp only [boolVariadicFold_or_append, boolVariadicFold_or_cons, smtOr]
  exact propext ⟨fun _ => trivial, fun _ => by by_cases hw : w <;> simp [hw]⟩

private theorem prop_not_and_eq (a b : Prop) : (¬ (a ∧ b)) = (¬ a ∨ ¬ b) := by
  apply propext
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem prop_not_or_eq (a b : Prop) : (¬ (a ∨ b)) = (¬ a ∧ ¬ b) := by
  apply propext
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem foldOr_implies_distrib (x y z : Prop) (zs : List Prop) :
    (boolVariadicFold Wire.NodeOp.or (x :: y :: zs) → z) =
      boolVariadicFold Wire.NodeOp.and
        [x → z, boolVariadicFold Wire.NodeOp.or (y :: zs) → z] := by
  simp only [boolVariadicFold_or_cons, boolVariadicFold_and_cons, boolVariadicFold_and_nil,
    smtOr, smtAnd, _root_.and_true]
  apply propext
  constructor
  · intro h
    exact ⟨fun hx => h (Or.inl hx), fun hyz => h (Or.inr hyz)⟩
  · rintro ⟨h1, h2⟩ (hx | hyz)
    · exact h1 hx
    · exact h2 hyz

private theorem foldOr_and_distrib (xs ys zs : List Prop) (y1 y2 : Prop) :
    boolVariadicFold Wire.NodeOp.or
        (xs ++ boolVariadicFold Wire.NodeOp.and (y1 :: y2 :: ys) :: zs) =
      boolVariadicFold Wire.NodeOp.and
        [ boolVariadicFold Wire.NodeOp.or (xs ++ y1 :: zs)
        , boolVariadicFold Wire.NodeOp.or
            (xs ++ boolVariadicFold Wire.NodeOp.and (y2 :: ys) :: zs) ] := by
  simp only [boolVariadicFold_or_append, boolVariadicFold_or_cons,
    boolVariadicFold_and_cons, boolVariadicFold_and_nil, smtOr, smtAnd,
    _root_.and_true]
  apply propext
  constructor
  · rintro (hxs | ⟨hy1, hy2, hys⟩ | hzs)
    · exact ⟨Or.inl hxs, Or.inl hxs⟩
    · exact ⟨Or.inr (Or.inl hy1), Or.inr (Or.inl ⟨hy2, hys⟩)⟩
    · exact ⟨Or.inr (Or.inr hzs), Or.inr (Or.inr hzs)⟩
  · rintro ⟨hxs | hy1 | hzs, hxs2 | ⟨hy2, hys⟩ | hzs2⟩
    · exact Or.inl hxs
    · exact Or.inl hxs
    · exact Or.inl hxs
    · exact Or.inl hxs2
    · exact Or.inr (Or.inl ⟨hy1, hy2, hys⟩)
    · exact Or.inr (Or.inr hzs2)
    · exact Or.inr (Or.inr hzs)
    · exact Or.inr (Or.inr hzs)
    · exact Or.inr (Or.inr hzs)

private theorem impliesOrDistrib_solve {tm : Wire.TheoryModel}
    {sv6 sv8 sv9 a15 a37 a43 a55 a59 z880 z960 : Prop}
    {zs480 zs544 zs880 zs960 : List Prop}
    {dvs67 dvs68 : List (Wire.DynVal tm.R tm.U tm.D)}
    (h_a15 : (⟨SmtLib2.SmtSort.bool, a15⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, sv9⟩)
    (h_a43 : (⟨SmtLib2.SmtSort.bool, a43⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, sv9⟩)
    (h_a37 : (⟨SmtLib2.SmtSort.bool, a37⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, sv6⟩)
    (hzs480 : zs480 = z880 :: zs880)
    (hzs880 : zs880 = [])
    (hx880 : (⟨SmtLib2.SmtSort.bool, a55 → a59⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, z880⟩)
    (h_a59 : (⟨SmtLib2.SmtSort.bool, a59⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, sv9⟩)
    (hzs544 : zs544 = z960 :: zs960)
    (hx960 : (⟨SmtLib2.SmtSort.bool, sv8⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, z960⟩)
    (hAppv : AppvSemOp tm Wire.NodeOp.or true dvs68 ⟨SmtLib2.SmtSort.bool, a55⟩)
    (ha79 : dvs68 = (⟨SmtLib2.SmtSort.bool, sv8⟩ : Wire.DynVal tm.R tm.U tm.D) :: dvs67)
    (hhy960 : dvs67 = List.map (fun Q => ⟨SmtLib2.SmtSort.bool, Q⟩) zs960) :
    (boolVariadicFold Wire.NodeOp.or (sv6 :: zs544) → a15) =
      boolVariadicFold Wire.NodeOp.and ((a37 → a43) :: zs480) := by
  rw [dynBool_eq_iff] at h_a15 h_a43 h_a37 hx880 h_a59 hx960
  rw [hhy960] at ha79
  rw [ha79] at hAppv
  have ha55 := appvOrBool_cons hAppv
  rw [hzs544, ← hx960, hzs480, hzs880, ← hx880, ha55, h_a59, h_a43, h_a37, ← h_a15]
  exact foldOr_implies_distrib sv6 sv8 a15 zs960

private theorem orAndDistrib_solve {tm : Wire.TheoryModel}
    {sv6 sv7 z560 z656 z976 : Prop}
    {a29 a44 a48 as432 bs432 as496 bs496 as608 bs608 as736 bs736
      zs464 zs560 zs656 zs976 : List Prop}
    {a15 a32 a36 a49 a73 a74 : List (Wire.DynVal tm.R tm.U tm.D)}
    (hy464 : a15 = List.map (fun P => (⟨SmtLib2.SmtSort.bool, P⟩ : Wire.DynVal tm.R tm.U tm.D))
      zs464)
    (ha30 : a15 = [(⟨SmtLib2.SmtSort.bool, boolVariadicFold Wire.NodeOp.or a48⟩ :
      Wire.DynVal tm.R tm.U tm.D)])
    (hz496 : a29 = as496 ++ bs496)
    (hy496 : a32 = List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D))
      bs496)
    (hx496 : List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) as432 =
      List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) as496)
    (hz608 : a48 = as608 ++ bs608)
    (hx608 : List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) as432 =
      List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D)) as608)
    (hz656 : bs608 = z656 :: zs656)
    (hz736 : zs656 = as736 ++ bs736)
    (hy736 : bs736 = [])
    (ha56 : a32 = (⟨SmtLib2.SmtSort.bool, sv6⟩ : Wire.DynVal tm.R tm.U tm.D) :: a36)
    (hx736 : a36 = List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D))
      as736)
    (hz976 : bs432 = z976 :: zs976)
    (hx976 : (⟨SmtLib2.SmtSort.bool, boolVariadicFold Wire.NodeOp.and a44⟩ :
      Wire.DynVal tm.R tm.U tm.D) = ⟨SmtLib2.SmtSort.bool, z976⟩)
    (hy976 : a36 = List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D))
      zs976)
    (hz560 : a44 = z560 :: zs560)
    (hx560 : (⟨SmtLib2.SmtSort.bool, sv6⟩ : Wire.DynVal tm.R tm.U tm.D) =
      ⟨SmtLib2.SmtSort.bool, z560⟩)
    (hy560 : a49 = List.map (fun Q => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D))
      zs560)
    (ha67 : a49 = (⟨SmtLib2.SmtSort.bool, sv7⟩ : Wire.DynVal tm.R tm.U tm.D) :: a73)
    (ha85 : a74 = (⟨SmtLib2.SmtSort.bool, sv7⟩ : Wire.DynVal tm.R tm.U tm.D) :: a73)
    (hb77 : AppvSemOp tm Wire.NodeOp.and true a74 ⟨SmtLib2.SmtSort.bool, z656⟩) :
    boolVariadicFold Wire.NodeOp.or (as432 ++ bs432) =
      boolVariadicFold Wire.NodeOp.and (boolVariadicFold Wire.NodeOp.or a29 :: zs464) := by
  have has496 : as496 = as432 := (list_map_mkBool_inj hx496).symm
  have has608 : as608 = as432 := (list_map_mkBool_inj hx608).symm
  have has736 : as736 = zs976 := list_map_mkBool_inj (hx736.symm.trans hy976)
  have hzs464 : zs464 = [boolVariadicFold Wire.NodeOp.or a48] := by
    have hmap : List.map (fun P : Prop => (⟨SmtLib2.SmtSort.bool, P⟩ : Wire.DynVal tm.R tm.U tm.D))
        zs464 = List.map (fun P : Prop => ⟨SmtLib2.SmtSort.bool, P⟩)
          [boolVariadicFold Wire.NodeOp.or a48] := by
      simpa [List.map] using hy464.symm.trans ha30
    exact list_map_mkBool_inj hmap
  have hbs496 : bs496 = sv6 :: zs976 := by
    have hmap : List.map (fun Q : Prop => (⟨SmtLib2.SmtSort.bool, Q⟩ : Wire.DynVal tm.R tm.U tm.D))
        bs496 = List.map (fun Q : Prop => ⟨SmtLib2.SmtSort.bool, Q⟩) (sv6 :: zs976) := by
      simpa [List.map_cons, ← hy976] using hy496.symm.trans ha56
    exact list_map_mkBool_inj hmap
  rcases list_map_mkBool_eq_cons_exists (ha67.symm.trans hy560) with ⟨ys, hzs560, ha73⟩
  rw [ha73] at ha85
  rw [ha85] at hb77
  have hz656Val := appvAndBool_cons hb77
  rw [dynBool_eq_iff] at hx976 hx560
  rw [hz976, ← hx976, hz560, ← hx560, hzs560, hzs464, hz496, has496, hbs496,
    hz608, has608, hz656, hz656Val, hz736, hy736, List.append_nil, has736]
  exact foldOr_and_distrib as432 ys zs976 sv6 sv7

@[expose] public section

-- `bool-not-true`: `(= t false) ⊢ (not t) ↦ true`.
rare_rewrite ruleBoolNotTrue :
    [pEq (pvar 0) pFalse] ⊢ pNot (pvar 0) ↦ pTrue with [gBool 0] by
  rare_bool

-- `bool-not-false`: `(= t true) ⊢ (not t) ↦ false`.
rare_rewrite ruleBoolNotFalse :
    [pEq (pvar 0) pTrue] ⊢ pNot (pvar 0) ↦ pFalse with [gBool 0] by
  rare_bool

-- `bool-eq-true`: `(= t true) ↦ t`.
rare_rewrite ruleBoolEqTrue :
    pEq (pvar 0) pTrue ↦ pvar 0 with [gBool 0] by
  rare_bool

-- `bool-eq-false`: `(= t false) ↦ (not t)`.
rare_rewrite ruleBoolEqFalse :
    pEq (pvar 0) pFalse ↦ pNot (pvar 0) with [gBool 0] by
  rare_bool

-- `bool-eq-nrefl`: `(= t (not t)) ↦ false`.
rare_rewrite ruleBoolEqNrefl :
    pEq (pvar 0) (pNot (pvar 0)) ↦ pFalse with [gBool 0] by
  rare_bool

-- `bool-impl-elim`: `(=> t1 t2) ↦ (or (not t1) t2)`.
rare_rewrite ruleBoolImplElim :
    pImp (pvar 0) (pvar 1) ↦ pOr2 (pNot (pvar 0)) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-impl-false2`: `(=> false t) ↦ true`.
rare_rewrite ruleBoolImplFalse2 :
    pImp pFalse (pvar 0) ↦ pTrue with [gBool 0] by
  rare_bool

-- `bool-impl-true1`: `(=> t true) ↦ true`.
rare_rewrite ruleBoolImplTrue1 :
    pImp (pvar 0) pTrue ↦ pTrue with [gBool 0] by
  rare_bool

-- `bool-dual-impl-eq`: `(and (=> t1 t2) (=> t2 t1)) ↦ (= t1 t2)`.
rare_rewrite ruleBoolDualImplEq :
    pAnd2 (pImp (pvar 0) (pvar 1)) (pImp (pvar 1) (pvar 0)) ↦
      pEq (pvar 0) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-and-conf`: `(and xs w ys (not w) zs) ↦ false`.
rare_rewrite ruleBoolAndConf :
    pAndV [plist 0, pvar 0, plist 1, pNot (pvar 0), plist 2] ↦ pFalse with [gBool 0] by
  rare_unpack
  exact foldAnd_false_of_mem_not

-- `bool-and-conf2`: `(and xs (not w) ys w zs) ↦ false`.
rare_rewrite ruleBoolAndConf2 :
    pAndV [plist 0, pNot (pvar 0), plist 1, pvar 0, plist 2] ↦ pFalse with [gBool 0] by
  rare_unpack
  exact foldAnd_false_of_not_mem

-- `bool-or-taut`: `(or xs w ys (not w) zs) ↦ true`.
rare_rewrite ruleBoolOrTaut :
    pOrV [plist 0, pvar 0, plist 1, pNot (pvar 0), plist 2] ↦ pTrue with [gBool 0] by
  rare_unpack
  exact foldOr_true_of_mem_not

-- `bool-or-taut2`: `(or xs (not w) ys w zs) ↦ true`.
rare_rewrite ruleBoolOrTaut2 :
    pOrV [plist 0, pNot (pvar 0), plist 1, pvar 0, plist 2] ↦ pTrue with [gBool 0] by
  rare_unpack
  exact foldOr_true_of_not_mem

-- `bool-and-de-morgan`: `(not (and x y ys)) ↦ (or (not x) (not (and y ys)))`.
rare_rewrite ruleBoolAndDeMorgan :
    pNot (pAndV [pvar 0, pvar 1, plist 0]) ↦
      pOr2 (pNot (pvar 0)) (pNot (pAndV [pvar 1, plist 0] true)) with [gBool 0, gBool 1] by
  rare_unpack
  have hsub := appvAndBool_cons ‹AppvSemOp _ Wire.NodeOp.and true _ _›
  subst hsub
  simp only [boolVariadicFold_and_cons, boolVariadicFold_or_cons, boolVariadicFold_or_nil,
    smtAnd, smtOr, _root_.or_false]
  apply prop_not_and_eq

-- `bool-or-de-morgan`: `(not (or x y ys)) ↦ (and (not x) (not (or y ys)))`.
rare_rewrite ruleBoolOrDeMorgan :
    pNot (pOrV [pvar 0, pvar 1, plist 0]) ↦
      pAnd2 (pNot (pvar 0)) (pNot (pOrV [pvar 1, plist 0] true)) with [gBool 0, gBool 1] by
  rare_unpack
  have hsub := appvOrBool_cons ‹AppvSemOp _ Wire.NodeOp.or true _ _›
  subst hsub
  simp only [boolVariadicFold_or_cons, boolVariadicFold_and_cons, boolVariadicFold_and_nil,
    smtAnd, smtOr, _root_.and_true]
  apply prop_not_or_eq

-- `bool-implies-de-morgan`: `(not (=> x y)) ↦ (and x (not y))`.
rare_rewrite ruleBoolImpliesDeMorgan :
    pNot (pImp (pvar 0) (pvar 1)) ↦
      pAnd2 (pvar 0) (pNot (pvar 1)) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-implies-or-distrib`: `(=> (or x y ys) z) ↦ (and (=> x z) (=> (or y ys) z))`.
rare_rewrite ruleBoolImpliesOrDistrib :
    pImp (pOrV [pvar 0, pvar 1, plist 0]) (pvar 2) ↦
      pAnd2 (pImp (pvar 0) (pvar 2))
        (pImp (pOrV [pvar 1, plist 0] true) (pvar 2)) with [gBool 0, gBool 1, gBool 2] by
  rare_unpack
  apply impliesOrDistrib_solve <;> assumption

-- `bool-or-and-distrib`:
-- `(or xs (and y1 y2 ys) zs) ↦ (and (or xs y1 zs) (or xs (and y2 ys) zs))`.
rare_rewrite ruleBoolOrAndDistrib :
    pOrV [plist 0, pAndV [pvar 0, pvar 1, plist 1], plist 2] ↦
      pAnd2 (pOrV [plist 0, pvar 0, plist 2])
        (pOrV [plist 0, pAndV [pvar 1, plist 1] true, plist 2]) with [gBool 0, gBool 1] by
  rare_unpack
  apply orAndDistrib_solve <;> assumption

-- `bool-not-eq-elim1`: `(not (= t1 t2)) ↦ (= (not t1) t2)`.
rare_rewrite ruleBoolNotEqElim1 :
    pNot (pEq (pvar 0) (pvar 1)) ↦
      pEq (pNot (pvar 0)) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-not-eq-elim2`: `(not (= t1 t2)) ↦ (= t1 (not t2))`.
rare_rewrite ruleBoolNotEqElim2 :
    pNot (pEq (pvar 0) (pvar 1)) ↦
      pEq (pvar 0) (pNot (pvar 1)) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-not-xor-elim`: `(not (xor t1 t2)) ↦ (= t1 t2)`.
rare_rewrite ruleBoolNotXorElim :
    pNot (pXor2 (pvar 0) (pvar 1)) ↦ pEq (pvar 0) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool
  constructor
  · intro h
    exact ⟨h.1, fun hq => Classical.byContradiction fun hp => h.2 hp hq⟩
  · intro h
    exact ⟨h.mp, fun hnp hq => hnp (h.mpr hq)⟩

-- `bool-xor-comm`: `(xor t1 t2) ↦ (xor t2 t1)`.
rare_rewrite ruleBoolXorComm :
    pXor2 (pvar 0) (pvar 1) ↦ pXor2 (pvar 1) (pvar 0) with [gBool 0, gBool 1] by
  rare_bool
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

-- `bool-xor-elim`: `(xor t1 t2) ↦ (= (not t1) t2)`.
rare_rewrite ruleBoolXorElim :
    pXor2 (pvar 0) (pvar 1) ↦ pEq (pNot (pvar 0)) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `bool-xor-refl`: `(xor t t) ↦ false`.
rare_rewrite ruleBoolXorRefl :
    pXor2 (pvar 0) (pvar 0) ↦ pFalse with [gBool 0] by
  rare_bool

-- `bool-xor-nrefl`: `(xor t (not t)) ↦ true`.
rare_rewrite ruleBoolXorNrefl :
    pXor2 (pvar 0) (pNot (pvar 0)) ↦ pTrue with [gBool 0] by
  rare_bool

-- `bool-xor-false`: `(xor t false) ↦ t`.
rare_rewrite ruleBoolXorFalse :
    pXor2 (pvar 0) pFalse ↦ pvar 0 with [gBool 0] by
  rare_bool

-- `bool-xor-true`: `(xor t true) ↦ (not t)`.
rare_rewrite ruleBoolXorTrue :
    pXor2 (pvar 0) pTrue ↦ pNot (pvar 0) with [gBool 0] by
  rare_bool

-- `bool-not-ite-elim`: `(not (ite c t1 t2)) ↦ (ite c (not t1) (not t2))`.
rare_rewrite ruleBoolNotIteElim :
    pNot (pIte (pvar 0) (pvar 1) (pvar 2)) ↦
      pIte (pvar 0) (pNot (pvar 1)) (pNot (pvar 2)) with [gBool 0, gBool 1, gBool 2] by
  rare_bool

/-- All 28 verified Library A Bool rules indexed by canonical CPC rule name. -/
def boolRareRules : List (String × VerifiedRule) :=
  [ ("bool-not-true", toVerifiedRule ruleBoolNotTrue)
  , ("bool-not-false", toVerifiedRule ruleBoolNotFalse)
  , ("bool-eq-true", toVerifiedRule ruleBoolEqTrue)
  , ("bool-eq-false", toVerifiedRule ruleBoolEqFalse)
  , ("bool-eq-nrefl", toVerifiedRule ruleBoolEqNrefl)
  , ("bool-impl-elim", toVerifiedRule ruleBoolImplElim)
  , ("bool-impl-false2", toVerifiedRule ruleBoolImplFalse2)
  , ("bool-impl-true1", toVerifiedRule ruleBoolImplTrue1)
  , ("bool-dual-impl-eq", toVerifiedRule ruleBoolDualImplEq)
  , ("bool-and-conf", toVerifiedRule ruleBoolAndConf)
  , ("bool-and-conf2", toVerifiedRule ruleBoolAndConf2)
  , ("bool-or-taut", toVerifiedRule ruleBoolOrTaut)
  , ("bool-or-taut2", toVerifiedRule ruleBoolOrTaut2)
  , ("bool-and-de-morgan", toVerifiedRule ruleBoolAndDeMorgan)
  , ("bool-or-de-morgan", toVerifiedRule ruleBoolOrDeMorgan)
  , ("bool-implies-de-morgan", toVerifiedRule ruleBoolImpliesDeMorgan)
  , ("bool-implies-or-distrib", toVerifiedRule ruleBoolImpliesOrDistrib)
  , ("bool-or-and-distrib", toVerifiedRule ruleBoolOrAndDistrib)
  , ("bool-not-eq-elim1", toVerifiedRule ruleBoolNotEqElim1)
  , ("bool-not-eq-elim2", toVerifiedRule ruleBoolNotEqElim2)
  , ("bool-not-xor-elim", toVerifiedRule ruleBoolNotXorElim)
  , ("bool-xor-comm", toVerifiedRule ruleBoolXorComm)
  , ("bool-xor-elim", toVerifiedRule ruleBoolXorElim)
  , ("bool-xor-refl", toVerifiedRule ruleBoolXorRefl)
  , ("bool-xor-nrefl", toVerifiedRule ruleBoolXorNrefl)
  , ("bool-xor-false", toVerifiedRule ruleBoolXorFalse)
  , ("bool-xor-true", toVerifiedRule ruleBoolXorTrue)
  , ("bool-not-ite-elim", toVerifiedRule ruleBoolNotIteElim)
  ]

/-- Deterministic ROM compilation of all 28 verified Bool rules (`encodeVerifiedRom`). -/
def boolRareRom? : Option ByteArray :=
  encodeVerifiedRom (boolRareRules.map Prod.snd)

end

public section

/-- Any compiled `boolRareRom?` satisfies `SemRomSound`. -/
theorem boolRareRom_sound {rom : ByteArray} (h : boolRareRom? = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound (vrs := boolRareRules.map Prod.snd) h

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Bool
