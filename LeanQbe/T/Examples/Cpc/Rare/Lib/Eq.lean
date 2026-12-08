/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics

/-!
# CPC RARE Library A: Equality and Distinct Rewrites

Verified equality and `distinct` RARE rewrite rules (`RewriteRule.Sound`) for CPC Phase 2
Library A: `eq_symm`, `eq_cond_deq`, `eq_ite_lift`, `distinct_elim`, and
`distinct_binary_elim`, compiled deterministically into a verified RARE bytecode ROM.
-/

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Eq

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops.Core

private theorem value_eq_iff_of_heq {tm : Wire.TheoryModel} {σ1 σ2 : SmtLib2.SmtSort}
    {a c : SmtLib2.Value tm.R tm.U tm.D σ1}
    {b d : SmtLib2.Value tm.R tm.U tm.D σ2}
    (hσ : σ1 = σ2) (h1 : a ≍ b) (h2 : c ≍ d) : (a = c) ↔ (b = d) := by
  subst hσ
  rw [heq_eq_eq] at h1 h2
  rw [h1, h2]

private theorem evalEq_mk_iff {tm : Wire.TheoryModel} {σ1 σ2 : SmtLib2.SmtSort}
    {a : SmtLib2.Value tm.R tm.U tm.D σ1}
    {b : SmtLib2.Value tm.R tm.U tm.D σ2}
    {c : SmtLib2.Value tm.R tm.U tm.D σ1} {P : Prop}
    (hc : c ≍ b)
    (heval : evalPatPureOp? tm Wire.NodeOp.eq [⟨σ1, a⟩, ⟨σ2, b⟩] =
      some ⟨SmtLib2.SmtSort.bool, P⟩) :
    (a = c) ↔ P := by
  rcases evalPatPureOp?_eq_pair_iff.mp heval with ⟨σ, u, v, hd1, hd2, hv⟩
  cases hd1
  cases hd2
  cases hv
  rw [heq_eq_eq] at hc
  rw [hc]

private theorem condDeq_solve {tm : Wire.TheoryModel}
    {σ0 σ1 σr : SmtLib2.SmtSort}
    {x0 y : SmtLib2.Value tm.R tm.U tm.D σ0}
    {x1 x2 : SmtLib2.Value tm.R tm.U tm.D σ1}
    {z : SmtLib2.Value tm.R tm.U tm.D σr}
    {P0 : SmtLib2.Value tm.R tm.U tm.D σr}
    {d2 d3 : Wire.DynVal tm.R tm.U tm.D}
    {w bLhs bRhs : Prop} {zs : List Prop}
    (hbNeg : bRhs ↔ ¬ bLhs)
    (h2 : σr = SmtLib2.SmtSort.bool ∧ P0 ≍ (x0 = y))
    (hzw : z ≍ w)
    (hzs : [(⟨SmtLib2.SmtSort.bool, ¬ w⟩ : Wire.DynVal tm.R tm.U tm.D)] =
      List.map (fun Q => ⟨SmtLib2.SmtSort.bool, Q⟩) zs)
    (h1 : σ0 = σ1 ∧ y ≍ x1)
    (heq12 : evalPatPureOp? tm Wire.NodeOp.eq
      [⟨σ0, x0⟩, ⟨σ1, x1⟩] = some ⟨SmtLib2.SmtSort.bool, bLhs⟩)
    (heqf : evalPatPureOp? tm Wire.NodeOp.eq
      [⟨SmtLib2.SmtSort.bool, x1 = x2⟩, ⟨SmtLib2.SmtSort.bool, False⟩] = some d3)
    (hd2 : (⟨σ1, x2⟩ : Wire.DynVal tm.R tm.U tm.D) = d2)
    (heq02 : evalPatPureOp? tm Wire.NodeOp.eq [⟨σ0, x0⟩, d2] = some ⟨σr, z⟩)
    (hmatch : Wire.dynHolds d3) :
    (P0 = z) ↔ boolVariadicFold Wire.NodeOp.and (bRhs :: zs) := by
  rcases h1 with ⟨hσ, hy⟩
  subst hσ
  rw [heq_eq_eq] at hy
  cases hy
  rcases h2 with ⟨hσr, hP0⟩
  subst hσr
  rw [heq_eq_eq] at hP0 hzw
  subst hP0
  subst hzw
  rcases evalPatPureOp?_eq_pair_iff.mp heqf with ⟨σf, af, bf, hdf1, hdf2, hvf⟩
  cases hdf1
  cases hdf2
  cases hvf
  simp only [Wire.dynHolds] at hmatch
  have hne : y ≠ x2 := fun h => hmatch.mp h
  rcases evalPatPureOp?_eq_pair_iff.mp heq12 with ⟨σa, aa, ba, hda1, hda2, hva⟩
  cases hda1
  cases hda2
  have hbLhs : bLhs = (x0 = y) := by
    cases hva
    rfl
  subst hd2
  rcases evalPatPureOp?_eq_pair_iff.mp heq02 with ⟨σb, ab, bb, hdb1, hdb2, hvb⟩
  cases hdb1
  cases hdb2
  have hz : z = (x0 = x2) := by
    cases hvb
    rfl
  cases zs with
  | nil => cases hzs
  | cons q qs =>
      cases qs with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true] at hzs
          cases hzs
          simp only [boolVariadicFold_and_cons, boolVariadicFold_and_nil, smtAnd,
            _root_.and_true, hz]
          by_cases hx01 : x0 = y <;> by_cases hx02 : x0 = x2
          · exact False.elim (hne (hx01.symm.trans hx02))
          · constructor
            · intro hp
              exact False.elim (hx02 (Eq.mp hp hx01))
            · intro hr
              exact False.elim (hbNeg.mp hr.1 (hbLhs ▸ hx01))
          · constructor
            · intro hp
              exact False.elim (hx01 (Eq.mpr hp hx02))
            · intro hr
              exact False.elim (hr.2 hx02)
          · constructor
            · intro _
              exact ⟨hbNeg.mpr (fun h => hx01 (hbLhs ▸ h)), hx02⟩
            · intro _
              exact propext ⟨fun h => False.elim (hx01 h), fun h => False.elim (hx02 h)⟩
      | cons _ _ => cases hzs

@[expose] public section

-- `eq-symm`: `(= t1 t2) ↦ (= t2 t1)`.
rare_rewrite ruleEqSymm :
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 1) (pvar 0) with [gSame 0 1] by
  rare_bool

-- `eq-cond-deq`:
-- `(= (= t1 t2) false) ⊢ (= (= t0 t1) (= t0 t2)) ↦ (and (not (= t0 t1)) (not (= t0 t2)))`.
rare_rewrite ruleEqCondDeq :
    [pEq (pEq (pvar 1) (pvar 2)) pFalse] ⊢
      pEq (pEq (pvar 0) (pvar 1)) (pEq (pvar 0) (pvar 2)) ↦
      pAnd2 (pNot (pEq (pvar 0) (pvar 1))) (pNot (pEq (pvar 0) (pvar 2)))
      with [gSame 0 1, gSame 1 2] by
  rare_bool
  · apply condDeq_solve (bLhs := False) (bRhs := True) (by decide) <;>
      first | assumption | (dsimp only [Wire.dynHolds]; assumption)
  · apply condDeq_solve (bLhs := True) (bRhs := False) (by decide) <;>
      first | assumption | (dsimp only [Wire.dynHolds]; assumption)

-- `eq-ite-lift`: `(= (ite c t1 t2) t3) ↦ (ite c (= t1 t3) (= t2 t3))`.
rare_rewrite ruleEqIteLift :
    pEq (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
      pIte (pvar 0) (pEq (pvar 1) (pvar 3)) (pEq (pvar 2) (pvar 3))
      with [gBool 0, gSame 1 2, gSame 2 3] by
  rare_bool
  · exact value_eq_iff_of_heq ‹_ = _ ∧ _ ≍ _›.1 ‹_ = _ ∧ _ ≍ _›.2 ‹_ ≍ _›
  · exact evalEq_mk_iff ‹_ ≍ _› ‹evalPatPureOp? _ Wire.NodeOp.eq _ = some _›

-- `distinct-elim`: `(distinct t1 t2) ↦ (not (= t1 t2))`.
rare_rewrite ruleDistinctElim :
    pDistinct (pvar 0) (pvar 1) ↦ pNot (pEq (pvar 0) (pvar 1)) with [gSame 0 1] by
  rare_bool

-- `distinct-binary-elim`: `(distinct t1 t2) ↦ (not (= t1 t2))`.
rare_rewrite ruleDistinctBinaryElim :
    pDistinct (pvar 0) (pvar 1) ↦ pNot (pEq (pvar 0) (pvar 1)) with [gSame 0 1] by
  rare_bool

/-- All 5 verified Library A Equality/Distinct rules indexed by canonical CPC rule name. -/
def eqRareRules : List (String × VerifiedRule) :=
  [ ("eq-symm", toVerifiedRule ruleEqSymm)
  , ("eq-cond-deq", toVerifiedRule ruleEqCondDeq)
  , ("eq-ite-lift", toVerifiedRule ruleEqIteLift)
  , ("distinct-elim", toVerifiedRule ruleDistinctElim)
  , ("distinct-binary-elim", toVerifiedRule ruleDistinctBinaryElim)
  ]

/-- Deterministic ROM compilation of all 5 verified Equality/Distinct rules. -/
def eqRareRom? : Option ByteArray :=
  encodeVerifiedRom (eqRareRules.map Prod.snd)

end

public section

/-- Any compiled `eqRareRom?` satisfies `SemRomSound`. -/
theorem eqRareRom_sound {rom : ByteArray} (h : eqRareRom? = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound (vrs := eqRareRules.map Prod.snd) h

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Eq
