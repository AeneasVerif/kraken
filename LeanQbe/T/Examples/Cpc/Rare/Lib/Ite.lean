/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics

/-!
# CPC RARE Library A: ITE Rewrites

Verified `ite` RARE rewrite rules (`RewriteRule.Sound`) for CPC Phase 2 Library A.
Implements the 17 non-constructor `ite_*` DSL rules from `smtlib-cpc-0.1.0` and
compiles them deterministically into a verified RARE bytecode ROM (`SemRomSound`).
-/

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Ite

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops.Core

@[expose] public section

-- `ite-neg-branch`: `(= (not z) y) ⊢ (ite x y z) ↦ (= x y)`.
rare_rewrite ruleIteNegBranch :
    [pEq (pNot (pvar 2)) (pvar 1)] ⊢ pIte (pvar 0) (pvar 1) (pvar 2) ↦
      pEq (pvar 0) (pvar 1) with [gBool 0, gBool 1, gBool 2] by
  rare_bool
  constructor
  · intro hz hy
    exact ‹¬ _ ↔ _›.mpr hy hz
  · intro hny
    exact Classical.byContradiction fun hnz => hny (‹¬ _ ↔ _›.mp hnz)

-- `ite-then-true`: `(ite x true y) ↦ (or x y)`.
rare_rewrite ruleIteThenTrue :
    pIte (pvar 0) pTrue (pvar 1) ↦ pOr2 (pvar 0) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `ite-then-false`: `(ite x false y) ↦ (and (not x) y)`.
rare_rewrite ruleIteThenFalse :
    pIte (pvar 0) pFalse (pvar 1) ↦ pAnd2 (pNot (pvar 0)) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `ite-else-true`: `(ite x y true) ↦ (or (not x) y)`.
rare_rewrite ruleIteElseTrue :
    pIte (pvar 0) (pvar 1) pTrue ↦ pOr2 (pNot (pvar 0)) (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `ite-then-lookahead-self`: `(ite x x y) ↦ (ite x true y)`.
rare_rewrite ruleIteThenLookaheadSelf :
    pIte (pvar 0) (pvar 0) (pvar 1) ↦ pIte (pvar 0) pTrue (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `ite-else-lookahead-self`: `(ite x y x) ↦ (ite x y false)`.
rare_rewrite ruleIteElseLookaheadSelf :
    pIte (pvar 0) (pvar 1) (pvar 0) ↦ pIte (pvar 0) (pvar 1) pFalse with [gBool 0, gBool 1] by
  rare_bool

-- `ite-then-lookahead-not-self`: `(ite x (not x) y) ↦ (ite x false y)`.
rare_rewrite ruleIteThenLookaheadNotSelf :
    pIte (pvar 0) (pNot (pvar 0)) (pvar 1) ↦
      pIte (pvar 0) pFalse (pvar 1) with [gBool 0, gBool 1] by
  rare_bool

-- `ite-else-lookahead-not-self`: `(ite x y (not x)) ↦ (ite x y true)`.
rare_rewrite ruleIteElseLookaheadNotSelf :
    pIte (pvar 0) (pvar 1) (pNot (pvar 0)) ↦
      pIte (pvar 0) (pvar 1) pTrue with [gBool 0, gBool 1] by
  rare_bool

-- `ite-expand`: `(ite x y z) ↦ (and (or (not x) y) (or x z))`.
rare_rewrite ruleIteExpand :
    pIte (pvar 0) (pvar 1) (pvar 2) ↦
      pAnd2 (pOr2 (pNot (pvar 0)) (pvar 1)) (pOr2 (pvar 0) (pvar 2))
      with [gBool 0, gBool 1, gBool 2] by
  rare_bool <;>
    simp only [boolVariadicFold_or_cons, boolVariadicFold_or_nil, smtOr,
      _root_.or_false, not_false_eq_true] at * <;>
    first | trivial | exact ‹_ ↔ _›

-- `ite-true-cond`: `(ite true x y) ↦ x`.
rare_rewrite ruleIteTrueCond :
    pIte pTrue (pvar 0) (pvar 1) ↦ pvar 0 with [gSame 0 1] by
  rare_bool

-- `ite-false-cond`: `(ite false x y) ↦ y`.
rare_rewrite ruleIteFalseCond :
    pIte pFalse (pvar 0) (pvar 1) ↦ pvar 1 with [gSame 0 1] by
  rare_bool

-- `ite-not-cond`: `(ite (not c) x y) ↦ (ite c y x)`.
rare_rewrite ruleIteNotCond :
    pIte (pNot (pvar 0)) (pvar 1) (pvar 2) ↦
      pIte (pvar 0) (pvar 2) (pvar 1) with [gBool 0, gSame 1 2] by
  rare_bool

-- `ite-eq-branch`: `(ite c x x) ↦ x`.
rare_rewrite ruleIteEqBranch :
    pIte (pvar 0) (pvar 1) (pvar 1) ↦ pvar 1 with [gBool 0] by
  rare_bool

-- `ite-then-lookahead`: `(ite c (ite c x y) z) ↦ (ite c x z)`.
rare_rewrite ruleIteThenLookahead :
    pIte (pvar 0) (pIte (pvar 0) (pvar 1) (pvar 2)) (pvar 3) ↦
      pIte (pvar 0) (pvar 1) (pvar 3) with [gBool 0, gSame 1 2, gSame 2 3] by
  rare_bool

-- `ite-else-lookahead`: `(ite c x (ite c y z)) ↦ (ite c x z)`.
rare_rewrite ruleIteElseLookahead :
    pIte (pvar 0) (pvar 1) (pIte (pvar 0) (pvar 2) (pvar 3)) ↦
      pIte (pvar 0) (pvar 1) (pvar 3) with [gBool 0, gSame 1 2, gSame 2 3] by
  rare_bool

-- `ite-then-neg-lookahead`: `(ite c (ite (not c) x y) z) ↦ (ite c y z)`.
rare_rewrite ruleIteThenNegLookahead :
    pIte (pvar 0) (pIte (pNot (pvar 0)) (pvar 1) (pvar 2)) (pvar 3) ↦
      pIte (pvar 0) (pvar 2) (pvar 3) with [gBool 0, gSame 1 2, gSame 2 3] by
  rare_bool

-- `ite-else-neg-lookahead`: `(ite c x (ite (not c) y z)) ↦ (ite c x y)`.
rare_rewrite ruleIteElseNegLookahead :
    pIte (pvar 0) (pvar 1) (pIte (pNot (pvar 0)) (pvar 2) (pvar 3)) ↦
      pIte (pvar 0) (pvar 1) (pvar 2) with [gBool 0, gSame 1 2, gSame 2 3] by
  rare_bool

/-- All 17 verified Library A ITE rules indexed by canonical CPC rule name. -/
def iteRareRules : List (String × VerifiedRule) :=
  [ ("ite-neg-branch", toVerifiedRule ruleIteNegBranch)
  , ("ite-then-true", toVerifiedRule ruleIteThenTrue)
  , ("ite-then-false", toVerifiedRule ruleIteThenFalse)
  , ("ite-else-true", toVerifiedRule ruleIteElseTrue)
  , ("ite-then-lookahead-self", toVerifiedRule ruleIteThenLookaheadSelf)
  , ("ite-else-lookahead-self", toVerifiedRule ruleIteElseLookaheadSelf)
  , ("ite-then-lookahead-not-self", toVerifiedRule ruleIteThenLookaheadNotSelf)
  , ("ite-else-lookahead-not-self", toVerifiedRule ruleIteElseLookaheadNotSelf)
  , ("ite-expand", toVerifiedRule ruleIteExpand)
  , ("ite-true-cond", toVerifiedRule ruleIteTrueCond)
  , ("ite-false-cond", toVerifiedRule ruleIteFalseCond)
  , ("ite-not-cond", toVerifiedRule ruleIteNotCond)
  , ("ite-eq-branch", toVerifiedRule ruleIteEqBranch)
  , ("ite-then-lookahead", toVerifiedRule ruleIteThenLookahead)
  , ("ite-else-lookahead", toVerifiedRule ruleIteElseLookahead)
  , ("ite-then-neg-lookahead", toVerifiedRule ruleIteThenNegLookahead)
  , ("ite-else-neg-lookahead", toVerifiedRule ruleIteElseNegLookahead)
  ]

/-- Deterministic ROM compilation of all 17 verified ITE rules (`encodeVerifiedRom`). -/
def iteRareRom? : Option ByteArray :=
  encodeVerifiedRom (iteRareRules.map Prod.snd)

end

public section

/-- Any compiled `iteRareRom?` satisfies `SemRomSound`. -/
theorem iteRareRom_sound {rom : ByteArray} (h : iteRareRom? = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound (vrs := iteRareRules.map Prod.snd) h

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Ite
