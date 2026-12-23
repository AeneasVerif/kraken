/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.Eft.Basic
public import Kraken.Float.Examples.Eft.TwoSum
public import Kraken.Float.Examples.Eft.TwoProd
public import Kraken.Float.Examples.Eft.Compensated

@[expose] public section

/-!
# Eft: Machine-Verified IEEE 754 Error-Free Transformations & Precision-Extension Primitives

Umbrella module re-exporting:
- `Eft.Basic`: Grid & ULP theory, `NearestRounds`/`NearestSqrtRounds`, & **Sterbenz's Lemma**
  (`NondetFloat` & `NondetNormalFloat`);
- `Eft.TwoSum`: **Dekker's `FastTwoSum`**, **Knuth's `TwoSum`** (all-6-modes quadratic accuracy +
  bounded-gap exactness + sharp RUP counterexamples at `1 + 2^(-2p)` + unconditional `Nearest` exactness);
- `Eft.TwoProd`: **`TwoProdFMA`** & **`TwoDivFMA`** (all-6-modes `NondetFloat` & flush-oblivious
  `NondetNormalFloat`), **`TwoSqrtFMA`** (RUP counterexample at `(2^p - 3) * 2^p`, quadratic all-6-modes
  bound, & exact `Nearest`), **Veltkamp Splitting**, & **Dekker's No-FMA `TwoProd`**;
- `Eft.Compensated`: **Ogita–Rump–Oishi `Sum2`**, **Double-Double (`ddAdd`, `ddMul`)**, &
  **FMA `Dot2`** (all-6-modes `NondetFloat` & `NearestRounds`).
-/
