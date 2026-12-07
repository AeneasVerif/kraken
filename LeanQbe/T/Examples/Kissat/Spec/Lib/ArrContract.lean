/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet

/-!
# Generic `ArrSet`-Indexed Frame-Widening Contracts (`Kissat.Spec.Lib.ArrContract`)

Zero-`Src`, zero-`Proof`, zero-`FullMem`, theorem-free data representation of canonical
`ArrSet`-indexed Kissat specifications (`ArrContract` and `M6ArrContract`) together with
footprint widening (`onFootprint`) and `ArrVals.patch`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Pointwise array-value update: takes `new` on tags in `arrs` and `old` elsewhere.
Unfolds to nested `ArrVals.set` for literal `arrs`. -/
@[expose] def ArrVals.patch : List ArrayFieldTag → ArrVals → ArrVals → ArrVals
  | [], old, _ => old
  | a :: as, old, new => (ArrVals.patch as old new).set a (new a)

/-- Frame-stability predicate for caller extra frames `F`:
`F hp h` does not depend on mutable header fields. -/
@[expose] def FrameCfgStable (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop :=
  ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2

/-- Canonical small-footprint `ArrSet` specification as data.
`G` is the type of ghost witnesses (`Unit` if none).
- `noop` captures read-only or early-return outcomes at the input memory `m` (defaults to `False`).
- `post` captures state-updating outcomes at the output memory `m'`.
By convention the first conjunct of `post` is `h.CfgEq h'`. -/
structure ArrContract (as rs : List Ty) (G : Type) where
  hp   : Tup Val as → BitVec 64
  arrs : List ArrayFieldTag
  pre  : Tup Val as → G → FullHdr → ArrVals → Prop
  noop : Tup Val as → G → FullHdr → ArrVals → Tup Val rs → Prop := fun _ _ _ _ _ => False
  post : Tup Val as → G → FullHdr → ArrVals → Tup Val rs → FullHdr → ArrVals → Prop

/-- Expand an `ArrContract` into its canonical small-footprint exit-insensitive `Spec as rs`. -/
@[expose] def ArrContract.toSpec {as rs G} (c : ArrContract as rs G) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h vs ∧
      (Eq (h.At (c.hp args)) ⋆ ArrSet h c.arrs vs ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        c.post args g h vs res h' vs' →
        (Eq (h'.At (c.hp args)) ⋆ ArrSet h' c.arrs vs' ⋆ R) m' → Q res m'

/-- Expand an `ArrContract` onto a caller footprint `big`, with caller frame `F` and extra
caller-side precondition `W`. Arrays in `big \ c.arrs` are preserved via `ArrVals.patch`. -/
@[expose] def ArrContract.onFootprint {as rs G} (c : ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → ArrVals → Prop) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h vs ∧ W h vs ∧
      (Eq (h.At (c.hp args)) ⋆ ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        c.post args g h vs res h' vs' →
        (Eq (h'.At (c.hp args)) ⋆ ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆
          F (c.hp args) h' ⋆ R) m' → Q res m'

/-- Canonical `ArrSet` + `M6HdrExt` (`array64 (hp - 2304#64) ext`) specification as data.
By convention the first conjunct of `post` is `h.CfgEq h'`. -/
structure M6ArrContract (as rs : List Ty) (G : Type) where
  hp   : Tup Val as → BitVec 64
  arrs : List ArrayFieldTag
  pre  : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals → Prop
  noop : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals → Tup Val rs → Prop :=
    fun _ _ _ _ _ _ => False
  post : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals →
    Tup Val rs → FullHdr → List (BitVec 64) → ArrVals → Prop

/-- Expand an `M6ArrContract` into its canonical small-footprint exit-insensitive `Spec as rs`. -/
@[expose] def M6ArrContract.toSpec {as rs G} (c : M6ArrContract as rs G) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h ext vs ∧
      (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
        ArrSet h c.arrs vs ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h ext vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        c.post args g h ext vs res h' ext' vs' →
        (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
          ArrSet h' c.arrs vs' ⋆ R) m' → Q res m'

/-- Expand an `M6ArrContract` onto a caller footprint `big`, with caller frame `F` and extra
caller-side precondition `W`. Arrays in `big \ c.arrs` are preserved via `ArrVals.patch`. -/
@[expose] def M6ArrContract.onFootprint {as rs G} (c : M6ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → List (BitVec 64) → ArrVals → Prop) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h ext vs ∧ W h ext vs ∧
      (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
        ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h ext vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        c.post args g h ext vs res h' ext' vs' →
        (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
          ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆ F (c.hp args) h' ⋆ R) m' → Q res m'

end LeanQbe.T.Examples.Kissat.Spec.Lib
