/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.SpecTable
public import Kraken.Mem
public import Kraken.Separation

/-!
# Pure Small-Footprint `Spec` Combinators (`Kissat.Spec.Lib.Contracts`)

Zero-`Src`, zero-`FullMem`, theorem-free contract combinators designed for `framecalc`-based
small-footprint C0 specifications (`Eq (s.At h) ⋆ array ... ⋆ R`):
1. `PureContract` (`PureContract.toSpec`, `PureContract.det`): zero-memory pure specifications.
2. `ReadContract` (`ReadContract.toSpec`): frame-polymorphic read-only spatial contracts.
3. `StateContract` (`StateContract.toSpec`): frame-polymorphic state-threading contracts with a
   shared `mem` footprint and explicit `frame : S → S → Prop` relation.
4. `FnContract` (`FnContract.toSpec`): general frame-polymorphic contracts with distinct
   input/output witnesses and footprints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lib

open Std.ExtHashMap
open LeanQbe.T

/-- Pure zero-memory contract (`Float64`, pure bitops, sizing math, pure predicates). -/
structure PureContract (as rs : List Ty) where
  pre  : Tup Val as → Prop := fun _ => True
  post : Tup Val as → Tup Val rs → Prop

/-- Expand a `PureContract` into an exit-insensitive `Spec as rs`. -/
@[expose] def PureContract.toSpec {as rs : List Ty} (K : PureContract as rs) : Spec as rs :=
  fun args m Q _ => K.pre args ∧ ∀ res, K.post args res → Q res m

/-- Deterministic pure zero-memory specification for total function `f`. -/
@[expose] def PureContract.det {as rs : List Ty} (f : Tup Val as → Tup Val rs) : Spec as rs :=
  PureContract.toSpec { post := fun a r => r = f a }

/-- Frame-polymorphic read-only spatial contract (`m` unmodified; `framecalc`-ready flat `⋆`-chain
with opaque frame `R`). -/
structure ReadContract (as rs : List Ty) (W : Type) where
  pre  : Tup Val as → W → Prop := fun _ _ => True
  mem  : Tup Val as → W → (Mem 64 → Prop)
  post : Tup Val as → W → Tup Val rs → Prop

/-- Expand a `ReadContract` into an exit-insensitive `Spec as rs`. -/
@[expose] def ReadContract.toSpec {as rs : List Ty} {W : Type}
    (K : ReadContract as rs W) : Spec as rs :=
  fun args m Q _ =>
    ∃ (w : W) (R : Mem 64 → Prop),
      K.pre args w ∧ (K.mem args w ⋆ R) m ∧
      ∀ res, K.post args w res → Q res m

/-- Frame-polymorphic small-footprint state-threading contract (`framecalc`-ready flat `mem`
footprint + opaque frame `R` + explicit `frame : S → S → Prop` relation). -/
structure StateContract (as rs : List Ty) (S : Type) where
  pre   : Tup Val as → S → Prop := fun _ _ => True
  mem   : Tup Val as → S → (Mem 64 → Prop)
  frame : S → S → Prop := fun _ _ => True
  post  : Tup Val as → S → Tup Val rs → S → Prop

/-- Expand a `StateContract` into an exit-insensitive `Spec as rs`. -/
@[expose] def StateContract.toSpec {as rs : List Ty} {S : Type}
    (K : StateContract as rs S) : Spec as rs :=
  fun args m Q _ =>
    ∃ (s : S) (R : Mem 64 → Prop),
      K.pre args s ∧ (K.mem args s ⋆ R) m ∧
      ∀ res s' m', K.frame s s' → K.post args s res s' →
        (K.mem args s' ⋆ R) m' → Q res m'

/-- General frame-polymorphic spatial contract (`mem` and `postMem` may differ in shape or witness
type, e.g. allocator/init `region → Eq (s.At h) ⋆ ...` or `solve_bytes`). -/
structure FnContract (as rs : List Ty) (W W' : Type) where
  pre     : Tup Val as → W → Prop := fun _ _ => True
  mem     : Tup Val as → W → (Mem 64 → Prop)
  post    : Tup Val as → W → Tup Val rs → W' → Prop
  postMem : Tup Val as → W → Tup Val rs → W' → (Mem 64 → Prop)

/-- Expand an `FnContract` into an exit-insensitive `Spec as rs`. -/
@[expose] def FnContract.toSpec {as rs : List Ty} {W W' : Type}
    (K : FnContract as rs W W') : Spec as rs :=
  fun args m Q _ =>
    ∃ (w : W) (R : Mem 64 → Prop),
      K.pre args w ∧ (K.mem args w ⋆ R) m ∧
      ∀ res w' m', K.post args w res w' → (K.postMem args w res w' ⋆ R) m' → Q res m'

end LeanQbe.T.Examples.Kissat.Spec.Lib
