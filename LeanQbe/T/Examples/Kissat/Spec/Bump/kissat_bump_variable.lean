/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_bump_variable` (`Spec.Bump.kissat_bump_variable`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_bump_variable(h, v)`: owns `FullHdr`, `heap`, `pos`,
and `score`, updating `h.scinc`, `heap`, `pos`, and `score` while preserving array lengths and all
other header fields. -/
@[expose] def bumpVariableSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (hpArr psArr : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BumpVarOk h hpArr psArr sc ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.heap hpArr ⋆
        array (t := i32) h.pos psArr ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (hp' ps' : List (BitVec 32)) (sc' : List (BitVec 64))
        (m' : Mem 64),
        hp'.length = hpArr.length → ps'.length = psArr.length → sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array (t := i32) h.heap hp' ⋆
          array (t := i32) h.pos ps' ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
