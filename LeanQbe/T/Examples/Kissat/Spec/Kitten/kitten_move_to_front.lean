/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_move_to_front` (`Spec.Kitten.kitten_move_to_front`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_move_to_front(k, v)`. -/
@[expose] def kittenMoveToFrontSpec : Spec [i64, i32] [] :=
  fun (kPtr, _v, ()) m Q _ =>
    ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ ks.ShapesOk E ∧ ks.max_v = E.mv32 ∧ ks.nv.toNat ≤ E.effV ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ qf' ql' qs' qst' qp' qn' qsa' m',
        let ks' : KittenState :=
          { ks with qfirst := qf', qlast := ql', qsearch := qs', qstamp := qst',
                    qprev := qp', qnext := qn', qstampArr := qsa' }
        ks'.ShapesOk E → (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
