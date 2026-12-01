/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_assign` (`Spec.Kitten.kitten_assign`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_assign(k, lit, rsn_cid)`. -/
@[expose] def kittenAssignSpec : Spec [i64, i32, i32] [] :=
  fun (kPtr, lit, rsn, ()) m Q _ =>
    ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ ks.ShapesOk E ∧ ks.max_v = E.mv32 ∧
      lit.toNat < 2 * E.effV ∧ ks.trl_end.toNat < E.effV ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ m', (kittenMem E kPtr (kittenAssignStep ks lit rsn) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
