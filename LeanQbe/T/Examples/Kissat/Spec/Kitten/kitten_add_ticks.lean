/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_add_ticks` (`Spec.Kitten.kitten_add_ticks`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_add_ticks(k, delta)`. -/
@[expose] def kittenAddTicksSpec : Spec [i64, i64] [] := fun (kPtr, _delta, ()) m Q _ =>
  ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
    E.Valid ∧ ks.ShapesOk E ∧ (kittenMem E kPtr ks ⋆ R) m ∧
    ∀ tk' m',
      (kittenMem E kPtr { ks with ticks := tk' } ⋆ R) m' →
      Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
