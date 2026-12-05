/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_watch_clause` (`Spec.Kitten.kitten_watch_clause`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_watch_clause(k, cid, l0, l1)`. -/
@[expose] def kittenWatchClauseSpec : Spec [i64, i32, i32, i32] [] :=
  fun (kPtr, cid, l0, l1, ()) m Q _ =>
    ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ ks.ShapesOk E ∧ ks.max_v = E.mv32 ∧ ks.max_cl = E.mc32 ∧
      cid.toNat < E.maxCl ∧ l0.toNat < 2 * E.effV ∧ l1.toNat < 2 * E.effV ∧
      (ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        ((ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
          ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 ≠ cid <<< 1)) ∧
      (ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        ((ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
          ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ ((cid <<< 1) ||| 1#32))) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ m', (kittenMem E kPtr (kittenWatchStep ks cid l0 l1) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
