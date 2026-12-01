/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_backtrack` (`Spec.Kitten.kitten_backtrack`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- Precondition bundle for `kitten_backtrack(k, target_lvl)`. -/
structure KittenBacktrackPre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) (target_lvl : BitVec 32) : Prop where
  valid : E.Valid
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : target_lvl = 0#32 ∨ KittenTrailSynced ks

/-- Postcondition bundle for `kitten_backtrack(k, target_lvl)`. -/
structure KittenBacktrackPost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (target_lvl : BitVec 32) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  lvl_eq : ks'.lvl = target_lvl
  te_le : ks'.trl_end.toNat ≤ ks.trl_end.toNat
  pres : KittenBtPreserved ks ks'
  tail : kittenTailEq E.cap ks ks'
  kept : ∀ i < ks'.trl_end.toNat,
    ks'.trl[i]? = ks.trl[i]? ∧
    ks'.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]? =
      ks.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]? ∧
    (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
  below_kept : ∀ i < ks.trl_end.toNat,
    (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat →
    i < ks'.trl_end.toNat

/-- `FullMem`-free contract for `kitten_backtrack(k, target_lvl)`. -/
@[expose] def kittenBacktrackSpec : Spec [i64, i32] [] :=
  fun (kPtr, target_lvl, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      KittenBacktrackPre E P ks target_lvl ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (ks' : KittenState) (m' : Mem 64),
        KittenBacktrackPost E P ks ks' target_lvl →
        (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
