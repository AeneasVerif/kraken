/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_propagate` (`Spec.Kitten.kitten_propagate`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- Precondition bundle for `kitten_propagate(k)`. -/
structure KittenPropagatePre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) : Prop where
  valid : E.Valid
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : KittenTrailSynced ks

/-- Postcondition bundle for `kitten_propagate(k)`. -/
structure KittenPropagatePost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (confl : BitVec 32) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  pres : KittenPropPreserved ks ks'
  tail : kittenTailEq E.cap ks ks'
  te_ge : ks.trl_end.toNat ≤ ks'.trl_end.toNat
  old_trl : ∀ i < ks.trl_end.toNat,
    ks'.trl[i]? = ks.trl[i]? ∧
    ks'.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
      ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? ∧
    ks'.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]? =
      ks.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]?
  new_trl : ∀ i, ks.trl_end.toNat ≤ i → i < ks'.trl_end.toNat →
    ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks.lvl ∧
    ks'.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32
  no_confl : confl = 0xFFFFFFFF#32 → ks'.prop = ks'.trl_end
  confl_ok : confl ≠ 0xFFFFFFFF#32 →
    confl.toNat < ks'.nc.toNat ∧ ∀ l ∈ kittenClauseLits ks' confl.toNat, ks'.vals[l]? = some 2#8

/-- `FullMem`-free contract for `kitten_propagate(k)`. -/
@[expose] def kittenPropagateSpec : Spec [i64] [i32] :=
  fun (kPtr, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      KittenPropagatePre E P ks ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
        KittenPropagatePost E P ks ks' confl →
        (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
