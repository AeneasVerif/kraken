/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_record_inconsistent_cid`
(`Spec.Kitten.kitten_record_inconsistent_cid`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_record_inconsistent_cid(k, confl)`. -/
@[expose] def kittenRecordInconsistentCidSpec : Spec [i64, i32] [i32] :=
  fun (kPtr, confl, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.max_v = E.mv32 ∧
      ks.lvl = 0#32 ∧
      (confl = 0xFFFFFFFF#32 ∨ confl.toNat < ks.nc.toNat) ∧
      (confl ≠ 0xFFFFFFFF#32 →
        ∀ l ∈ kittenClauseLits ks confl.toNat, ks.vals[l]? = some 2#8) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (cid : BitVec 32) (ks' : KittenState) (m' : Mem 64),
        KittenInv E.cap P ks' →
        KittenTrailSynced ks' →
        kittenTailEq E.cap ks ks' →
        ks'.nv = ks.nv →
        ks'.lvl = ks.lvl →
        ks'.nassump = ks.nassump →
        ks'.assump = ks.assump →
        ks'.incons = ks.incons →
        ks'.neq = ks.neq →
        (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
        (kittenMem E kPtr ks' ⋆ R) m' →
        Q (cid, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
