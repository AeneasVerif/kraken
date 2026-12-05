/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_compute_failing_cid` (`Spec.Kitten.kitten_compute_failing_cid`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- `FullMem`-free contract for `kitten_compute_failing_cid(k, fail_lit)`. -/
@[expose] def kittenComputeFailingCidSpec : Spec [i64, i32] [i32] :=
  fun (kPtr, fail_lit, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.max_v = E.mv32 ∧
      (fail_lit = 0xFFFFFFFF#32 ∨ fail_lit.toNat < 2 * ks.nv.toNat) ∧
      (fail_lit ≠ 0xFFFFFFFF#32 → ks.vals[fail_lit.toNat]? = some 2#8) ∧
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
