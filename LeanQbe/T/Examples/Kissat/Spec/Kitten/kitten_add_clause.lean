/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_add_clause` (`Spec.Kitten.kitten_add_clause`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- `FullMem`-free small-footprint contract for `kitten_add_clause(h, lits_ptr, sz)`. -/
@[expose] def kittenAddClauseSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (avail maxV nv : Nat) (P : (Nat → Bool) → Prop)
      (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenLive P h hp avail maxV nv gu scr ∧
      sz.toNat ≤ xs.length ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv) ∧
      kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ array (t := i32) h.scratch_buf scr ⋆
        array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenLive P h hp avail maxV nv gu' scr' →
        (ok = false →
          kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
            kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
