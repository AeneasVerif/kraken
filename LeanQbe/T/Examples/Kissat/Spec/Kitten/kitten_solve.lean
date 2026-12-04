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
# Specification of `kitten_solve` (`Spec.Kitten.kitten_solve`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- `FullMem`-free contract for `kitten_solve(h, tick_lim)`.
On return `r = 20#64`, proves `∀ β, ¬ P β` (UNSAT) while restoring `Eq (h'.At hp) ⋆ kittenWorkMem`
with `h' = { h with fuel := fuel' }` satisfying `KittenHdrOk h' hp avail maxV`. When the pre-solve
embedded state carries `incons ≠ 0#32` (at `lvl = 0#32`), deterministically returns `20#64`. -/
@[expose] def kittenSolveSpec : Spec [i64, i64] [i64] := fun (hp, _tick_lim, ()) m Q _ =>
  ∃ (h : FullHdr) (avail maxV nv : Nat) (P : (Nat → Bool) → Prop)
    (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
    KittenLive P h hp avail maxV nv gu scr ∧
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) m ∧
    ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      let h' : FullHdr := { h with fuel := fuel' }
      KittenHdrOk h' hp avail maxV →
      scr'.length = h.scratch_cap.toNat →
      fuel'.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∀ β, ¬ P β) →
      ((kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
        r = 20#64) →
      (Eq (h'.At hp) ⋆ kittenWorkMem h' hp avail gu scr' ⋆ R) m' →
      Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
