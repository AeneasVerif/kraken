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
# Specification of `kitten_init` (`Spec.Kitten.kitten_init`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- `FullMem`-free contract for `kitten_init(h, nv)`.
Requires `KittenHdrOk`, `nv ≤ maxV`, `KittenHwmClean` (trivially satisfied when
`gu[33] = 0xFFFFFFFFu`), and `Eq (h.At hp) ⋆ kittenWorkMem`. Establishes `KittenLive P` for
every semantic model predicate `P`. -/
@[expose] def kittenInitSpec : Spec [i64, i32] [] := fun (hp, nv, ()) m Q _ =>
  ∃ (h : FullHdr) (avail maxV : Nat) (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
    KittenHdrOk h hp avail maxV ∧
    nv.toNat ≤ maxV ∧
    gu.length = 64 ∧
    scr.length = h.scratch_cap.toNat ∧
    KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) m ∧
    ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      (∀ P : (Nat → Bool) → Prop, KittenLive P h hp avail maxV nv.toNat gu' scr') →
      (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu' scr' ⋆ R) m' →
      Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
