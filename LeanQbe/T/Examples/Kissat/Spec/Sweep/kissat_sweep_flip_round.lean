/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_flip_round` (`Spec.Sweep.kissat_sweep_flip_round`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint (`scratch_buf`-only) specification of `kissat_sweep_flip_round(h, nv)`:
attempts randomized literal flips via `kitten_flip_literal` while preserving `KittenInv`, `nv`,
assumptions, `neq`, and the prefix below `k6Base`. -/
@[expose] def sweepFlipRoundSpec : Spec [i64, i32] [i32] :=
  fun (hp, nv, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      SweepKittenHdr h hp ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ ks.nv = nv ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ret : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        let ks' := kittenStateOfScratch L scr'
        scr'.length = h.scratch_cap.toNat → (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
        KittenInv L P ks' → ks'.nv = nv → kittenTailEq L ks ks' →
        ks'.nassump = ks.nassump → kittenAssumpLits ks' = kittenAssumpLits ks →
        ks'.neq = ks.neq →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ret, ()) m'

theorem sweepFlipRoundSpec_xfree : Spec.XFree sweepFlipRoundSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
