/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_randomize_phases`
(`Spec.Sweep.kissat_sweep_randomize_phases`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint (`scratch_buf`-only) specification of `kissat_sweep_randomize_phases(h, nv)`:
randomizes Kitten variable phases via the isolated `k[25]` PRNG while preserving `KittenInv`, `nv`,
assumptions, `neq`, and the prefix below `k6Base`. -/
@[expose] def sweepRandPhasesSpec : Spec [i64, i32] [] :=
  fun (hp, nv, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      h.scratch_cap.toNat < dimacsBound ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ ks.nv = nv ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        let ks' := kittenStateOfScratch L scr'
        scr'.length = h.scratch_cap.toNat → (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
        KittenInv L P ks' → ks'.nv = nv → kittenTailEq L ks ks' →
        ks'.nassump = ks.nassump → kittenAssumpLits ks' = kittenAssumpLits ks →
        ks'.neq = ks.neq →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

theorem sweepRandPhasesSpec_xfree : Spec.XFree sweepRandPhasesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
