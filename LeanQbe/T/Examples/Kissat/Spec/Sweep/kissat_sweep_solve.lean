/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_solve` (`Spec.Sweep.kissat_sweep_solve`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint (`scratch_buf`-only) specification of `kissat_sweep_solve(h, nv, tick_lim)`:
randomizes phases and invokes `kitten_solve`, preserving `KittenInv`, `nv`, assumptions, `neq`,
`KittenTrailSynced`, and UNSAT soundness (`r = 20#64`). -/
@[expose] def sweepSolveSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, nv, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      h.scratch_cap.toNat < dimacsBound ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ ks.nv = nv ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let ks' := kittenStateOfScratch L scr'
        scr'.length = h.scratch_cap.toNat → fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
        KittenInv L P ks' → KittenTrailSynced ks' → ks'.nv = nv → kittenTailEq L ks ks' →
        ks'.nassump = ks.nassump → kittenAssumpLits ks' = kittenAssumpLits ks →
        ks'.neq = ks.neq → (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
        (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepSolveSpec_xfree : Spec.XFree sweepSolveSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
