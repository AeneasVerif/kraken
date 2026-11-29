/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1

/-!
# Kissat `Spec.UnsatPkg` / `Proofs.UnsatPkg` Parity & Definitional Compatibility Test

Verifies that the new `FullMem`-free `Spec.UnsatPkg` and `Proofs.UnsatPkg` declarations
match legacy `Proof.Spec.Solver` / `Proof.Spec.SatNv1` definitionally (`rfl`) on all
pure constants/preconditions/footprints and logically (`↔` / package transport) on
`UnitUnsatTrace`-indexed contracts (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatUnsatPkgTest

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open Kraken.Bedrock2.Test

/-! ## 1. Exact Definitional Equality (`rfl`) for Pure Constants, Bounds & Footprints -/

theorem fullM6ExtBytes_eq : Spec.fullM6ExtBytes = Src.fullM6ExtBytes := rfl

theorem fullFixedBytes_eq (mv : Nat) :
    Spec.fullFixedBytes mv = Proof.Spec.fullFixedBytes mv := rfl

theorem solveBytesPre_eq (cp cl wp wl : BitVec 64) (bs : List UInt8) (w : Nat) :
    Spec.Solver.SolveBytesPre cp cl wp wl bs w =
      Proof.Spec.Solver.SolveBytesPre cp cl wp wl bs w := rfl

theorem solveBytesMem_eq (cp wp : BitVec 64) (bs : List UInt8) (w : Nat) :
    Spec.Solver.solveBytesMem cp wp bs w = Proof.Spec.Solver.solveBytesMem cp wp bs w := rfl

theorem fullNvUnsatBytes_eq :
    Spec.fullNvUnsatBytes = Proof.Spec.fullNvUnsatBytes := rfl

theorem fullNvUnsatCnf_eq :
    Spec.fullNvUnsatCnf = Proof.Spec.fullNvUnsatCnf := rfl

theorem nvM6CnfPtr_eq : Spec.nvM6CnfPtr = Proof.Spec.nvM6CnfPtr := rfl

theorem nvM6WorkLen_eq : Spec.nvM6WorkLen = Proof.Spec.nvM6WorkLen := rfl

theorem nvM6UnsatBytes_eq : Spec.nvM6UnsatBytes = Proof.Spec.nvM6UnsatBytes := rfl

theorem nvM6UnsatCnf_eq : Spec.nvM6UnsatCnf = Proof.Spec.nvM6UnsatCnf := rfl

theorem nvM6UnsatWorkPtr_eq : Spec.nvM6UnsatWorkPtr = Proof.Spec.nvM6UnsatWorkPtr := rfl

theorem nvM6UnsatInitMem_eq : Spec.nvM6UnsatInitMem = Proof.Spec.nvM6UnsatInitMem := rfl

theorem m6NvWorkLen_eq_legacy : Spec.m6NvWorkLen = Proof.Spec.m6NvWorkLen := rfl

theorem m6NvPayload_eq_legacy (bs : List UInt8) :
    Spec.m6NvPayload bs = Proof.Spec.m6NvPayload bs := rfl

/-! ## 2. Logical Equivalence & Package Transport Against Legacy `Proof.Spec` -/

theorem unitUnsatTrace_iff (mv : Nat) (vals : List (BitVec 8)) (bs : List UInt8) (nc : Nat) :
    Spec.UnitUnsatTrace mv vals bs nc ↔ Proof.Spec.UnitUnsatTrace mv vals bs nc := by
  constructor
  · intro h
    induction h with
    | conflict hl hpc hv htail => exact Proof.Spec.UnitUnsatTrace.conflict hl hpc hv htail
    | step hl hpc hv _ ih => exact Proof.Spec.UnitUnsatTrace.step hl hpc hv ih
  · intro h
    induction h with
    | conflict hl hpc hv htail => exact Spec.UnitUnsatTrace.conflict hl hpc hv htail
    | step hl hpc hv _ ih => exact Spec.UnitUnsatTrace.step hl hpc hv ih

theorem unitUnsatForced_iff (bs : List UInt8) (cp wp fuel : BitVec 64) (w : Nat) :
    Spec.Solver.UnitUnsatForced bs cp wp fuel w ↔
      Proof.Spec.Solver.UnitUnsatForced bs cp wp fuel w := by
  constructor
  · rintro ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, (unitUnsatTrace_iff _ _ _ _).mp h7⟩
  · rintro ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, (unitUnsatTrace_iff _ _ _ _).mpr h7⟩

theorem solveBytesPost_iff (bs : List UInt8) (cp wp fuel : BitVec 64) (w : Nat)
    (r : BitVec 64) :
    Spec.Solver.SolveBytesPost bs cp wp fuel w r ↔
      Proof.Spec.Solver.SolveBytesPost bs cp wp fuel w r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hu => h3 ((unitUnsatForced_iff _ _ _ _ _).mpr hu)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hu => h3 ((unitUnsatForced_iff _ _ _ _ _).mp hu)⟩

theorem solveBytesSpec_iff (a : Tup Val [i64, i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    Spec.Solver.solveBytesSpec a m Q X ↔ Proof.Spec.Solver.solveBytesSpec a m Q X := by
  constructor <;>
    · rintro ⟨⟨bs, w⟩, R, hpre, hm, hk⟩
      refine ⟨⟨bs, w⟩, R, hpre, hm, fun ⟨r, ()⟩ () m' hp hm' => ?_⟩
      first
      | exact hk (r, ()) () m' ((solveBytesPost_iff _ _ _ _ _ _).mpr hp) hm'
      | exact hk (r, ()) () m' ((solveBytesPost_iff _ _ _ _ _ _).mp hp) hm'

theorem commonUnsatSolveReq_iff (bs : List UInt8) (cp wp fuel : BitVec 64) (w : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) :
    Spec.CommonUnsatSolveReq bs cp wp fuel w R Q ↔
      Proof.Spec.CommonUnsatSolveReq bs cp wp fuel w R Q := by
  constructor <;>
    · intro h r m' h1 h2 h3 hm
      refine h r m' h1 h2 (fun mv nc i0 a1 a2 a3 a4 a5 a6 a7 => ?_) hm
      first
      | exact h3 mv nc i0 a1 a2 a3 a4 a5 a6 ((unitUnsatTrace_iff _ _ _ _).mpr a7)
      | exact h3 mv nc i0 a1 a2 a3 a4 a5 a6 ((unitUnsatTrace_iff _ _ _ _).mp a7)

/-- Convert any legacy `Proof.Spec.KissatUnsatPkg` into a `FullMem`-free `Spec.KissatUnsatPkg`. -/
def pkgOfLegacy (P : Proof.Spec.KissatUnsatPkg) : Spec.KissatUnsatPkg where
  mod := P.mod
  inlPolicy := P.inlPolicy
  entryFn := P.entryFn
  entryFn_fn := P.entryFn_fn
  entryFn_sig := P.entryFn_sig
  entry_mem := P.entry_mem
  env := P.env
  moduleOk := P.moduleOk
  noExit := P.noExit
  solve_intro := fun hc hw hm hreq =>
    P.solve_intro hc hw hm ((commonUnsatSolveReq_iff _ _ _ _ _ _ _).mp hreq)

/-- Convert any `Spec.KissatUnsatPkg` back into a legacy `Proof.Spec.KissatUnsatPkg`. -/
def pkgToLegacy (P : Spec.KissatUnsatPkg) : Proof.Spec.KissatUnsatPkg where
  mod := P.mod
  inlPolicy := P.inlPolicy
  entryFn := P.entryFn
  entryFn_fn := P.entryFn_fn
  entryFn_sig := P.entryFn_sig
  entry_mem := P.entry_mem
  env := P.env
  moduleOk := P.moduleOk
  noExit := P.noExit
  solve_intro := fun hc hw hm hreq =>
    P.solve_intro hc hw hm ((commonUnsatSolveReq_iff _ _ _ _ _ _ _).mpr hreq)

/-! ## 3. Standard-Axiom Audits (`<= std3`) -/

#print axioms Spec.fid_solve_bytes_sound_of_fn
#print axioms Spec.fid_solve_bytes_host_sound
#print axioms Spec.fid_unsat_nv_of_fn
#print axioms Spec.moduleCheckAcyclic_of_moduleOk
#print axioms Spec.fullM6_unsat_nv
#print axioms Spec.solveBytesSpec_xfree
#print axioms solveBytesSpec_iff
#print axioms pkgOfLegacy
#print axioms pkgToLegacy

end LeanQbeTest.T.KissatUnsatPkgTest
