/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vibesat_export_vin1` (`Vibesat.Spec.XorGaussWasm.vibesat_export_vin1`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Phase-1 `VIN1` serializer contract (`vibesat_export_vin1(h, mem_base, mem_bytes)`):
preserves host `SearchPrepMem` read-only and outputs `(ok, outOff, outMax)` within `memBytes`. -/
@[expose] def vibesatExportVin1Spec : Spec [i64, i64, i64] [.bool, i32, i32] :=
  fun (hp, memBase, memBytes, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memCap : BitVec 64) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      524288 ≤ memBytes.toNat ∧ memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
        (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
          outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
        (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
        Q (ok, outOff, outMax, ()) m'

theorem vibesatExportVin1Spec_xfree : Spec.XFree vibesatExportVin1Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
