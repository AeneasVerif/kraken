/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Sat
public import LeanQbe.T.Notation
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Examples.LratBytes.Ref.Format

/-!
# Top-Level Soundness & Concrete Non-Vacuity Contracts (`LratBytes.Spec.Lib.TopContracts`)

Lightweight entry-point contracts (`lratCheckBytesSpec`, `lratCheckBytesEncodedSpec`,
`lratCheckBytesAcceptSpec`, `lratCheckBytesRejectSpec`) with minimal imports (zero Kraken/Rules
dependencies) so `LratBytes.lean` preserves its lightweight `meta import` footprint.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T

/-- Top-level source contract for
`lrat_check_bytes(cnf_ptr, cnf_len, prf_ptr, prf_len, work_ptr, work_len)`:
assumes zero structural properties of `cnfBytes`, `prfBytes`, or `work`,
leaves `cnfBytes` and `prfBytes` untouched and `work` as `region work_ptr work_len`,
returns `0` or `1`, and returns `1` only when `parseDimacs cnfBytes` succeeds on an
unsatisfiable `CNF Nat`. -/
def lratCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (R_mem : Mem 64 → Prop),
    args = (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
            prf_ptr, BitVec.ofNat 64 prfBytes.length,
            work_ptr, BitVec.ofNat 64 work_len, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
    work_ptr.toNat + work_len < 2 ^ 64 ∧
    ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆ R_mem) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (r = 0 ∨ r = 1) →
      (r = 1 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆
        region work_ptr work_len) ⋆ R_mem) m' →
      Q (r, ()) m'

/-- Corollary contract for an encoded `ValidDimacsCnf cnf`. -/
def lratCheckBytesEncodedSpec (cnf : CNF Nat) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ValidDimacsCnf cnf ∧
    ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (prfBytes : List UInt8) (work_len : Nat)
      (R_mem : Mem 64 → Prop),
      args = (cnf_ptr, BitVec.ofNat 64 (encodeDimacs cnf).length,
              prf_ptr, BitVec.ofNat 64 prfBytes.length,
              work_ptr, BitVec.ofNat 64 work_len, ()) ∧
      cnf_ptr.toNat + (encodeDimacs cnf).length < 2 ^ 64 ∧
      prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + work_len < 2 ^ 64 ∧
      ((Eq ((encodeDimacs cnf).At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
        R_mem) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0 ∨ r = 1) → (r = 1 → cnf.Unsat) →
        ((Eq ((encodeDimacs cnf).At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆
          region work_ptr work_len) ⋆ R_mem) m' →
        Q (r, ()) m'

/-- Concrete accepting non-vacuity contract on `(nvDimacsBytes, nvLratAcceptBytes, 512)`. -/
def lratCheckBytesAcceptSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (R_mem : Mem 64 → Prop),
    args = (cnf_ptr, BitVec.ofNat 64 nvDimacsBytes.length,
            prf_ptr, BitVec.ofNat 64 nvLratAcceptBytes.length,
            work_ptr, 512#64, ()) ∧
    cnf_ptr.toNat + nvDimacsBytes.length < 2 ^ 64 ∧
    prf_ptr.toNat + nvLratAcceptBytes.length < 2 ^ 64 ∧
    work_ptr.toNat + 512 < 2 ^ 64 ∧
    ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratAcceptBytes.At prf_ptr) ⋆ region work_ptr 512) ⋆
      R_mem) m ∧
    ∀ (m' : Mem 64),
      nvBytesCnf.Unsat →
      ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratAcceptBytes.At prf_ptr) ⋆ region work_ptr 512) ⋆
        R_mem) m' →
      Q (1, ()) m'

/-- Concrete rejecting non-vacuity contract on `(nvDimacsBytes, nvLratRejectBytes, 512)`. -/
def lratCheckBytesRejectSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (R_mem : Mem 64 → Prop),
    args = (cnf_ptr, BitVec.ofNat 64 nvDimacsBytes.length,
            prf_ptr, BitVec.ofNat 64 nvLratRejectBytes.length,
            work_ptr, 512#64, ()) ∧
    cnf_ptr.toNat + nvDimacsBytes.length < 2 ^ 64 ∧
    prf_ptr.toNat + nvLratRejectBytes.length < 2 ^ 64 ∧
    work_ptr.toNat + 512 < 2 ^ 64 ∧
    ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratRejectBytes.At prf_ptr) ⋆ region work_ptr 512) ⋆
      R_mem) m ∧
    ∀ (m' : Mem 64),
      ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratRejectBytes.At prf_ptr) ⋆ region work_ptr 512) ⋆
        R_mem) m' →
      Q (0, ()) m'

end LeanQbe.T.Examples.LratBytes
