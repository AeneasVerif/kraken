/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vibesat_verify_vxg1` (`Vibesat.Spec.XorGaussWasm.vibesat_verify_vxg1`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Phase-3 read-only `VXG1` witness checker contract (`vibesat_verify_vxg1`):
returns `res = 0#32` (reject, `region` preserved), `1#32` (accept derivations), or `2#32`
(accept UNSAT derivation, certifying `(cnfOfClauses F_cur).Unsat`), with `CommitStepTableOk`. -/
@[expose] def vibesatVerifyVxg1Spec : Spec [i64, i64, i64, i64, i32] [i32, i64, i32] :=
  fun (hp, memBase, memBytes, outOff, _outLen, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (memCap : BitVec 64) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧ outOff.toNat < 2 ^ 32 ∧
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
        (res ≠ 0#32 →
          ∃ wmem : List UInt8,
            wmem.length = memCap.toNat ∧
            (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
            (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
            (nSteps.toNat = 0 ∨
              ∃ off : Nat,
                stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
        Q (res, stepOffAddr, nSteps, ()) m'

theorem vibesatVerifyVxg1Spec_xfree : Spec.XFree vibesatVerifyVxg1Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
