/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `lcnf_c0_kissat_raw` (`Runtime.Spec.FfiPilot.lcnf_c0_kissat_raw`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Plain

/-- Specification for `lcnf_c0_kissat_raw(rt, cnf_ptr, cnf_len, work_req, fuel)`.
Never panics (`XPost := False`): returns `3#64` on invalid/OOM scratch carve, else delegates
to `Kissat.Plain.kissat_solve_bytes` and reclaims the carved `s_end` workspace. -/
@[expose] public def pilotKissatRawSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cnfPtr, cnfLen, workReq, fuel, ()) m Q _ =>
    ∃ (st : RtC0State) (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cnfLen = BitVec.ofNat 64 cnfBytes.length ∧
      cnfPtr.toNat + cnfBytes.length < 2 ^ 64 ∧
      (rtC0Inv rt st ⋆ bytes cnfPtr cnfBytes ⋆ R) m ∧
      if ffiCarveOk st workReq then
        ∀ r st' m',
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
          (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧
            ∃ α, cnf.Sat α) →
          (∀ mv nc i0,
            0 < fuel.toNat →
            plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
            i0 ≤ cnfBytes.length →
            parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
            UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc →
            r = 20#64) →
          (∀ mv nc i0 vals' te',
            te' < fuel.toNat →
            plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
            i0 ≤ cnfBytes.length →
            parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
            UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0
              (cnfBytes.drop i0) nc vals' te' →
            (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
            runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true →
            r = 10#64) →
          st'.PreservesMetaExceptEnd st →
          st'.hdr.s_end = st.hdr.s_end →
          st'.rem = st.rem →
          (rtC0Inv rt st' ⋆ bytes cnfPtr cnfBytes ⋆ R) m' →
          Q (r, ()) m'
      else
        Q (3#64, ()) m

public theorem pilotKissatRawSpec_xfree : Spec.XFree pilotKissatRawSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
