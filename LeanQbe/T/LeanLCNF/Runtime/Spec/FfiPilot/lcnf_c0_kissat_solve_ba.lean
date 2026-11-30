/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `lcnf_c0_kissat_solve_ba` (`Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_ba`)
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

/-- Specification for `lcnf_c0_kissat_solve_ba(rt, ba, work_req, fuel)`. -/
@[expose] public def pilotKissatSolveBASpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ba, workReq, fuel, ()) m Q _ =>
    ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
      baObj.addr = ba ∧ BaCanon baObj ∧
      (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
      if baObj.addr.toNat + 24 + baObj.scalarData.length < 2 ^ 64 ∧
          ffiCarveOk st workReq then
        ∀ r st' m',
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
          (r = 20#64 → ∃ cnf, parseDimacs baObj.scalarData = some cnf ∧ cnf.Unsat) →
          (r = 10#64 → ∃ cnf, parseDimacs baObj.scalarData = some cnf ∧ ¬ cnf.Unsat ∧
            ∃ α, cnf.Sat α) →
          (∀ mv nc i0,
            0 < fuel.toNat →
            plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
            i0 ≤ baObj.scalarData.length →
            parseHeader baObj.scalarData = some (mv, nc, baObj.scalarData.drop i0) →
            UnitUnsatTrace mv (List.replicate (2 * mv) 0#8)
              (baObj.scalarData.drop i0) nc →
            r = 20#64) →
          (∀ mv nc i0 vals' te',
            te' < fuel.toNat →
            plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
            i0 ≤ baObj.scalarData.length →
            parseHeader baObj.scalarData = some (mv, nc, baObj.scalarData.drop i0) →
            UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0
              (baObj.scalarData.drop i0) nc vals' te' →
            (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
            runKissatCheckModel baObj.scalarData (vals'.map UInt8.ofBitVec) mv = true →
            r = 10#64) →
          st'.PreservesMetaExceptEnd st →
          st'.hdr.s_end = st.hdr.s_end →
          st'.rem = st.rem →
          (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ R) m' →
          Q (r, ()) m'
      else
        Q (3#64, ()) m

public theorem pilotKissatSolveBASpec_xfree : Spec.XFree pilotKissatSolveBASpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
