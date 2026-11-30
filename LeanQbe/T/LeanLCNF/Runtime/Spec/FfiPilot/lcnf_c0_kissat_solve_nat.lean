/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `lcnf_c0_kissat_solve_nat` (`Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_nat`)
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

/-- Specification for `lcnf_c0_kissat_solve_nat(rt, a, work_req, fuel)`.
Handles both tagged `L ≤ 7` sentineled Nats (via `rt->scratch[0]`) and boxed `L ≥ 8` MPZs
(zero-copy directly from `a + 16`), never panicking. -/
@[expose] public def pilotKissatSolveNatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, a, workReq, fuel, ()) m Q _ =>
    ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
      (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
      scrLimbs.length < 2 ^ 64 ∧
      RtNatRep a val objs ∧
      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
      match bytesOfNatS val with
      | none => Q (1#64, ()) m
      | some bs =>
        if (a &&& 1#64) ≠ 0#64 ∧ (scr = 0#64 ∨ scrLimbs.length = 0) then
          Q (3#64, ()) m
        else
          ((a &&& 1#64) ≠ 0#64 → scr.toNat + 8 < 2 ^ 64) ∧
          ((a &&& 1#64) = 0#64 → a.toNat + 16 + bs.length < 2 ^ 64) ∧
          if ffiCarveOk st workReq then
            ∀ r st' scrLimbs' m',
              (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
              scrLimbs'.length = scrLimbs.length →
              (r = 20#64 → ∃ cnf, parseDimacs bs = some cnf ∧ cnf.Unsat) →
              (r = 10#64 → ∃ cnf, parseDimacs bs = some cnf ∧ ¬ cnf.Unsat ∧
                ∃ α, cnf.Sat α) →
              (∀ mv nc i0,
                0 < fuel.toNat →
                plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
                i0 ≤ bs.length →
                parseHeader bs = some (mv, nc, bs.drop i0) →
                UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (bs.drop i0) nc →
                r = 20#64) →
              (∀ mv nc i0 vals' te',
                te' < fuel.toNat →
                plainFixedBytes mv + nc * 40 + 136 + 8 ≤ ffiCarveWcap workReq →
                i0 ≤ bs.length →
                parseHeader bs = some (mv, nc, bs.drop i0) →
                UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0
                  (bs.drop i0) nc vals' te' →
                (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
                runKissatCheckModel bs (vals'.map UInt8.ofBitVec) mv = true →
                r = 10#64) →
              st'.PreservesMetaExceptEnd st →
              st'.hdr.s_end = st.hdr.s_end →
              st'.rem = st.rem →
              (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
                array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
              Q (r, ()) m'
          else
            ∀ scrLimbs' m',
              scrLimbs'.length = scrLimbs.length →
              (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
                array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
              Q (3#64, ()) m'

public theorem pilotKissatSolveNatSpec_xfree : Spec.XFree pilotKissatSolveNatSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
