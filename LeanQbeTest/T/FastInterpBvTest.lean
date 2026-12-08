/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.FastInterp.BvFiLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Notation
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden

/-!
# FastInterp Bitblast Base-0 Wrapper Test Suite (`FastInterpBvTest`)

Exercises and audits all `sd4a-bv-fi` deliverables (`0` ISA imports, `<= std3` axioms):
1. Lowering, signature, `checkAcyclic`, `fiSupported`, and `compile` checks on `bv_solve_fi`,
   `bvFiWrapMod`, a tiny mock callee, and the full 64-fn `bitblastModule` + `bv_solve_fi`.
2. Live base-0 `interpFn` forwarding, 64-byte alignment, and `FiHdr` fuel-decoding checks against a
   strict mock `bv_solve_bytes` callee.
3. Base-0 regression vs real `bitblastModule` execution: raw `bv_solve_bytes` returns `0` at
   `base = 0` on `BCONST false` (`prog_ptr == 0`), whereas `bv_solve_fi` returns `20` (UNSAT) and
   `10` + `bvTrivialSatMagic` on `BCONST true` (trivial SAT).
4. Pure-Lean `bvFiObs` / `bvFiObsList` checks (trivial SAT vs Kissat SAT vs UNSAT).
5. Single-line `#print axioms` audit (`<= std3`) on every exported substantive theorem in
   `BvFiLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpBvTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full

/-! ## 1. Lowering, Signature & Acyclicity Checks -/

#guard bv_solve_fi.name == "bv_solve_fi"
#guard bv_solve_fi.as == [i64, i64, i64, i64, i64, i64]
#guard bv_solve_fi.rs == [i64]
#guard bvFiWrapMod.checkAcyclic == true
#guard bvFiWrapMod.exits == []

/-! ## 2. Mock Callee Forwarding, Alignment & `FiHdr` Fuel Decoding -/

/-- Strict mock `bv_solve_bytes` checking `progPtr != 0`, `workPtr != 0`, 8- and 64-byte alignment
of `workPtr`, and returning the sum of all 5 inner arguments `(progPtr, progLen, workPtr, workCap,
fuel)`. -/
private def mockBvSolveBytesFn : Fn :=
  tqbe $bv_solve_bytes(%p:l, %pl:l, %w:l, %wc:l, %fuel:l) -> l {
    %zp:b = ceql %p, 0
    jnz %zp, { ret 999 }, {
      %zw:b = ceql %w, 0
      jnz %zw, { ret 998 }, {
        %al8:l = and %w, 7
        %bad8:b = cnel %al8, 0
        jnz %bad8, { ret 997 }, {
          %al64:l = and %w, 63
          %bad64:b = cnel %al64, 0
          jnz %bad64, { ret 996 }, {
            %a:l = add %p, %pl
            %b:l = add %a, %w
            %c:l = add %b, %wc
            %d:l = add %c, %fuel
            ret %d
          }
        }
      }
    }
  }

private def mockBvFiMod : Module :=
  bvFiModOf { fns := [mockBvSolveBytesFn], externs := [], exits := [] }

#guard mockBvFiMod.fiSupported == true
#guard (compile mockBvFiMod).isOk == true

private def runMockBvFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockBvFiMod 64 bv_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short primary input (`len1 < 16`) returns `0` cleanly without dereferencing `p1`.
#guard runMockBvFi [1, 2, 3, 4] [] 256 == some 0#64
-- Output smaller than alignment gap (`po = 19`, `pad = 45`, `n = 44`) returns `0`.
#guard runMockBvFi (bvFiInput1List 777 [1, 2, 3]) [] 44 == some 0#64
-- Exact boundary (`po = 19`, `pad = 45`, `n = 45`): forwards `(16, 3, 64, 0, 777)`.
#guard runMockBvFi (bvFiInput1List 777 [1, 2, 3]) [] 45 ==
  some (BitVec.ofNat 64 (16 + 3 + 64 + 0 + 777))
-- Valid call (`len1 = 21`, `len2 = 5`, `po = 26`, `pad = 38`, `w = 64`, `n = 256`, `cap = 218`).
#guard runMockBvFi (bvFiInput1List 12345 [1, 2, 3, 4, 5] 99) [6, 7, 8, 9, 10] 256 ==
  some (BitVec.ofNat 64 (16 + 5 + 64 + 218 + 12345))

/-! ## 3. Full 64-Fn `bitblastModule` + `bv_solve_fi`: `fiSupported`, `compile` & Base-0 Runs -/

private def mockKissatStubFn : Fn :=
  tqbe $kissat_solve_bytes(%p:l, %pl:l, %w:l, %wc:l, %fuel:l) -> l {
    ret 0
  }

private def bitblastWithStubMod : Module :=
  ({ fns := [mockKissatStubFn], externs := [], exits := [] } : Module).link bitblastModule

private def bitblastWithStubFiMod : Module :=
  bvFiModOf bitblastWithStubMod

#guard bitblastWithStubFiMod.fns.length == 66
#guard bitblastWithStubFiMod.externs.isEmpty
#guard bitblastWithStubFiMod.exits.isEmpty
#guard bitblastWithStubFiMod.fiSupported == true
#guard (compile bitblastWithStubFiMod).isOk == true

/-- Concrete `BVP1` payload encoding `BCONST false` (`52` bytes). -/
private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

/-- Concrete `BVP1` payload encoding `BCONST true` (`52` bytes). -/
private def trivSatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 1, 0, 0]

#guard (BVProg.parse trivUnsatProgBytes).isSome == true
#guard (BVProg.parse trivSatProgBytes).isSome == true

private def bvRawEntryFn : Fn :=
  ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
    LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body⟩

-- Regression: calling raw `bv_solve_bytes` directly at `base = 0` silently returns `0` on
-- `BCONST false` because `prog_ptr == 0` trips the null guard!
#guard
  match interpFn bitblastWithStubMod 5000 bvRawEntryFn
      (0#64, BitVec.ofNat 64 trivUnsatProgBytes.length,
        BitVec.ofNat 64 trivUnsatProgBytes.length, 4096#64, 16#64, ())
      ((trivUnsatProgBytes ++ List.replicate 4096 0).At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false

-- End-to-end live base-0 UNSAT run through `bv_solve_fi` on real `bitblastModule`: returns `20`!
#guard
  let bs1 := bvFiInput1List 16 trivUnsatProgBytes
  match interpFn bitblastWithStubFiMod 5000 bv_solve_fi
      (fiCanonArgs bs1.length 0 4096)
      ((fiInitBytes bs1 [] 4096).At 0#64) with
  | .ok (r, ()) _ => r == 20#64
  | _ => false

-- End-to-end live base-0 trivial-SAT run through `bv_solve_fi`: returns `10` and writes
-- `bvTrivialSatMagic` at `work_base = fiInnerWorkPtr bs1.length 0`.
#guard
  let bs1 := bvFiInput1List 16 trivSatProgBytes
  match interpFn bitblastWithStubFiMod 5000 bv_solve_fi
      (fiCanonArgs bs1.length 0 4096)
      ((fiInitBytes bs1 [] 4096).At 0#64) with
  | .ok (r, ()) m' =>
    r == 10#64 &&
      loadVal m' i64 (fiInnerWorkPtr bs1.length 0) == some bvTrivialSatMagic
  | _ => false

-- Zero fuel in `FiHdr` returns `0` cleanly on real `bitblastModule`.
#guard
  let bs1 := bvFiInput1List 0 trivUnsatProgBytes
  match interpFn bitblastWithStubFiMod 5000 bv_solve_fi
      (fiCanonArgs bs1.length 0 4096)
      ((fiInitBytes bs1 [] 4096).At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false

/-! ## 4. Pure-Lean `bvFiObs` / `bvFiObsList` Checks -/

#guard
  let len1 := 20
  let len2 := 0
  let pad := fiInnerWorkPad len1 len2
  let trivOutList := List.replicate pad 0 ++ fiEncodeU64LE (UInt64.ofBitVec bvTrivialSatMagic)
  let trivOutBA := ByteArray.mk trivOutList.toArray
  let obsTriv := bvFiObs len1 len2 10 trivOutBA
  let obsTrivL := bvFiObsList len1 len2 10#64 trivOutList
  obsTriv.rc == 10 &&
  obsTriv.magic == UInt64.ofBitVec bvTrivialSatMagic &&
  obsTriv.model.size == 0 &&
  obsTrivL == (10#64, bvTrivialSatMagic, []) &&
  (bvFiObs len1 len2 20 trivOutBA).magic == 0 &&
  (bvFiObs len1 len2 20 trivOutBA).model.size == 0

#guard
  let len1 := 20
  let len2 := 0
  let pad := fiInnerWorkPad len1 len2
  let workPtr : UInt64 := fiAlign64 (UInt64.ofNat (len1 + len2))
  let valsOff : Nat := 3500
  let valsPtr : UInt64 := workPtr + UInt64.ofNat valsOff
  let mvBytes := fiEncodeU64LE 2
  let vpBytes := fiEncodeU64LE valsPtr
  let modelBytes : List UInt8 := [1, 0xFF, 0xFF, 1]
  let satOutList : List UInt8 :=
    List.replicate pad 0 ++
    List.replicate 2304 0 ++ mvBytes ++
    List.replicate (2368 - 2312) 0 ++ vpBytes ++
    List.replicate (valsOff - 2376) 0 ++ modelBytes ++
    List.replicate 16 0
  let satOutBA := ByteArray.mk satOutList.toArray
  let obsSat := bvFiObs len1 len2 10 satOutBA
  let obsSatL := bvFiObsList len1 len2 10#64 satOutList
  obsSat.rc == 10 && obsSat.magic == 0 && obsSat.model.toList == modelBytes &&
  obsSatL == (10#64, 0#64, modelBytes)

/-! ## 5. Single-Line Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Examples.FastInterp.bv_solve_fi_sig
#assert_std3 LeanQbe.T.Examples.FastInterp.bv_solve_fi_wf
#assert_std3 LeanQbe.T.Examples.FastInterp.bv_solve_fi_callsOk
#assert_std3 LeanQbe.T.Examples.FastInterp.bvFiWrapMod_checkAcyclic
#assert_std3 LeanQbe.T.Examples.FastInterp.bvFiModOf_externs
#assert_std3 LeanQbe.T.Examples.FastInterp.bvFiModOf_exits
#assert_std3 LeanQbe.T.Examples.FastInterp.bvFiModOf_entry_mem

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_wp,
  ``LeanQbe.T.Examples.FastInterp.bvFiModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.bvFiEnvOf_noExit,
  ``LeanQbe.T.Examples.FastInterp.bvPlanFiModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.bvUninlFiModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.kbPlanFiMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.kbFiMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.kbPlanFiEnv_noExit,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_wp_of,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_detOutcome_of,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_wp_pkg,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_detOutcome_pkg,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_wp,
  ``LeanQbe.T.Examples.FastInterp.bv_solve_fi_base0_detOutcome]
end LeanQbeTest.T.FastInterpBvTest
