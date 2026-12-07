/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.BvAriscaFi
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.BvAriscaFi
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Notation

/-!
# FastInterp Bitblast+Arisca Mock Callee & Sizing Tests (`BvArisca.Mock`)

Sharded from `FastInterpBvAriscaTest` (Sections 1 & 2): lowering, signature, `checkAcyclic`,
sizing helpers, and strict mock `bv_solve_bytes_arisca_native` forwarding/alignment checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.BvArisca.Mock

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Lowering, Signature, Acyclicity & Sizing Checks -/

#guard bv_arisca_solve_fi.name == "bv_arisca_solve_fi"
#guard bv_arisca_solve_fi.as == [i64, i64, i64, i64, i64, i64]
#guard bv_arisca_solve_fi.rs == [i64]
#guard bvAriscaFiWrapMod.checkAcyclic == true
#guard bvAriscaFiWrapMod.exits == []
#guard bvAriscaFiOutlen bvAriscaFiTier0WmemCap bvAriscaFiTier0WorkCap == 0x210040
#guard bvAriscaFiOutlen bvAriscaFiTier1WmemCap bvAriscaFiTier1WorkCap == 0x5000040
#guard bvAriscaFiOutlenPolicy.sizeFor 100 == 0x220000
#guard bvAriscaFiOutlenPolicy.sizeAtTier 100 1 == 0x1100000
#guard bvAriscaFiOutlenPolicy.sizeAtTier 100 2 == 0x5000000

/-! ## 2. Strict Mock Callee: Forwarding, Bounds, Alignment & `FiHdr.p0` Carving -/

/-- Strict mock `bv_solve_bytes_arisca_native` checking:
- `progPtr != 0`, `wmemPtr != 0`, `workPtr != 0`
- `(wmemPtr & 63) == 0` and `(workPtr & 63) == 0`
- `wmemCap != 0`, `workCap != 0`, and exact contiguity `wmemPtr + wmemCap == workPtr`
and returning a weighted checksum distinguishing all 6 inner arguments. -/
private def mockBvAriscaNativeFn : Fn :=
  tqbe $bv_solve_bytes_arisca_native(%p:l, %pl:l, %wm:l, %wmc:l, %wk:l, %wkc:l) -> l {
    %zp:b = ceql %p, 0
    jnz %zp, { ret 999 }, {
      %zwm:b = ceql %wm, 0
      jnz %zwm, { ret 998 }, {
        %zwk:b = ceql %wk, 0
        jnz %zwk, { ret 997 }, {
          %awm:l = and %wm, 63
          %badwm:b = cnel %awm, 0
          jnz %badwm, { ret 996 }, {
            %awk:l = and %wk, 63
            %badwk:b = cnel %awk, 0
            jnz %badwk, { ret 995 }, {
              %endwm:l = add %wm, %wmc
              %badcat:b = cnel %endwm, %wk
              jnz %badcat, { ret 994 }, {
                %zwmc:b = ceql %wmc, 0
                jnz %zwmc, { ret 993 }, {
                  %zwkc:b = ceql %wkc, 0
                  jnz %zwkc, { ret 992 }, {
                    %t1:l = mul %pl, 2
                    %s1:l = add %p, %t1
                    %t2:l = mul %wm, 3
                    %s2:l = add %s1, %t2
                    %t3:l = mul %wmc, 5
                    %s3:l = add %s2, %t3
                    %t4:l = mul %wk, 7
                    %s4:l = add %s3, %t4
                    %t5:l = mul %wkc, 11
                    %s5:l = add %s4, %t5
                    ret %s5
                  }
                }
              }
            }
          }
        }
      }
    }
  }

private def mockChecksum (p pl wm wmc wk wkc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (p + 2 * pl + 3 * wm + 5 * wmc + 7 * wk + 11 * wkc)

private def mockBvAriscaFiMod : Module :=
  bvAriscaFiModOf { fns := [mockBvAriscaNativeFn], externs := [], exits := [] }

#guard mockBvAriscaFiMod.fiSupported == true
#guard (compile mockBvAriscaFiMod).isOk == true

private def runMockBvAriscaFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockBvAriscaFiMod 128 bv_arisca_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short primary input (`len1 < 16`) returns `0` cleanly without dereferencing `p1`.
#guard runMockBvAriscaFi [1, 2, 3, 4] [] 512 == some 0#64
-- Output smaller than alignment gap (`po = 19`, `pad = 45`, `n = 44`) returns `0`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3]) [] 44 == some 0#64
-- Aligned `avail = 64` with auto-carve (`p0 = 0`): `(64 - 16) & ~63 = 0` -> returns `0`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3]) [] (45 + 64) == some 0#64
-- Aligned `avail = 128` with auto-carve (`p0 = 0`): `wmc = 64`, `wkc = 64`, `wm = 64`, `wk = 128`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3]) [] (45 + 128) ==
  some (mockChecksum 16 3 64 64 128 64)
-- Aligned `avail = 256` with auto-carve (`p0 = 0`): `wmc = 192`, `wkc = 64`, `wm = 64`, `wk = 256`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3, 4, 5]) [6, 7] (41 + 256) ==
  some (mockChecksum 16 5 64 192 256 64)
-- Explicit 64-aligned `FiHdr.p0 = 128` on `avail = 256`: `wmc = 128`, `wkc = 128`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3] 128) [] (45 + 256) ==
  some (mockChecksum 16 3 64 128 192 128)
-- Explicit unaligned `FiHdr.p0 = 150` masks down to `128`, keeping `work_ptr` 64-byte aligned.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3] 150) [] (45 + 256) ==
  some (mockChecksum 16 3 64 128 192 128)
-- Explicit `FiHdr.p0 = 63` masks down to `0` -> returns `0`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3] 63) [] (45 + 256) == some 0#64
-- Explicit `FiHdr.p0 = 256` (`>= avail`) leaves zero workspace -> returns `0`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3] 256) [] (45 + 256) == some 0#64
-- Explicit `FiHdr.p0 = 1024` (`> avail`) -> returns `0`.
#guard runMockBvAriscaFi (bvAriscaFiInput1List [1, 2, 3] 1024) [] (45 + 256) == some 0#64
-- Non-canonical null `po = 0` (`w = 0`) and wrap-around `po = 2^64 - 32` (`w = 0`) return `0`.
#guard
  let bs1 := bvAriscaFiInput1List [1, 2, 3] 64
  match interpFn mockBvAriscaFiMod 64 bv_arisca_solve_fi
      (0#64, BitVec.ofNat 64 bs1.length, 19#64, 0#64, 0#64, 256#64, ())
      (bs1.At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false
#guard
  let bs1 := bvAriscaFiInput1List [1, 2, 3] 64
  match interpFn mockBvAriscaFiMod 64 bv_arisca_solve_fi
      (0#64, BitVec.ofNat 64 bs1.length, 19#64, 0#64, 0xFFFFFFFFFFFFFFE0#64, 16#64, ())
      (bs1.At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false

end LeanQbeTest.T.FastInterp.BvArisca.Mock
