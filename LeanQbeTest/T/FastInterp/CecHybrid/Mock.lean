/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.CecHybridFi
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.CecHybridFi
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Notation

/-!
# FastInterp CEC v2 Hybrid Mock Callee & Sizing Tests (`CecHybrid.Mock`)

Sharded from `FastInterpCecHybridTest` (Sections 1 & 2): lowering, signature, `checkAcyclic`,
sizing helpers, and strict mock `cec_check_bytes_hybrid` forwarding/alignment/bounds checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.CecHybrid.Mock

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Lowering, Signature, Acyclicity & Sizing Checks -/

#guard cec_hyb_check_fi.name == "cec_hyb_check_fi"
#guard cec_hyb_check_fi.as == [i64, i64, i64, i64, i64, i64]
#guard cec_hyb_check_fi.rs == [i64]
#guard cecHybFiWrapMod.checkAcyclic == true
#guard cecHybFiWrapMod.exits == []
#guard cecHybFiDefaultWasmFuel == 2000000000
#guard cecHybFiOutlen cecHybFiTier0WmemCap cecHybFiTier0WorkCap cecHybFiTier0ArWorkCap == 0x400100
#guard cecHybFiOutlen cecHybFiTier1WmemCap cecHybFiTier1WorkCap cecHybFiTier1ArWorkCap ==
  0x6000100
#guard cecHybFiOutlenPolicy.sizeFor 100 == 0x420000
#guard cecHybFiOutlenPolicy.sizeAtTier 100 1 == 0x2100000
#guard cecHybFiOutlenPolicy.sizeAtTier 100 2 == 0x6000000

/-! ## 2. Strict Mock Callee: `CecHybDesc` / `WasmVmCtx`, Alignment, Bounds & `FiHdr` -/

/-- Strict mock `cec_check_bytes_hybrid` verifying:
- `probPtr != 0`, `vmCtx != 0`, `hdPtr != 0`
- `(hdPtr & 63) == 0`, `(vmCtx & 63) == 0`, `vmCtx == hdPtr + 64`
- `CecHybDesc` at `hdPtr + {0,8,16,24,32,40}` and `WasmVmCtx` at `vmCtx + {0,8,16}`:
  - `reserved == 0`, `memBase == hdPtr + 128`
  - `(workPtr & 63) == 0`, `(arWorkPtr & 63) == 0`
  - `memCap != 0`, `(memCap & 63) == 0`, `memLen <= memCap`, `(memLen & 65535) == 0`
  - `workCap != 0`, `(workCap & 63) == 0`, `arWorkCap != 0`
  - exact contiguity `memBase + memCap == workPtr` and `workPtr + workCap == arWorkPtr`
and returning a weighted checksum distinguishing all forwarded args and descriptor fields. -/
private def mockCecHybFn : Fn :=
  tqbe $cec_check_bytes_hybrid(%p:l, %pl:l, %h:l, %hl:l, %vm:l, %hd:l) -> l {
    %zp:b = ceql %p, 0
    jnz %zp, { ret 999 }, {
      %zvm:b = ceql %vm, 0
      jnz %zvm, { ret 998 }, {
        %zhd:b = ceql %hd, 0
        jnz %zhd, { ret 997 }, {
          %ahd:l = and %hd, 63
          %badhd:b = cnel %ahd, 0
          jnz %badhd, { ret 996 }, {
            %expvm:l = add %hd, 64
            %badvm:b = cnel %vm, %expvm
            jnz %badvm, { ret 995 }, {
              %wp:l = load %hd
              %a8:l = add %hd, 8
              %wc:l = load %a8
              %a16:l = add %hd, 16
              %awp:l = load %a16
              %a24:l = add %hd, 24
              %awc:l = load %a24
              %a32:l = add %hd, 32
              %wf:l = load %a32
              %a40:l = add %hd, 40
              %resv:l = load %a40
              %mb:l = load %vm
              %v8:l = add %vm, 8
              %ml:l = load %v8
              %v16:l = add %vm, 16
              %mc:l = load %v16
              %badres:b = cnel %resv, 0
              jnz %badres, { ret 994 }, {
                %expmb:l = add %hd, 128
                %badmb:b = cnel %mb, %expmb
                jnz %badmb, { ret 993 }, {
                  %zmc:b = ceql %mc, 0
                  jnz %zmc, { ret 992 }, {
                    %amc:l = and %mc, 63
                    %badamc:b = cnel %amc, 0
                    jnz %badamc, { ret 991 }, {
                      %badml1:b = cugtl %ml, %mc
                      jnz %badml1, { ret 990 }, {
                        %aml:l = and %ml, 65535
                        %badml2:b = cnel %aml, 0
                        jnz %badml2, { ret 989 }, {
                          %zwc:b = ceql %wc, 0
                          jnz %zwc, { ret 988 }, {
                            %awc63:l = and %wc, 63
                            %badwc:b = cnel %awc63, 0
                            jnz %badwc, { ret 987 }, {
                              %zawc:b = ceql %awc, 0
                              jnz %zawc, { ret 986 }, {
                                %expwp:l = add %mb, %mc
                                %badwp:b = cnel %wp, %expwp
                                jnz %badwp, { ret 985 }, {
                                  %expawp:l = add %wp, %wc
                                  %badawp:b = cnel %awp, %expawp
                                  jnz %badawp, { ret 984 }, {
                                    %t1:l = mul %pl, 2
                                    %s1:l = add %p, %t1
                                    %t2:l = mul %h, 3
                                    %s2:l = add %s1, %t2
                                    %t3:l = mul %hl, 5
                                    %s3:l = add %s2, %t3
                                    %t4:l = mul %hd, 7
                                    %s4:l = add %s3, %t4
                                    %t5:l = mul %mc, 11
                                    %s5:l = add %s4, %t5
                                    %t6:l = mul %ml, 13
                                    %s6:l = add %s5, %t6
                                    %t7:l = mul %wc, 17
                                    %s7:l = add %s6, %t7
                                    %t8:l = mul %awc, 19
                                    %s8:l = add %s7, %t8
                                    %t9:l = mul %wf, 23
                                    %s9:l = add %s8, %t9
                                    ret %s9
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

private def mockChecksum (p pl h hl hd mc ml wc awc wf : Nat) : BitVec 64 :=
  BitVec.ofNat 64
    (p + 2 * pl + 3 * h + 5 * hl + 7 * hd + 11 * mc + 13 * ml + 17 * wc + 19 * awc + 23 * wf)

private def mockCecHybFiMod : Module :=
  cecHybFiModOf { fns := [mockCecHybFn], externs := [], exits := [] }

#guard mockCecHybFiMod.fiSupported == true
#guard (compile mockCecHybFiMod).isOk == true

private def runMockCecHybFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockCecHybFiMod 256 cec_hyb_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short primary input (`len1 < 16`) returns `0` cleanly without dereferencing `p1`.
#guard runMockCecHybFi [1, 2, 3, 4] [] 512 == some 0#64
-- Output smaller than alignment gap (`po = 19`, `pad = 45`, `n = 44`) returns `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3]) [] 44 == some 0#64
-- Aligned `avail = 192 < 256` returns `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3]) [] (45 + 192) == some 0#64
-- Aligned `avail = 256` (`rem = 128`, auto `wmem = 64`, `host_rem = 64`, `work_cap = 0`) -> `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3]) [] (45 + 256) == some 0#64
-- Aligned `avail = 320` (`rem = 192`, auto `wmem = 64`, `host_rem = 128`, `work = 64`, `ar = 64`).
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3]) [] (45 + 320) ==
  some (mockChecksum 16 3 19 0 64 64 0 64 64 2000000000)
-- Aligned `avail = 512` (`rem = 384`, auto `wmem = 192`, `host_rem = 192`, `work = 64`, `ar = 128`)
-- with non-empty `bs2` (`po = 21 + 2 = 23`, `pad = 41`).
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3, 4, 5]) [6, 7] (41 + 512) ==
  some (mockChecksum 16 5 21 2 64 192 0 64 128 2000000000)
-- Explicit aligned `FiHdr.p0 = 128`, explicit `FiHdr.p1 = 1234567` on `avail = 512`:
-- `wmem = 128`, `host_rem = 256`, `work = 128`, `ar = 128`, `wasm_fuel = 1234567`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3] 128 1234567) [] (45 + 512) ==
  some (mockChecksum 16 3 19 0 64 128 0 128 128 1234567)
-- Explicit unaligned `FiHdr.p0 = 150`, `p1 = 42` masks `p0` to `128`, keeping 64-byte alignment.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3] 150 42) [] (45 + 512) ==
  some (mockChecksum 16 3 19 0 64 128 0 128 128 42)
-- Explicit `FiHdr.p0 = 63` masks down to `0` -> returns `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3] 63) [] (45 + 512) == some 0#64
-- Explicit `FiHdr.p0 = 384` (`>= rem`) -> returns `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3] 384) [] (45 + 512) == some 0#64
-- Explicit `FiHdr.p0 = 320` (`host_rem = 64`, `work_cap = 0`) -> returns `0`.
#guard runMockCecHybFi (cecHybFiInput1List [1, 2, 3] 320) [] (45 + 512) == some 0#64
-- Large page-aligned `FiHdr.p0 = 0x20000` (128 KiB) verifies non-zero `mem_len = 0x20000`!
#guard
  let fm := FlatModule.ofModule mockCecHybFiMod
  let bs1 := cecHybFiInput1 (ByteArray.mk #[1, 2, 3]) 0x20000 777
  let outlen := 45 + 0x40080
  let mem := initMemRaw bs1 ByteArray.empty outlen
  let arena : ArenaMem := ⟨#[⟨0, mem⟩]⟩
  let args := fiCanonArgs bs1.size 0 outlen
  match lookupFnFast fm "cec_hyb_check_fi" [i64, i64, i64, i64, i64, i64] [i64] with
  | some body =>
    match interpFlatFast fm 256 [] (pushTupArray args #[]) body arena with
    | .ok (r, ()) _ => r == mockChecksum 16 3 19 0 64 0x20000 0x20000 0x10000 0x10000 777
    | _ => false
  | none => false
-- Non-canonical null `po = 0` (`w = 0`) and wrap-around `po = 2^64 - 32` (`w = 0`) return `0`.
#guard
  let bs1 := cecHybFiInput1List [1, 2, 3] 64
  match interpFn mockCecHybFiMod 64 cec_hyb_check_fi
      (0#64, BitVec.ofNat 64 bs1.length, 19#64, 0#64, 0#64, 512#64, ())
      (bs1.At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false
#guard
  let bs1 := cecHybFiInput1List [1, 2, 3] 64
  match interpFn mockCecHybFiMod 64 cec_hyb_check_fi
      (0#64, BitVec.ofNat 64 bs1.length, 19#64, 0#64, 0xFFFFFFFFFFFFFFE0#64, 16#64, ())
      (bs1.At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false

end LeanQbeTest.T.FastInterp.CecHybrid.Mock
