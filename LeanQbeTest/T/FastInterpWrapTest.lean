/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.Frame
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.FastInterp.KissatFiLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Notation
meta import LeanQbe.T.CopyWiden

/-!
# FastInterp Base-0 Adapter Kit & Kissat Wrapper Test Suite (`FastInterpWrapTest`)

Exercises and audits all `sd1-fi-wrap-kit` deliverables (`0` ISA imports, `<= std3` axioms):
1. `#guard` tests on `FiHdr` encode/decode (`List UInt8` & `ByteArray`), `mkFiInput1`, `payload`.
2. `#guard` tests on `fiAlign64`, `fiAlign64Bv`, `fiAlign64Nat`, `fiAlign64PadNat`, `fiZerosBA`,
   and tiered `FiOutlenPolicy` helpers.
3. `#guard` tests on `kissat_solve_fi` lowering, signature, `checkAcyclic`, `kissatFiObs` /
   `kissatFiExtractModelBA`, `kissatFiRecheckModel`, and live base-0 `interpFn` runs against a
   mock `kissat_solve_bytes` callee (verifying early returns and exact forwarded inner args).
4. `#print axioms` audit (`<= std3`) on every exported theorem in `Det.Frame`, `KitLemmas`, and
   `KissatFiLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpWrapTest

open LeanQbe.T
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. `FiHdr` Encode/Decode & `mkFiInput1` Tests -/

#guard fiEncodeU64LE 0 == [0, 0, 0, 0, 0, 0, 0, 0]
#guard fiEncodeU64LE 0x0102030405060708 == [8, 7, 6, 5, 4, 3, 2, 1]
#guard fiDecodeU64LE (fiEncodeU64LE 0x0123456789ABCDEF) 0 == 0x0123456789ABCDEF
#guard fiDecodeU64LE (fiEncodeU64LE 0xFFFFFFFFFFFFFFFF) 0 == 0xFFFFFFFFFFFFFFFF

#guard FiHdr.decode? [1, 2, 3] == none
#guard FiHdr.decode? (List.replicate 15 0) == none
#guard FiHdr.decodeBA? (ByteArray.mk #[1, 2, 3]) == none

#guard
  let h : FiHdr := ⟨100000, 42⟩
  let xs : List UInt8 := [112, 32, 99, 110, 102]
  let bs := mkFiInput1List h.p0 h.p1 xs
  bs.length == 21 && FiHdr.decode? bs == some h && FiHdr.payload bs == xs

#guard
  let h : FiHdr := ⟨0xFEDCBA9876543210, 0x0123456789ABCDEF⟩
  let body := ByteArray.mk #[10, 20, 30, 40]
  let ba := mkFiInput1 h.p0 h.p1 body
  ba.size == 20 && FiHdr.decodeBA? ba == some h && FiHdr.payloadBA ba == body

/-! ## 2. `fiAlign64`, `fiZerosBA`, & Tiered `outlen` Helpers -/

#guard fiAlign64 0 == 0
#guard fiAlign64 1 == 64
#guard fiAlign64 16 == 64
#guard fiAlign64 63 == 64
#guard fiAlign64 64 == 64
#guard fiAlign64 65 == 128
#guard fiAlign64 127 == 128
#guard fiAlign64 128 == 128

#guard [0, 1, 16, 63, 64, 65, 127, 128, 1000].all fun n =>
  (fiAlign64 (UInt64.ofNat n)).toNat == fiAlign64Nat n &&
  (fiAlign64Bv (BitVec.ofNat 64 n)).toNat == fiAlign64Nat n &&
  fiAlign64Nat n == n + fiAlign64PadNat n &&
  fiAlign64Nat n % 64 == 0 &&
  fiAlign64PadNat n < 64

#guard (fiZerosBA 0).size == 0
#guard (fiZerosBA 1).toList == [0]
#guard (fiZerosBA 17).toList == List.replicate 17 0
#guard (fiZerosBA 64).toList == List.replicate 64 0
#guard (fiZerosBA 1025).toList == List.replicate 1025 0

#guard fiKissatOutlenPolicy.sizeFor 100 == 1 * 1024 * 1024
#guard fiKissatOutlenPolicy.sizeAtTier 100 0 == 1 * 1024 * 1024
#guard fiKissatOutlenPolicy.sizeAtTier 100 1 == 8 * 1024 * 1024
#guard fiKissatOutlenPolicy.sizeAtTier 100 2 == 64 * 1024 * 1024
#guard fiKissatOutlenPolicy.sizeAtTier 100 3 == 256 * 1024 * 1024
#guard fiTierOutlen fiKissatOutlenTiers 0 0 == 1 * 1024 * 1024
#guard fiTierOutlen fiKissatOutlenTiers 1 0 == 16 * 1024 * 1024
#guard fiTierOutlen fiKissatOutlenTiers 2 0 == 256 * 1024 * 1024
#guard fiTierOutlen fiKissatOutlenTiers 9 999 == 999

/-! ## 3. `kissat_solve_fi` Lowering, `obs`/Model Extraction, & Base-0 Execution -/

#guard kissat_solve_fi.name == "kissat_solve_fi"
#guard kissat_solve_fi.as == [i64, i64, i64, i64, i64, i64]
#guard kissat_solve_fi.rs == [i64]
#guard kissatFiWrapMod.checkAcyclic == true
#guard kissatFiWrapMod.exits == []

/-- Mock `kissat_solve_bytes` returning a bit-packed checksum of its 5 inner arguments
`(inPtr, inLen, workPtr, workCap, fuel)` to verify exact forwarding at base 0. -/
private def mockKissatSolveBytesFn : Fn :=
  tqbe $kissat_solve_bytes(%inPtr:l, %inLen:l, %workPtr:l, %workCap:l, %fuel:l) -> l {
    %a:l = add %inPtr, %inLen
    %b:l = add %a, %workPtr
    %c:l = add %b, %workCap
    %d:l = add %c, %fuel
    ret %d
  }

private def mockKissatMod : Module :=
  { fns := [mockKissatSolveBytesFn], externs := [], exits := [] }

private def mockLinkedMod : Module :=
  kissatFiModOfMod mockKissatMod

private def runMockFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockLinkedMod 64 kissat_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short primary input (`len1 < 16`) returns `0` cleanly without reading memory.
#guard runMockFi [1, 2, 3, 4] [] 128 == some 0#64
-- Output buffer smaller than alignment gap (`po = 19`, `pad = 45`, `n = 44`) returns `0`.
#guard runMockFi (mkFiInput1List 777 0 [1, 2, 3]) [] 44 == some 0#64
-- Exact boundary (`po = 19`, `pad = 45`, `n = 45`): forwards `(16, 3, 64, 0, 777)`.
#guard runMockFi (mkFiInput1List 777 0 [1, 2, 3]) [] 45 ==
  some (BitVec.ofNat 64 (16 + 3 + 64 + 0 + 777))
-- Valid call (`len1 = 21`, `len2 = 5`, `po = 26`, `pad = 38`, `w = 64`, `n = 200`, `cap = 162`).
#guard runMockFi (mkFiInput1List 12345 99 [1, 2, 3, 4, 5]) [6, 7, 8, 9, 10] 200 ==
  some (BitVec.ofNat 64 (16 + 5 + 64 + 162 + 12345))

-- Pure-Lean SAT model re-checker on `"p cnf 2 2\n1 -2 0\n2 0\n"`.
#guard
  let cnfBs := "p cnf 2 2\n1 -2 0\n2 0\n".toUTF8.toList
  -- x1 = true (1), x2 = true (1): satisfies (x1 ∨ ¬x2) and (x2).
  let goodModel : List UInt8 := [1, 0xFF, 1, 0xFF]
  -- x1 = false (0xFF), x2 = true (1): falsifies (x1 ∨ ¬x2).
  let badModel : List UInt8 := [0xFF, 1, 1, 0xFF]
  kissatFiRecheckModel cnfBs goodModel == true &&
  kissatFiRecheckModel cnfBs badModel == false &&
  kissatFiRecheckModel fullNvUnsatBytes goodModel == false

-- Direct `ByteArray` model extraction (`kissatFiObs`) matches `kissatFiObsList`.
#guard
  let len1 := 20
  let len2 := 0
  let pad := fiInnerWorkPad len1 len2 -- 44
  let workPtr : UInt64 := fiAlign64 (UInt64.ofNat (len1 + len2)) -- 64
  let valsOff : Nat := 3500
  let valsPtr : UInt64 := workPtr + UInt64.ofNat valsOff
  let mvBytes := fiEncodeU64LE 2
  let vpBytes := fiEncodeU64LE valsPtr
  let modelBytes : List UInt8 := [1, 0xFF, 0xFF, 1]
  let outList : List UInt8 :=
    List.replicate pad 0 ++
    List.replicate 2304 0 ++ mvBytes ++
    List.replicate (2368 - 2312) 0 ++ vpBytes ++
    List.replicate (valsOff - 2376) 0 ++ modelBytes ++
    List.replicate 16 0
  let outBA := ByteArray.mk outList.toArray
  let obsBA := kissatFiObs len1 len2 10 outBA
  let obsList := kissatFiObsList len1 len2 10#64 outList
  obsBA.rc == 10 && obsBA.model.toList == modelBytes &&
  obsList == (10#64, modelBytes) &&
  (kissatFiObs len1 len2 20 outBA).model.size == 0

/-! ## 4. Parametric Instantiation & `wrap5Fuel` / `wrap6` Combinator Smoke Checks -/

theorem check_pkg_smoke (P : KissatDualPkg) [ModuleNoStackAlloc P.toKissatUnsatPkg.mod]
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (kissatFiModOfDual P) kissat_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    KissatFiBase0DualPost bs1 bs2 n out.1.1 out.2 :=
  (kissat_solve_fi_base0_dual_detOutcome P hEntry hExt hEx hFresh bs1 bs2 n hfit).1

-- `fiWrap5FuelFn` & `fiWrap6Fn` direct base-0 execution without C0 macro boilerplate:
private def mockSum6Fn : Fn :=
  tqbe $mock_sum6(%a0:l, %a1:l, %a2:l, %a3:l, %w:l, %cap:l) -> l {
    %s1:l = add %a0, %a1
    %s2:l = add %a2, %a3
    %s3:l = add %w, %cap
    %s12:l = add %s1, %s2
    %tot:l = add %s12, %s3
    ret %tot
  }

private def mockWrap6Mod : Module :=
  linkEntry { fns := [mockSum6Fn], externs := [], exits := [] }
    (fiWrap6Fn "mock_wrap6_fi" "mock_sum6") (fiWrap6Extern "mock_sum6")

#guard
  let bs1 := mkFiInput1List 0 0 [1, 2, 3, 4, 5] -- len1 = 21
  let bs2 : List UInt8 := [6, 7, 8, 9] -- len2 = 4, p2 = 21, po = 25, w = 64, pad = 39
  match interpFn mockWrap6Mod 64 (fiWrap6Fn "mock_wrap6_fi" "mock_sum6")
      (fiCanonArgs bs1.length bs2.length 100) ((fiInitBytes bs1 bs2 100).At 0#64) with
  | .ok (r, ()) _ => r == BitVec.ofNat 64 (16 + 5 + 21 + 4 + 64 + 61)
  | _ => false

example := @wrap5Fuel_spec6At_of_wp
example := @wrap6_spec6At_of_wp
example := @fiInnerPlacement_twoBuf64_ok
example := @DetPlacementOk.stateless_ok
example := @DetPlacementOk.oneBuf_iff
example := @DetPlacementOk.twoBuf_iff

/-! ## 5. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.interpFlat_frame
#assert_std3 LeanQbe.T.interpFlat_frame_sep
#assert_std3 LeanQbe.T.interpFn_frame
#assert_std3 LeanQbe.T.interpFn_frame_sep
#assert_std3 LeanQbe.T.detOutcome_frame
#assert_std3 LeanQbe.T.detOutcome_frame_sep
#assert_std3 LeanQbe.T.detOutcome_frame_of_wp
#assert_std3 LeanQbe.T.detOutcome_frame_of_env
#assert_std3 LeanQbe.T.interpFlat_mono_mod
#assert_std3 LeanQbe.T.interpFn_mono_mod
#assert_std3 LeanQbe.T.detOutcome_mono_mod

#assert_std3 LeanQbe.T.Examples.FastInterp.FiHdr.decode?_encode
#assert_std3 LeanQbe.T.Examples.FastInterp.loadVal_fiHdr_p0
#assert_std3 LeanQbe.T.Examples.FastInterp.loadVal_fiHdr_p1
#assert_std3 LeanQbe.T.Examples.FastInterp.fiAlign64Bv_no_wrap_of_sub_le
#assert_std3 LeanQbe.T.Examples.FastInterp.fiAlign64Bv_sub_le_iff
#assert_std3 LeanQbe.T.Examples.FastInterp.bytes_zero_hdr_split
#assert_std3 LeanQbe.T.Examples.FastInterp.bytes_zero_split16
#assert_std3 LeanQbe.T.Examples.FastInterp.region_align64_split
#assert_std3 LeanQbe.T.Examples.FastInterp.bytes_zeros_align64_split
#assert_std3 LeanQbe.T.Examples.FastInterp.fiInitMem_split
#assert_std3 LeanQbe.T.Examples.FastInterp.fiInitMem_to_regions
#assert_std3 LeanQbe.T.Examples.FastInterp.moduleOk_linkEntry
#assert_std3 LeanQbe.T.Examples.FastInterp.fiInnerPlacement_twoBuf64_ok
#assert_std3 LeanQbe.T.Examples.FastInterp.fiInnerPlacement_detBuffersOk
#assert_std3 LeanQbe.T.Examples.FastInterp.fiInnerPlacement_disjoint
#assert_std3 LeanQbe.T.Examples.FastInterp.wrap5Fuel_spec6At_of_wp
#assert_std3 LeanQbe.T.Examples.FastInterp.wrap6_spec6At_of_wp

#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_wf
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_callsOk
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiWrapMod_checkAcyclic
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_wp
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_dual_wp
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiModOf_moduleOk
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiModOfDual_moduleOk
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiEnvOf_noExit
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiDualEnvOf_noExit
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_base0_wp
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_base0_dual_wp
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_base0_detOutcome
#assert_std3 LeanQbe.T.Examples.FastInterp.kissat_solve_fi_base0_dual_detOutcome
#assert_std3 LeanQbe.T.Examples.FastInterp.kissatFiRecheckModel_sound

end LeanQbeTest.T.FastInterpWrapTest
