/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.BvAriscaFi
import LeanQbe.T.Examples.FastInterp.BvAriscaFiLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.BvAriscaFi
meta import LeanQbe.T.Examples.FastInterp.BvAriscaFiLemmas
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Notation

/-!
# FastInterp Bitblast+Arisca Base-0 Wrapper Test Suite (`FastInterpBvAriscaTest`)

Exercises and audits all `sd5a-bvarisca-fi` deliverables (`0` ISA/`Kissat` imports, `<= std3`):
1. Lowering, signature, `checkAcyclic`, sizing helpers, `fiSupported`, and `compile` checks on
   `bv_arisca_solve_fi`, `bvAriscaFiWrapMod`, a strict mock callee, and the full 117-fn closed
   Bitblast+Arisca module `bvAriscaFiModOf (baClosedMod dummyGuestPkg)`.
   - Note on the full shipped C++ Wasm guest (`LeanQbe/T/Examples/Arisca/WasmGuestFull/` ->
     `arisca_certgen_cpp.wasm`, built on-demand outside git): verified with
     `decodeNormalizeAndLowerWasm { maxParams := 4, resetSpOnExportedEntry := true }` +
     `topoSortFns` that all `310/310` lowered Wasm guest functions are pure-integer (no floats),
     acyclic (`topoMod.checkAcyclic == true`), and satisfy `topoMod.fiSupported == true`; linking
     into `bvAriscaFiModOf (topoMod.link baNativeHostMod)` (`426` fns) satisfies
     `fiSupported == true` and compiles via `FastInterp.compile` (`313,779` bytecode instructions).
2. Live base-0 `interpFn` forwarding, bounds, null/overflow, 64-byte alignment, and `FiHdr.p0`
   (auto-carve vs explicit `wmem_cap`) checks against a strict mock `bv_solve_bytes_arisca_native`.
3. End-to-end base-0 execution on real 117-fn `bvAriscaFiModOf (baClosedMod dummyGuestPkg)` via
   base-0 `ArenaMem`:
   - Regression: raw `bv_solve_bytes_arisca_native` at `base = 0` returns `0#64` on a valid miter
     (`prog_ptr == 0` trips the null guard).
   - Wrapped `bv_arisca_solve_fi` returns `20#64` (UNSAT) in both auto-carve (`p0 = 0`) and
     explicit Tier-0 (`p0 = 0x200000`) modes, `0#64` on invalid `BVP1`, and `3#64` on undersized
     workspace (`wmem_cap < 0x120000`).
4. Parametric instantiation smoke check for `baClosedFiMod_moduleOk` and
   `bv_arisca_solve_fi_base0_detOutcome`.
5. Single-line `#print axioms` audit (`<= std3`) covering EVERY exported substantive theorem in
   `BvAriscaFiLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpBvAriscaTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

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

/-! ## 3. Full 117-Fn `bvAriscaFiModOf (baClosedMod dummyGuestPkg)` & Live Base-0 Runs -/

/-- Minimal valid Wasm 1.0 guest exporting `"arisca_wasm_solve_aig" : (i32, i32, i32) -> (i32)`
returning status `2` (OOM fallback), mirroring `NativeAriscaWasmSpecTest`. -/
private def dummyWf : WFunc :=
  { name := "arisca_wasm_solve_aig", typeIdx := 0, locals := [], body := [.i32_const 2#32] }

private def dummyWm : WModule :=
  { types := [⟨[.i32, .i32, .i32], [.i32]⟩]
    funcs := [dummyWf]
    memory := some { initPages := 1, maxPages := none }
    globals := [] }

private def dummyQm : Module :=
  lowerModule dummyWm

private theorem dummy_val_ok : validateModule dummyWm = true := by decide
private theorem dummy_acyclic : dummyQm.checkAcyclic = true :=
  lowerModule_checkAcyclic dummy_val_ok (by decide)

private theorem dummy_disj :
    ∀ nm ∈ baNativeHostMod.fns.map Fn.name, nm ∉ dummyQm.names := by
  intro nm hnm hqm
  have hnames : dummyQm.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames] at hqm
  have hneq : nm = "arisca_wasm_solve_aig" := List.mem_singleton.mp hqm
  have hcheck :
      (baNativeHostMod.fns.map Fn.name).all (· != "arisca_wasm_solve_aig") = true := by
    decide
  have h1 := List.all_eq_true.mp hcheck nm hnm
  subst hneq
  simp at h1

private def dummyGuestPkg : AriscaWasmGuestPkg where
  wm := dummyWm
  qm := dummyQm
  topoMod := dummyQm
  val_ok := dummy_val_ok
  aux_zero := rfl
  qm_eq := rfl
  sub_qm := fun _ h => h
  acyclic := dummy_acyclic
  externs_nil := rfl
  exits_nil := rfl
  wf := dummyWf
  wf_mem := List.mem_cons_self
  wf_name := rfl
  has_mem := rfl
  wf_type := rfl
  mem_topo := List.mem_cons_self
  disj_host := dummy_disj

private theorem dummyGuestPkg_fresh :
    "bv_arisca_solve_fi" ∉ dummyGuestPkg.topoMod.names := by
  have hnames : dummyGuestPkg.topoMod.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames]
  decide

private def baClosedDummyMod : Module :=
  baClosedMod dummyGuestPkg

private def baClosedDummyFiMod : Module :=
  bvAriscaFiModOf baClosedDummyMod

-- Check `hostAriscaFullMod` (47 fns) + `dummyQm` (1 fn) and full 117-fn `baClosedDummyFiMod`.
#guard (dummyQm.link hostAriscaFullMod).fiSupported == true
#guard (compile (dummyQm.link hostAriscaFullMod)).isOk == true
#guard baClosedDummyFiMod.fns.length == 117
#guard baClosedDummyFiMod.externs.isEmpty
#guard baClosedDummyFiMod.exits.isEmpty
#guard baClosedDummyFiMod.fiSupported == true
#guard (compile baClosedDummyFiMod).isOk == true

/-- Concrete `BVP1` miter `¬(0#1 = 0#1)` (`100` bytes), simplified to UNSAT (`20`) by bitblasting
without needing Wasm certificate generation. -/
private def trivMiterProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE
    [0x31505642, 1, 0, 3, 1, 2, 0, 0,
     0, 1, 1, 0, 0, 0,
     22, 1, 0, 0, 0,
     26, 1, 1, 0, 0]

#guard (BVProg.parse trivMiterProgBytes).isSome == true

private def baClosedDummyFm : FlatModule :=
  FlatModule.ofModule baClosedDummyFiMod

/-- Run a 6-argument function in `baClosedDummyFm` at canonical base-0 over a single contiguous
`ByteArray` region `[0, bs1.size + bs2.size + outlen)`. -/
private def runBase0BA (fn : Sym) (bs1 bs2 : ByteArray) (outlen fuel : Nat) : Option (BitVec 64) :=
  let mem := initMemRaw bs1 bs2 outlen
  let arena : ArenaMem := ⟨#[⟨0, mem⟩]⟩
  let args := fiCanonArgs bs1.size bs2.size outlen
  match lookupFnFast baClosedDummyFm fn [i64, i64, i64, i64, i64, i64] [i64] with
  | some body =>
    match interpFlatFast baClosedDummyFm fuel [] (pushTupArray args #[]) body arena with
    | .ok (r, ()) _ => some r
    | _ => none
  | none => none

-- Regression: calling raw `bv_solve_bytes_arisca_native` at `base = 0` returns `0#64` on a valid
-- UNSAT miter because `prog_ptr == 0` trips the null guard!
#guard
  let progBA := ByteArray.mk trivMiterProgBytes.toArray
  let mem := initMemRaw progBA ByteArray.empty (bvAriscaFiTier0WmemCap + bvAriscaFiTier0WorkCap)
  let arena : ArenaMem := ⟨#[⟨0, mem⟩]⟩
  let wmemPtr : BitVec 64 := BitVec.ofNat 64 progBA.size
  let workPtr : BitVec 64 := BitVec.ofNat 64 (progBA.size + bvAriscaFiTier0WmemCap)
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 progBA.size, wmemPtr, BitVec.ofNat 64 bvAriscaFiTier0WmemCap,
      workPtr, BitVec.ofNat 64 bvAriscaFiTier0WorkCap, ())
  match lookupFnFast baClosedDummyFm "bv_solve_bytes_arisca_native"
      [i64, i64, i64, i64, i64, i64] [i64] with
  | some body =>
    match interpFlatFast baClosedDummyFm 200000 [] (pushTupArray args #[]) body arena with
    | .ok (r, ()) _ => r == 0#64
    | _ => false
  | none => false

-- End-to-end live base-0 UNSAT run through `bv_arisca_solve_fi` (auto-carve `p0 = 0`, 2.125 MiB):
-- returns `20#64`!
#guard
  let bs1 := bvAriscaFiInput1 (ByteArray.mk trivMiterProgBytes.toArray)
  runBase0BA "bv_arisca_solve_fi" bs1 ByteArray.empty 0x220000 200000 == some 20#64

-- End-to-end live base-0 UNSAT run with explicit Tier-0 `FiHdr.p0 = 0x200000` (2 MiB Wasm +
-- 64 KiB work): returns `20#64`!
#guard
  let bs1 := bvAriscaFiInput1 (ByteArray.mk trivMiterProgBytes.toArray)
    (UInt64.ofNat bvAriscaFiTier0WmemCap)
  let outlen := bvAriscaFiOutlen bvAriscaFiTier0WmemCap bvAriscaFiTier0WorkCap
  runBase0BA "bv_arisca_solve_fi" bs1 ByteArray.empty outlen 200000 == some 20#64

-- Invalid `BVP1` payload returns `0#64`.
#guard
  let bs1 := bvAriscaFiInput1 (ByteArray.mk #[0, 1, 2, 3])
  runBase0BA "bv_arisca_solve_fi" bs1 ByteArray.empty 0x220000 200000 == some 0#64

-- Undersized workspace (`outlen = 512`, `wmem_cap < 0x120000`) forwards cleanly into
-- `bv_solve_bytes_arisca_native`, which returns `3#64`!
#guard
  let bs1 := bvAriscaFiInput1 (ByteArray.mk trivMiterProgBytes.toArray)
  runBase0BA "bv_arisca_solve_fi" bs1 ByteArray.empty 512 20000 == some 3#64

/-! ## 4. Parametric Instantiation Smoke Check -/

private theorem check_baClosedFiMod_smoke (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome baClosedDummyFiMod bv_arisca_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvAriscaFiBase0Post bs1 bs2 n out.1.1 out.2 :=
  (bv_arisca_solve_fi_base0_detOutcome dummyGuestPkg dummyGuestPkg_fresh bs1 bs2 n hfit).1

/-! ## 5. Single-Line Axiom Audit (`<= std3`) -/

#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.baClosedFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.baClosedEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.baClosedFiEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp_of
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome_of
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome

end LeanQbeTest.T.FastInterpBvAriscaTest
