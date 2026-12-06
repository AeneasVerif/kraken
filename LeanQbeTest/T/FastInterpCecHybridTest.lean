/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.CecHybridFi
import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.CecHybridFi
meta import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas
meta import LeanQbe.T.Examples.Cec.HybLink
meta import LeanQbe.T.Examples.Cec.Proofs.FullNv
meta import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Notation

/-!
# FastInterp CEC v2 Hybrid Base-0 Wrapper Test Suite (`FastInterpCecHybridTest`)

Exercises and audits all `sd5b-cechybrid-fi` deliverables (`0` ISA imports, `<= std3` axioms):
1. Lowering, signature, `checkAcyclic`, sizing helpers, `fiSupported`, and `compile` checks on
   `cec_hyb_check_fi`, `cecHybFiWrapMod`, a strict mock callee, and the full 622-fn closed hybrid
   module `cecHybFiClosedModOf dummyQm cecHybPlanLinkedMod` (1 Wasm guest + 587 host + 1 wrapper).
2. Live base-0 `interpFn` / `interpFlatFast` forwarding, in-place `CecHybDesc` (`6 × u64`) and
   `WasmVmCtx` (`3 × u64`) construction, 64-byte alignment, bounds, null/overflow, `FiHdr.p0`
   (auto-carve vs explicit `wmem_cap`, page-aligned `mem_len`), and `FiHdr.p1` (default vs
   explicit `wasm_fuel`) checks against a strict mock `cec_check_bytes_hybrid`.
3. End-to-end base-0 execution on real 622-fn `cecHybFiClosedModOf dummyQm cecHybPlanLinkedMod`
   via base-0 `ArenaMem`:
   - Regression: calling raw `cec_check_bytes_hybrid` at `base = 0` (`prob_ptr = 0`) returns
     `0#64` on valid equivalent `nvProbBs` because `cec_init_ctx` trips its `prob_ptr == 0` guard!
   - Wrapped `cec_hyb_check_fi` returns `20#64` (`MiterEquiv`) on `nvProbBs` (both auto-carve and
     explicit `FiHdr` modes), `10#64` (`MiterNonEquiv`) on `nvBadProbBs` + `nvCexHintsBs`, and
     `0#64` on invalid `CEC2` bytes.
4. Parametric instantiation smoke checks for `cecHybClosedMod_moduleOk`, `cecHybFiMod_moduleOk`,
   and `cec_hyb_check_fi_base0_detOutcome`.
5. Single-line `#print axioms` audit (`<= std3`) covering EVERY exported public theorem in
   `CecHybridFiLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpCecHybridTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.HybLink

/-! ## 1. Lowering, Signature, Acyclicity & Sizing Checks -/

#guard cec_hyb_check_fi.name == "cec_hyb_check_fi"
#guard cec_hyb_check_fi.as == [i64, i64, i64, i64, i64, i64]
#guard cec_hyb_check_fi.rs == [i64]
#guard cecHybFiWrapMod.checkAcyclic == true
#guard cecHybFiWrapMod.exits == []
#guard cecHybFiDefaultWasmFuel == 2000000000
#guard cecHybFiOutlen cecHybFiTier0WmemCap cecHybFiTier0WorkCap cecHybFiTier0ArWorkCap == 0x400100
#guard cecHybFiOutlen cecHybFiTier1WmemCap cecHybFiTier1WorkCap cecHybFiTier1ArWorkCap == 0x6000100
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

/-! ## 3. Full 622-Fn Closed Hybrid Module (`dummyGuestPkg` + `cecHybPlanLinkedMod`) & Live Runs -/

/-- Minimal valid Wasm 1.0 guest exporting `"arisca_wasm_solve_aig" : (i32, i32, i32) -> (i32)`
returning status `2` (OOM fallback), mirroring `FastInterpBvAriscaTest`. -/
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

private theorem dummy_disj_ba :
    ∀ nm ∈ baNativeHostMod.fns.map Fn.name, nm ∉ dummyQm.names := by
  intro nm hnm hqm
  have hnames : dummyQm.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames] at hqm
  have hneq : nm = "arisca_wasm_solve_aig" := List.mem_singleton.mp hqm
  have hcheck :
      (baNativeHostMod.fns.map Fn.name).all (· != "arisca_wasm_solve_aig") = true := by
    t_kernel_rfl
  have h1 := List.all_eq_true.mp hcheck nm hnm
  subst hneq; simp at h1

private theorem dummy_disj_k :
    ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ dummyQm.names := by
  intro nm hnm hqm
  have hnames : dummyQm.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames] at hqm
  have hneq : nm = "arisca_wasm_solve_aig" := List.mem_singleton.mp hqm
  have hcheck :
      (fullSpecs.map SpecEntry.name).all (· != "arisca_wasm_solve_aig") = true := by
    t_kernel_rfl
  have h1 := List.all_eq_true.mp hcheck nm hnm
  subst hneq; simp at h1

private theorem dummy_disj_cec :
    ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ dummyQm.names := by
  intro nm hnm hqm
  have hnames : dummyQm.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames] at hqm
  have hneq : nm = "arisca_wasm_solve_aig" := List.mem_singleton.mp hqm
  have hcheck :
      (cecHybModule.fns.map Fn.name).all (· != "arisca_wasm_solve_aig") = true := by
    t_kernel_rfl
  have h1 := List.all_eq_true.mp hcheck nm hnm
  subst hneq; simp at h1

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
  disj_host := dummy_disj_ba

private theorem dummyGuestPkg_fresh :
    "cec_hyb_check_fi" ∉ dummyGuestPkg.topoMod.names := by
  have hnames : dummyGuestPkg.topoMod.names = ["arisca_wasm_solve_aig"] := rfl
  rw [hnames]; decide

private def cecHybDummyFiMod : Module :=
  cecHybFiClosedModOf dummyGuestPkg.topoMod cecHybPlanLinkedMod

-- Full 622-fn closed hybrid module checks (`1` guest + `620` plan-inlined host + `1` wrapper).
#guard cecHybDummyFiMod.fns.length == 622
#guard cecHybDummyFiMod.externs.isEmpty
#guard cecHybDummyFiMod.exits.isEmpty
#guard cecHybDummyFiMod.fiSupported == true
#guard (compile cecHybDummyFiMod).isOk == true

private def cecHybDummyFm : FlatModule :=
  FlatModule.ofModule cecHybDummyFiMod

/-- Run a 6-argument function in `cecHybDummyFm` at canonical base-0 over a contiguous `ByteArray`.
-/
private def runBase0BA (fn : Sym) (bs1 bs2 : ByteArray) (outlen fuel : Nat) :
    Option (BitVec 64) :=
  let mem := initMemRaw bs1 bs2 outlen
  let arena : ArenaMem := ⟨#[⟨0, mem⟩]⟩
  let args := fiCanonArgs bs1.size bs2.size outlen
  match lookupFnFast cecHybDummyFm fn [i64, i64, i64, i64, i64, i64] [i64] with
  | some body =>
    match interpFlatFast cecHybDummyFm fuel [] (pushTupArray args #[]) body arena with
    | .ok (r, ()) _ => some r
    | _ => none
  | none => none

private def writeU64LEBA (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let bs := fiEncodeU64LE v
  (List.range 8).foldl (fun acc k =>
    acc.set! (off + k) (bs[k]?.getD 0)) ba

-- Regression: calling raw `cec_check_bytes_hybrid` at `base = 0` (`prob_ptr = 0`) returns `0#64`
-- on valid equivalent `nvProbBs` even with a valid 64-aligned `CecHybDesc` & `WasmVmCtx`, because
-- `cec_init_ctx` trips its `prob_ptr == 0ULL` null guard!
#guard
  let probBA := ByteArray.mk nvProbBs.toArray
  let mem0 := initMemRaw probBA ByteArray.empty 2048
  let hdOff : Nat := 64
  let vmOff : Nat := 128
  let workOff : Nat := 192
  let mem1 := writeU64LEBA mem0 hdOff (UInt64.ofNat workOff)
  let mem2 := writeU64LEBA mem1 (hdOff + 8) 1024
  let mem3 := writeU64LEBA mem2 (hdOff + 16) (UInt64.ofNat (workOff + 1024))
  let mem4 := writeU64LEBA mem3 (hdOff + 24) 256
  let mem5 := writeU64LEBA mem4 (hdOff + 32) 0
  let mem6 := writeU64LEBA mem5 (hdOff + 40) 0
  let mem7 := writeU64LEBA mem6 vmOff (UInt64.ofNat (workOff + 1280))
  let mem8 := writeU64LEBA mem7 (vmOff + 8) 0
  let mem9 := writeU64LEBA mem8 (vmOff + 16) 0
  let arena : ArenaMem := ⟨#[⟨0, mem9⟩]⟩
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 probBA.size, BitVec.ofNat 64 probBA.size, 0#64,
      BitVec.ofNat 64 vmOff, BitVec.ofNat 64 hdOff, ())
  match lookupFnFast cecHybDummyFm "cec_check_bytes_hybrid"
      [i64, i64, i64, i64, i64, i64] [i64] with
  | some body =>
    match interpFlatFast cecHybDummyFm 50000 [] (pushTupArray args #[]) body arena with
    | .ok (r, ()) _ => r == 0#64
    | _ => false
  | none => false

-- End-to-end live base-0 accept (`20#64` = `MiterEquiv`) through `cec_hyb_check_fi` (auto-carve):
#guard
  let bs1 := cecHybFiInput1 (ByteArray.mk nvProbBs.toArray)
  runBase0BA "cec_hyb_check_fi" bs1 ByteArray.empty 4096 100000 == some 20#64

-- End-to-end live base-0 accept (`20#64`) with explicit `FiHdr.p0 = 256`, `FiHdr.p1 = 1000000`:
#guard
  let bs1 := cecHybFiInput1 (ByteArray.mk nvProbBs.toArray) 256 1000000
  runBase0BA "cec_hyb_check_fi" bs1 ByteArray.empty 4096 100000 == some 20#64

-- End-to-end live base-0 counterexample (`10#64` = `MiterNonEquiv`) through `cec_hyb_check_fi`:
#guard
  let bs1 := cecHybFiInput1 (ByteArray.mk nvBadProbBs.toArray)
  let bs2 := ByteArray.mk nvCexHintsBs.toArray
  runBase0BA "cec_hyb_check_fi" bs1 bs2 4096 100000 == some 10#64

-- Invalid `CEC2` payload returns `0#64`.
#guard
  let bs1 := cecHybFiInput1 (ByteArray.mk #[0, 1, 2, 3])
  runBase0BA "cec_hyb_check_fi" bs1 ByteArray.empty 4096 100000 == some 0#64

/-! ## 4. Parametric Instantiation Smoke Checks -/

private theorem check_cecHybClosedMod_smoke :
    ModuleOk
      (cecHybClosedEnvOf dummyGuestPkg.topoMod (WasmSandboxEnvAny dummyGuestPkg.wm)
        cecHybPlanLinkedMod cecHybPlanLinkedEnv)
      (cecHybClosedModOf dummyGuestPkg.topoMod cecHybPlanLinkedMod) :=
  cecHybClosedMod_moduleOk dummyGuestPkg dummy_disj_k dummy_disj_cec

private theorem check_cecHybFiMod_smoke (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome cecHybDummyFiMod cec_hyb_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    CecHybFiBase0Post bs1 bs2 n out.1.1 out.2 :=
  (cec_hyb_check_fi_base0_detOutcome dummyGuestPkg dummy_disj_k dummy_disj_cec
    dummyGuestPkg_fresh bs1 bs2 n hfit).1

/-! ## 5. Single-Line Axiom Audit (`<= std3`, `27/27` Exported Public Theorems) -/

#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedUninlMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk_of
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiUninlMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp_of
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome_of
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome

end LeanQbeTest.T.FastInterpCecHybridTest
