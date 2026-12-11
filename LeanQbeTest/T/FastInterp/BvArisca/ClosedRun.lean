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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.BvAriscaFi
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Bitblast+Arisca Closed-Module Execution & Smoke Proofs (`BvArisca.ClosedRun`)

Sharded from `FastInterpBvAriscaTest` (Sections 3 & 4): full 117-fn closed Bitblast+Arisca module
`bvAriscaFiModOf (baClosedMod dummyGuestPkg)` live base-0 runs and parametric smoke theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.BvArisca.ClosedRun

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-! ## 1. Full 117-Fn `bvAriscaFiModOf (baClosedMod dummyGuestPkg)` & Live Base-0 Runs -/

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

/-! ## 2. Parametric Instantiation Smoke Check -/

private theorem check_baClosedFiMod_smoke (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome baClosedDummyFiMod bv_arisca_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvAriscaFiBase0Post bs1 bs2 n out.1.1 out.2 := by
  haveI : ModuleNoStackAlloc dummyGuestPkg.topoMod :=
    ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun _ hf => (baClosedMod_ok dummyGuestPkg).wf_mem (List.mem_append_left _ hf))
      (by t_kernel_rfl))
  exact (bv_arisca_solve_fi_base0_detOutcome dummyGuestPkg dummyGuestPkg_fresh bs1 bs2 n hfit).1


#assert_std3 dummy_val_ok
#assert_std3 dummy_acyclic
#assert_std3 dummy_disj
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``dummyGuestPkg_fresh, ``check_baClosedFiMod_smoke]

end LeanQbeTest.T.FastInterp.BvArisca.ClosedRun
