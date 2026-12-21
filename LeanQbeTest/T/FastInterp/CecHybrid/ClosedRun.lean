/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.CecHybridFi
import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.CecHybridFi
meta import LeanQbe.T.Examples.Cec.HybLink
meta import LeanQbe.T.Examples.Cec.Proofs.FullNv
meta import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp CEC v2 Hybrid Closed-Module Execution & Smoke Proofs (`CecHybrid.ClosedRun`)

Sharded from `FastInterpCecHybridTest` (Sections 3 & 4): full 586-fn closed hybrid module
`cecHybFiClosedModOf dummyQm cecHybPlanLinkedMod` live base-0 runs and parametric smoke theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.CecHybrid.ClosedRun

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

/-! ## 1. Full 586-Fn Closed Hybrid Module (`dummyGuestPkg` + `cecHybPlanLinkedMod`) & Live Runs -/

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

-- Full 586-fn closed hybrid module checks (`1` guest + `584` plan-inlined host + `1` wrapper).
#guard cecHybDummyFiMod.fns.length == 586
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

/-! ## 2. Parametric Instantiation Smoke Checks -/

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
    CecHybFiBase0Post bs1 bs2 n out.1.1 out.2 := by
  haveI : ModuleNoStackAlloc dummyGuestPkg.topoMod :=
    ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun _ hf => check_cecHybClosedMod_smoke.wf_mem (List.mem_append_left _ hf))
      (by t_kernel_rfl))
  exact (cec_hyb_check_fi_base0_detOutcome dummyGuestPkg dummy_disj_k dummy_disj_cec
    dummyGuestPkg_fresh bs1 bs2 n hfit).1


#assert_std3 dummy_val_ok
#assert_std3 dummy_acyclic
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``dummy_disj_ba, ``dummy_disj_k, ``dummy_disj_cec, ``dummyGuestPkg_fresh,
  ``check_cecHybClosedMod_smoke, ``check_cecHybFiMod_smoke]

end LeanQbeTest.T.FastInterp.CecHybrid.ClosedRun
