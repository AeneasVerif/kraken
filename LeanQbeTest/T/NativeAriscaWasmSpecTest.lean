/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.AriscaWasm
import LeanQbe.T.Examples.Native.AriscaInterp
import LeanQbe.T.Native.ExecConfig
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Native.AriscaWasm
meta import LeanQbe.T.Examples.Native.AriscaInterp
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `NativeArisca` Wasm Spec, `Std3Guard` & Tier-0 `.interp` Tests

Tests `LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative`, `Build.ALinkedClosed`,
`Native.AriscaWasm`, and `Native.AriscaInterp` (`0` Kissat deps, `0` ISA imports):
1. Validates a minimal self-contained binary `.wasm` guest (`dummyWasmBytes` exporting
   `"arisca_wasm_solve_aig"` : `(i32, i32, i32) -> (i32)` with 1 linear memory) into
   `dummyGuestPkg : AriscaWasmGuestPkg`, closed `ariscaWasmUnit dummyGuestPkg` (`externs = []`,
   `exits = []`), and `dummyInterpReal : InterpRealization`.
2. Strictly enforces `#assert_std3` on `ariscaWasmAbi`, `ariscaWasmDom`, `ariscaWasmPost`
   (`BVProgInit`), `ariscaWasmDom_of_len_le`, `bvWordsEncodeSplit_eq`, and
   `unsat_of_arisca_wasm_init_sizedBytes` (0 `Std.*` `@[implemented_by]` leakage).
3. Runs `auditDeclStd3` across `ariscaWasmUnit`, `ariscaWasm_callSpec`, `ariscaWasmProc`,
   `ariscaInterpRealOf`, `ariscaWasm_tier0_interpBA_returns`, and concrete UNSAT bridges
   (`0` disallowed axioms, `0` `unsafe`, `0` `@[extern]`, only `Std.Tactic.BVDecide.*`
   hash-cons overrides on `BVLogicalExpr`-typed symbols).
4. Smoke-executes Tier-0 `.interp` (`interpFlatCallBA` over decoded `dummyInterpReal`) on
   `nvMiterProgBytes` (`20#64`), invalid `BVP1` input (`0#64`), and undersized `wmemCap` (`3#64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeAriscaWasmSpecTest

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Native.AriscaWasm

/-! ## 1. Minimal Valid Binary Wasm Guest (`"arisca_wasm_solve_aig"`) & `AriscaWasmGuestPkg` -/

/-- Minimal valid Wasm 1.0 module (`62` bytes): 1 memory (1 page), 1 exported function
`"arisca_wasm_solve_aig" : (i32, i32, i32) -> (i32)` returning status `2` (OOM fallback). -/
def dummyWasmBytes : ByteArray :=
  ByteArray.mk #[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x08, 0x01, 0x60, 0x03, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
    0x03, 0x02, 0x01, 0x00,
    0x05, 0x03, 0x01, 0x00, 0x01,
    0x07, 0x19, 0x01, 0x15,
      0x61, 0x72, 0x69, 0x73, 0x63, 0x61, 0x5f, 0x77, 0x61, 0x73, 0x6d, 0x5f,
      0x73, 0x6f, 0x6c, 0x76, 0x65, 0x5f, 0x61, 0x69, 0x67,
      0x00, 0x00,
    0x0a, 0x06, 0x01, 0x04, 0x00, 0x41, 0x02, 0x0b
  ]

def dummyWf : WFunc :=
  { name := "arisca_wasm_solve_aig", typeIdx := 0, locals := [], body := [.i32_const 2#32] }

def dummyWm : WModule :=
  { types := [⟨[.i32, .i32, .i32], [.i32]⟩]
    funcs := [dummyWf]
    memory := some { initPages := 1, maxPages := none }
    globals := [] }

def dummyQm : Module :=
  lowerModule dummyWm

#guard
  match decodeNormalizeAndLowerWasm {} dummyWasmBytes with
  | .ok (wm, qm) =>
    wm.types == dummyWm.types &&
    wm.memory == dummyWm.memory &&
    wm.globals == dummyWm.globals &&
    wm.funcs.map WFunc.name == ["arisca_wasm_solve_aig"] &&
    qm.names == dummyQm.names &&
    qm.externs.isEmpty &&
    qm.exits.isEmpty
  | .error _ => false

private theorem dummy_val_ok : validateModule dummyWm = true := by decide
private theorem dummy_acyclic : dummyQm.checkAcyclic = true :=
  lowerModule_checkAcyclic dummy_val_ok (by decide)
private theorem dummy_ext : dummyQm.externs = [] := rfl
private theorem dummy_exits : dummyQm.exits = [] := rfl
private theorem dummy_wf_mem : dummyWf ∈ dummyWm.funcs := List.mem_cons_self
private theorem dummy_has_mem : dummyWm.memory.isSome = true := rfl
private theorem dummy_wf_type :
    ((dummyWm.types[dummyWf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩ := rfl
private theorem dummy_mem_topo : lowerFn dummyWm dummyWf ∈ dummyQm.fns := List.mem_cons_self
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

def dummyGuestPkg : AriscaWasmGuestPkg where
  wm := dummyWm
  qm := dummyQm
  topoMod := dummyQm
  val_ok := dummy_val_ok
  aux_zero := rfl
  qm_eq := rfl
  sub_qm := fun _ h => h
  acyclic := dummy_acyclic
  externs_nil := dummy_ext
  exits_nil := dummy_exits
  wf := dummyWf
  wf_mem := dummy_wf_mem
  wf_name := rfl
  has_mem := dummy_has_mem
  wf_type := dummy_wf_type
  mem_topo := dummy_mem_topo
  disj_host := dummy_disj

def dummyAriscaWasmUnit : QbeUnit :=
  ariscaWasmUnit dummyGuestPkg

@[interp_realization] def dummyInterpReal : InterpRealization dummyAriscaWasmUnit :=
  ariscaInterpRealOf dummyGuestPkg

def dummyProcTier0 : NativeProc :=
  ariscaWasmProcTier0 dummyGuestPkg

#guard (ariscaWasmUnit dummyGuestPkg).mod.externs.isEmpty
#guard (ariscaWasmUnit dummyGuestPkg).mod.exits.isEmpty
#guard (ariscaWasmUnit dummyGuestPkg).mod.fns.length == 116

/-! ## 2. Domain, `bvWordsEncodeSplit`, and UNSAT Consumer Bridge Checks -/

def nvWords : List Nat :=
  [0x31505642, 1, 0, 3, 1, 2, 0, 0,
   0, 1, 1, 0, 0, 0,
   22, 1, 0, 0, 0,
   26, 1, 1, 0, 0]

private theorem nvDomOk_tier0 :
    ariscaWasmDom tier0WmemCap tier0WorkCap #[BVProgInit.wordsToBytesLE nvWords] = true :=
  ariscaWasmDom_of_len_le
    (by simp [nvWords, BVProgInit.wordsToBytesLE, tier0WmemCap, tier0WorkCap, maxNativeArenaBytes])

private theorem nvDomOk_tier1 :
    ariscaWasmDom tier1WmemCap tier1WorkCap #[BVProgInit.wordsToBytesLE nvWords] = true :=
  ariscaWasmDom_of_len_le
    (by simp [nvWords, BVProgInit.wordsToBytesLE, tier1WmemCap, tier1WorkCap, maxNativeArenaBytes])

private theorem nvEnc_eq_encodeBytes :
    bvWordsEncodeSplit nvWords = encodeBytes (BVProgInit.wordsToBytesLE nvWords) := by
  t_kernel_rfl

private theorem nvInitParse_ok :
    BVProgInit.parseWords nvWords =
      some (.not (.literal (.bin (.const 0#1) .eq (.const 0#1)))) := by
  t_kernel_rfl

private theorem nvStdParse_ok :
    BVProg.parseWords nvWords =
      some (.not (.literal (.bin (Std.Tactic.BVDecide.BVExpr.const 0#1) .eq
        (Std.Tactic.BVDecide.BVExpr.const 0#1)))) := by
  t_kernel_rfl

/-- Strict `Init`-only `unsat_of_arisca_wasm_init_sizedBytes` witness (`#assert_std3`-clean). -/
theorem nv_init_unsat_of_post
    (hpost : ariscaWasmPost
      (sizedInputs #[⟨4 * nvWords.length, encodeBytes (BVProgInit.wordsToBytesLE nvWords)⟩])
      ⟨20#64, sizedOutputs #[]⟩) :
    (BVProgInit.BVLogicalExpr.not
      (.literal (.bin (.const 0#1) .eq (.const 0#1)))).Unsat :=
  unsat_of_arisca_wasm_init_sizedBytes nvWords _
    (encodeBytes (BVProgInit.wordsToBytesLE nvWords)) hpost nvInitParse_ok nvEnc_eq_encodeBytes

/-- `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` witness via `unsat_of_arisca_wasm_sizedBytes`. -/
theorem nv_std_unsat_of_post
    (hpost : ariscaWasmPost
      (sizedInputs #[⟨4 * nvWords.length, bvWordsEncodeSplit nvWords⟩])
      ⟨20#64, sizedOutputs #[]⟩) :
    (BVLogicalExpr.not (.literal (.bin (.const 0#1) .eq (.const 0#1)))).Unsat :=
  unsat_of_arisca_wasm_sizedBytes nvWords _ (bvWordsEncodeSplit nvWords) hpost nvStdParse_ok rfl

/-! ## 3. `#assert_std3` & `auditDeclStd3` Verification -/

#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmAbi
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmDom
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmPost
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmDom_of_len_le
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.bvWordsBodyEncode_eq
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.bvWordsEncodeSplit_eq
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasm.unsat_of_arisca_wasm_init_sizedBytes
#assert_std3 LeanQbe.T.Examples.Bitblast.Ref.BVProgInit.parse
#assert_std3 nvDomOk_tier0
#assert_std3 nvDomOk_tier1
#assert_std3 nvEnc_eq_encodeBytes
#assert_std3 nvInitParse_ok
#assert_std3 nv_init_unsat_of_post

run_meta do
  for declNm in
      [ ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmUnit
      , ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasm_callSpec
      , ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasmProc
      , ``LeanQbe.T.Examples.Native.AriscaWasm.unsat_of_arisca_wasm_sizedBytes
      , ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaInterpRealOf
      , ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasm_tier0_interp_returns
      , ``LeanQbe.T.Examples.Native.AriscaWasm.ariscaWasm_tier0_interpBA_returns
      , ``dummyGuestPkg
      , ``dummyInterpReal
      , ``dummyProcTier0
      , ``nv_std_unsat_of_post ] do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 declNm
    if !rep.disallowedAxioms.isEmpty || !rep.unsafeDecls.isEmpty ||
        !rep.externDecls.isEmpty || !rep.missingDecls.isEmpty || rep.kernelError?.isSome then
      throwError "AriscaWasm std3/kernel audit failed on {declNm}:\n{rep.formatErrors s!"{declNm}"}"
    for (c, _) in rep.implementedByDecls do
      unless c.getRoot == `Std do
        throwError "unexpected non-Std @[implemented_by] {c} in {declNm}"

/-! ## 4. Tier-0 `.interp` Execution Smoke Tests (`interpFlatCallBA`) -/

def dummyFm : FlatModule :=
  FlatModule.ofModule (ariscaWasmUnit dummyGuestPkg).mod

#guard
  match (interpFlatCallBA dummyFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap)
      #[ByteArray.mk nvMiterProgBytes.toArray] 200000).toCallResult with
  | .ok obs => obs.rc == 20#64 && obs.outs.isEmpty
  | _ => false

#guard
  match (interpFlatCallBA dummyFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap)
      #[ByteArray.mk #[0, 1, 2, 3]] 200000).toCallResult with
  | .ok obs => obs.rc == 0#64 && obs.outs.isEmpty
  | _ => false

#guard
  match (interpFlatCallBA dummyFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi 0x10000 tier0WorkCap)
      #[ByteArray.mk nvMiterProgBytes.toArray] 200000).toCallResult with
  | .ok obs => obs.rc == 3#64 && obs.outs.isEmpty
  | _ => false

end LeanQbeTest.T.NativeAriscaWasmSpecTest
