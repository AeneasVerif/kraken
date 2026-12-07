/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.GrindDirectLinarith.Real
import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 Realization, `std3` Audits & Open-Term Tests for `LFK1-Direct`

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` sorry, `0` unsafe:
1. `lfkDirectCert`, `lfkDirectImg`, `lfkDirectReal : Realization byteSem lfkDirectFlatUnit`
   (`LeanQbeTest.T.GrindDirectLinarith.Real`): closed host-free x86-64 realization compiling the
   114-function self-contained `lfkDirectFlat.mod` (`96` Wasm-SFI Dual-Simplex fns + `17` verified
   `LFK1`/`LcnfC0BigNum` fns + `1` `GrindWasmHost` TOCTOU wrapper, `0` externs), exporting
   `["lfk_direct_check_bytes"]`, plus `lfk_direct_x64_spec` and `lfk_direct_x64_sound`.
2. `assert_std3` + `collectAxioms` guards on ALL `WasmHost`, `LinarithDirect`, `FastInterp`,
   and x86-64 `LeanQbeNative` JIT headline declarations.
3. Kernel-checked conditional open-term refutation `test_lfk_direct_open_term` over arbitrary
   `[IntModule α]` taking ZERO certificate (`emptySB`) and explicit `hObs` (see
   `attest/Test/AttestGrindDirectTest.lean` for the unconditional zero-`hObs` attested theorem
   discharging `hObs` live via `LeanQbe.Attest.runExec` on `lfkDirectReal`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindDirectLinarithTest

open Lean.Grind Lean.Grind.Linarith
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Real

/-- Exported verified x86-64 machine-code bytes for the W^X JIT benchmark harness. -/
public def lfkDirectX64Text : ByteArray :=
  LeanQbeTest.T.GrindDirectLinarith.Real.lfkDirectX64Text

/-- Exported verified entry-point byte offset for `"lfk_direct_check_bytes"`. -/
public def lfkDirectX64Entry? : Option Nat :=
  LeanQbeTest.T.GrindDirectLinarith.Real.lfkDirectX64Entry?

/-! ## 1. `std3` Axiom & Hygiene Guard -/

assert_std3 grind_wasm_host_wp
assert_std3 mkGrindWasmHostMod_ok
assert_std3 grindWasmLinkedMod_ok
assert_std3 grindWasm_callSpec
assert_std3 grindWasm_callSpec_canon3Buf
assert_std3 grindWasm_spec6At
assert_std3 simplexWMod_valid
assert_std3 simplexWMod_acyclic
assert_std3 lfkDirectHyps
assert_std3 lfkDirectFlatMod_ok
assert_std3 lfkDirectFlat_callSpec
assert_std3 lfk_direct_unsat_sound
assert_std3 lfkDirectReal
assert_std3 lfk_direct_x64_spec
assert_std3 lfk_direct_x64_sound

run_meta do
  for thm in [``grindWasmVerified6, ``grindWasm_fastinterp_rc_sound,
      ``lfkDirectVerified6, ``lfk_direct_fastinterp_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 2. Kernel-Checked Conditional Open-Term Refutation (Zero Certificate!) -/

abbrev lfkCycle3Words : List (BitVec 64) :=
  [BitVec.ofNat 64 (lfkMagic + 3 * 2 ^ 32), BitVec.ofNat 64 (3 + 9 * 2 ^ 32),
   BitVec.ofNat 64 (0 + 3 * 256), 0#64, 3#64, 1#64, 18446744073709551614#64,
     2#64, 18446744073709551615#64,
   BitVec.ofNat 64 (0 + 3 * 256), 1#64, 3#64, 2#64, 18446744073709551614#64,
     0#64, 18446744073709551615#64,
   BitVec.ofNat 64 (1 + 3 * 256), 2#64, 3#64, 0#64, 18446744073709551614#64,
     1#64, 18446744073709551615#64]

abbrev sampleLfkDirectProbSB : SizedBytes :=
  ⟨184, streamOf (lfkCycle3Words ++ [1#64])⟩

abbrev emptySB : SizedBytes := ⟨0, 1⟩

run_meta do
  let wl := lfkDirectWorkBytes 3 1
  let ins := sizedInputs #[sampleLfkDirectProbSB, emptySB]
  match interpFlatCallKernel (FlatModule.ofModule lfkDirectUnit.mod)
      "lfk_direct_check_bytes" (grindWasmAbi wl) ins 100000000 with
  | .ok obs =>
    unless obs.rc == 1#64 && obs.outs.isEmpty do
      throwError "interpFlatCallKernel returned unexpected obs: rc={obs.rc}"
  | r => throwError "interpFlatCallKernel failed on sampleLfkDirectProbSB: {repr r}"

/-- **Conditional** open-term `LFK1-Direct` kernel-checked refutation over arbitrary
`[IntModule α]` via `lfk_direct_unsat_sound` and `hypsHoldK`, taking ZERO certificate (`emptySB`).
NOTE: This theorem takes an explicit `(hObs : lfkDirectPost ...)` hypothesis; see
`AttestGrindDirectTest.test_lfk_direct_open_term_attested` in
`attest/Test/AttestGrindDirectTest.lean` for the unconditional zero-`hObs` refutation
discharging `hObs` live via `LeanQbe.Attest.runExec` on `lfkDirectReal`. -/
theorem test_lfk_direct_open_term {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (x0 x1 x2 : α)
    (h0 : (3 : Int) • x0 ≤ (2 : Int) • x1 + x2)
    (h1 : (3 : Int) • x1 ≤ (2 : Int) • x2 + x0)
    (h2 : (3 : Int) • x2 < (2 : Int) • x0 + x1)
    (hObs : lfkDirectPost (sizedInputs #[sampleLfkDirectProbSB, emptySB]) ⟨1#64, #[]⟩) :
    False := by
  let ctx : Context α := .branch 1 (.leaf x0) (.branch 2 (.leaf x1) (.leaf x2))
  refine lfk_direct_unsat_sound hObs rfl ctx ?_
  show (3 : Int) • x0 + ((-2 : Int) • x1 + ((-1 : Int) • x2 + 0)) ≤ 0 ∧
       (3 : Int) • x1 + ((-2 : Int) • x2 + ((-1 : Int) • x0 + 0)) ≤ 0 ∧
       (3 : Int) • x2 + ((-2 : Int) • x0 + ((-1 : Int) • x1 + 0)) < 0 ∧ True
  exact ⟨lfk_norm_le_3_2_1 h0, lfk_norm_le_3_2_1 h1, lfk_norm_lt_3_2_1 h2, trivial⟩

assert_std3 test_lfk_direct_open_term

end LeanQbeTest.T.GrindDirectLinarithTest
