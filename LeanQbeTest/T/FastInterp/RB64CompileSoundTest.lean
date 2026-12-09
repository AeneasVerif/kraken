/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64.CompileLemmas
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR3 Compile Soundness, Well-Formedness, Parallel Equivalence & Axiom Tests

Validates:
1. Exact signature conformance of all PR3 headlines against frozen `RB64.Statements` contracts:
   `CompileModuleWf`, `CompileModuleSoundOfBundle`, `CompileModuleSoundOf`, `CompileModuleParEq`,
   `EmitLoadSound`, `EmitStoreSound`, `EmitRetSound`, plus `reqSlots_lt_of_compile`.
2. Runtime `#guard` checks on `collatzFiMod` verifying `R.wf && R.closed && R.privOk`,
   `fnReqSlots < 65536`, and `compileModulePar = compileModule`.
3. `<= std3` axiom audit (`#assert_std3` + `AxiomAudit.checkDeclsStd3`) on every PR3 headline.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64CompileSoundTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Frozen Contract Type-Signature Conformance -/

example : CompileModuleWf := compileModule_wf
example : CompileModuleSoundOfBundle := compileModule_sound_of_bundle
example : CompileModuleSoundOf := compileModule_sound_of
example : CompileModuleParEq := compileModulePar_eq
example : EmitLoadSound := compileEmitLoad_sound
example : EmitStoreSound := compileEmitStore_sound
example : EmitRetSound := compileEmitRet_sound

example {M : Module} {R : RB64.Prog} (hc : QbeToRB64.compileModule M = .ok R)
    {fn : Fn} (hfn : fn ∈ M.fns) :
    QbeToRB64.fnReqSlots (fnToTFlatFn fn) < 65536 :=
  reqSlots_lt_of_compile hc hfn

/-! ## 2. Runtime Sanity Guards on `collatzFiMod` -/

#guard
  let M := LeanQbe.T.Examples.FastInterp.collatzFiMod
  match QbeToRB64.compileModule M, QbeToRB64.compileModulePar M 4 1 with
  | .ok R, .ok Rpar =>
    R.wf && R.closed && R.privOk && (Rpar == R) &&
      M.fns.all fun fn => QbeToRB64.fnReqSlots (fnToTFlatFn fn) < 65536
  | _, _ => false

/-! ## 3. `<= std3` Axiom Audit on All PR3 Headlines -/

#assert_std3 LeanQbe.T.FastInterp.RB64.reqSlots_lt_of_compile
#assert_std3 LeanQbe.T.FastInterp.RB64.compileModule_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.compileEmitLoad_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.compileEmitStore_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.compileEmitRet_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.compileModule_sound_of_bundle
#assert_std3 LeanQbe.T.FastInterp.RB64.compileModule_sound_of

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.RB64.reqSlots_lt_of_compile,
  ``LeanQbe.T.FastInterp.RB64.compileModule_wf,
  ``LeanQbe.T.FastInterp.RB64.compileEmitLoad_sound,
  ``LeanQbe.T.FastInterp.RB64.compileEmitStore_sound,
  ``LeanQbe.T.FastInterp.RB64.compileEmitRet_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModule_sound_of_bundle,
  ``LeanQbe.T.FastInterp.RB64.compileModule_sound_of
]

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.RB64.reqSlots_lt_of_compile,
  ``LeanQbe.T.FastInterp.RB64.compileModule_wf,
  ``LeanQbe.T.FastInterp.RB64.compileEmitLoad_sound,
  ``LeanQbe.T.FastInterp.RB64.compileEmitStore_sound,
  ``LeanQbe.T.FastInterp.RB64.compileEmitRet_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModule_sound_of_bundle,
  ``LeanQbe.T.FastInterp.RB64.compileModule_sound_of,
  ``LeanQbe.T.FastInterp.RB64.compileModulePar_eq
]

end LeanQbeTest.T.FastInterp.RB64CompileSoundTest
