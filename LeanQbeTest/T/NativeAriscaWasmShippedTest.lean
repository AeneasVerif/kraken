/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.AriscaWasmShipped
import LeanQbe.T.Native.ExecConfigElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
meta import LeanQbe.T.Native.ExecConfigElab
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shipped `310`-Fn C++20 Wasm Guest `Native.AriscaWasmShipped` Audit & Smoke Test

Verifies `LeanQbe.T.Examples.Native.AriscaWasmShipped` (`0` Kissat imports, `0` ISA imports):
1. Structural metadata of the closed `425`-fn `shippedAriscaWasmUnit` (`310` C++20 Wasm guest +
   `115` bitblast/ARiSCA host, `0` externs, `0` exits).
2. `auditDeclStd3` kernel & axiom audit across all shipped definitions and theorems (`<= std3`,
   `0` `unsafe`, `0` `@[extern]`, `0` non-`Std` `@[implemented_by]`).
3. `@[interp_realization]` registry discovery for `shippedAriscaWasmUnit`.
4. Live Tier-0 `.interp` execution (`interpFlatCallBA`) of the real `425`-fn `shippedAriscaWasmUnit`
   on valid UNSAT `BVP1` miter (`20#64`), malformed input (`0#64`), and undersized `wmemCap`
   (`3#64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeAriscaWasmShippedTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped

/-! ## 1. Closed `425`-Fn Structural Checks -/

#guard shippedAriscaWasmUnit.mod.externs.isEmpty
#guard shippedAriscaWasmUnit.mod.exits.isEmpty
#guard shippedAriscaWasmUnit.mod.fns.length == 425

/-! ## 2. `Std3Guard` Kernel/Axiom Audit & `@[interp_realization]` Registry Check -/

#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoPermIdxs_length
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoPermIdxs_nodup
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoOrigMod_acyclic
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoOrigMod_sub
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoOrigMod_entry_mem
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.guestTopoOrigMod_disj_host
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmUnit_externs
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmUnit_exits

run_meta do
  for declNm in
      [ ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmGuestPkg
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmUnit
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmUnit_fns_length
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_callSpec
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmProc
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmProcTier0
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaInterpReal
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_tier0_interp_returns
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_tier0_interpBA_returns ] do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 declNm
    if !rep.disallowedAxioms.isEmpty || !rep.unsafeDecls.isEmpty ||
        !rep.externDecls.isEmpty || !rep.missingDecls.isEmpty || rep.kernelError?.isSome then
      throwError "AriscaWasmShipped audit failed on {declNm}:\n{rep.formatErrors s!"{declNm}"}"
    for (c, _) in rep.implementedByDecls do
      unless c.getRoot == `Std do
        throwError "unexpected non-Std @[implemented_by] {c} in {declNm}"
  let env := (← Lean.getEnv).setExporting false
  let ir? := findInterpRealization? env
    ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmUnit
  unless ir? == some ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaInterpReal do
    throwError "findInterpRealization? failed for shippedAriscaWasmUnit: got {ir?}"

/-! ## 3. Live Tier-0 `.interp` Execution Smoke Tests (`425` Functions) -/

def shippedFm : FlatModule :=
  FlatModule.ofModule shippedAriscaWasmUnit.mod

#guard
  match (interpFlatCallBA shippedFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap)
      #[ByteArray.mk nvMiterProgBytes.toArray] 200000).toCallResult with
  | .ok obs => obs.rc == 20#64 && obs.outs.isEmpty
  | _ => false

#guard
  match (interpFlatCallBA shippedFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap)
      #[ByteArray.mk #[0, 1, 2, 3]] 200000).toCallResult with
  | .ok obs => obs.rc == 0#64 && obs.outs.isEmpty
  | _ => false

#guard
  match (interpFlatCallBA shippedFm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi 4096 tier0WorkCap)
      #[ByteArray.mk nvMiterProgBytes.toArray] 200000).toCallResult with
  | .ok obs => obs.rc == 3#64 && obs.outs.isEmpty
  | _ => false

end LeanQbeTest.T.NativeAriscaWasmShippedTest
