/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.PrintCpp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
meta import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
meta import LeanQbe.T.Examples.Vibesat.Src.Search
meta import LeanQbe.T.Examples.Vibesat.Src.Full
meta import LeanQbe.T.PrintCpp

/-!
# Arch-Free Axiom Audit, Wasm Validation & Host Linking Tests (`WasmVibesatPilotTest`)

Verifies:
1. `validXorGaussWasmBytes` and `hostileXorGaussWasmBytes` decode, validate, normalize,
   and lower to well-formed `LeanQbe.T.Module`s (`validLoweredRes`, `hostileLoweredRes`).
2. `topoSortFns` produces acyclic callees-first Wasm guest functions without losing any fn.
3. `vibesatHostModule` (`checkAcyclic == true`, unique names, `vibesat_wasm_extern` extern)
   and closed `vibesatAllModule` (`checkAcyclic == true`, `0` externs, `0` exits).
4. `ppTModule` prints C++ cleanly for `vibesatHostModule` and `vibesatAllModule`.
5. Kernel `#print axioms` audit (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmVibesatPilotTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src

private def checkGuestRes (res : Except String (WModule × Module)) : Bool :=
  match res with
  | .error _ => false
  | .ok (wm, qm) =>
    let sorted := Full.topoSortFns qm.fns
    validateModule wm &&
    !qm.fns.isEmpty &&
    sorted.length == qm.fns.length &&
    (sorted.map Fn.name).eraseDups.length == sorted.length &&
    ({ qm with fns := sorted } : Module).checkAcyclic

#guard checkGuestRes validLoweredRes
#guard checkGuestRes hostileLoweredRes

#guard match validLoweredRes with
  | .ok (_, qm) => qm.fns.any (fun f => f.name == "vibesat_wasm_xorgauss")
  | .error _ => false

#guard match hostileLoweredRes with
  | .ok (_, qm) => qm.fns.any (fun f => f.name == "vibesat_wasm_xorgauss")
  | .error _ => false

#guard (Full.vibesatHostModule.fns.map Fn.name).eraseDups.length ==
  Full.vibesatHostModule.fns.length
#guard Full.vibesatHostModule.checkAcyclic
#guard Full.vibesatHostModule.externs == [XorGaussWasm.vibesat_wasm_extern]
#guard Full.vibesatHostModule.exits.isEmpty

#guard Full.vibesatAllModule?.isOk
#guard (Full.vibesatAllModule.fns.map Fn.name).eraseDups.length ==
  Full.vibesatAllModule.fns.length
#guard Full.vibesatAllModule.checkAcyclic
#guard Full.vibesatAllModule.externs.isEmpty
#guard Full.vibesatAllModule.exits.isEmpty

#guard Full.vibesatHostModule.fns.any (fun f => f.name == "vibesat_xorgauss_wasm")
#guard Full.vibesatHostModule.fns.any (fun f => f.name == "vibesat_xorgauss_wasm_fuel")
#guard Full.vibesatHostModule.fns.any (fun f => f.name == "vibesat_solve_bytes")
#guard Full.vibesatHostModule.fns.any (fun f => f.name == "vibesat_solve_bytes_wasm")

#guard (ppTModule Full.vibesatHostModule).isOk
#guard (ppTModule Full.vibesatAllModule).isOk

theorem valid_wasm_ok {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) :
    validateModule wm = true ∧ mod = lowerModule wm :=
  valid_decodeNormalizeAndLowerWasm_ok h

theorem hostile_wasm_ok {wm : WModule} {mod : Module}
    (h : hostileLoweredRes = .ok (wm, mod)) :
    validateModule wm = true ∧ mod = lowerModule wm :=
  hostile_decodeNormalizeAndLowerWasm_ok h

theorem valid_wasm_semScc {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  valid_decodeNormalizeAndLowerWasm_semScc h Γext

theorem host_wf : ∀ f ∈ Full.vibesatHostModule.fns, f.Wf :=
  Full.vibesatHostModule_wf

theorem xorgauss_wf : ∀ f ∈ XorGaussWasm.fns, f.Wf :=
  XorGaussWasm.fns_wf

theorem search_wf : ∀ f ∈ Search.fns, f.Wf :=
  Search.fns_wf

theorem link_wf {gs : List Fn} (hg : ∀ f ∈ gs, f.Wf) :
    ∀ f ∈ (Full.linkGuestWithHost gs).fns, f.Wf :=
  Full.linkGuestWithHost_wf hg

end LeanQbeTest.T.WasmVibesatPilotTest

#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.valid_wasm_ok
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.hostile_wasm_ok
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.valid_wasm_semScc
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.host_wf
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.xorgauss_wf
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.search_wf
#assert_std3 LeanQbeTest.T.WasmVibesatPilotTest.link_wf
