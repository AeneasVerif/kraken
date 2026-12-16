/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3WpElab
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
import LeanQbe.T.Wasm.LowerOpsDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# `@[qbe_ops_det]` Registration for `shippedAriscaWasmUnit` (`AriscaWasmShippedDet`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) registration of `shippedAriscaWasmUnit_opsDet`
(`425` fns: `310` C++20 Wasm guest via `Wasm.lowerModule_opsDet_mem` + `115` bitblast/ARiSCA host,
zero kernel reduction of the `310`-fn Wasm guest), plus canonical monomorphic `shippedAriscaWasmMod`
so the in-kernel PHOAS JIT bridge shares a single cache key across all files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmShippedDet

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Native.AriscaWasmShipped
  (shippedAriscaWasmUnit guestTopoOrigMod guestTopoOrigMod_sub)
open LeanQbe.T.Examples.Arisca.Build.GuestWm (guestWm)
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver (baNativeHostMod baNativeHostMod_wf)

/-- Canonical monomorphic `Module` constant for `shippedAriscaWasmUnit.mod` (`425` fns). -/
@[expose] public def shippedAriscaWasmMod : Module :=
  shippedAriscaWasmUnit.mod

private theorem baNativeHostMod_opsDet : baNativeHostMod.opsDet = true :=
  Module.opsDet_of_exprOpsDet baNativeHostMod_wf (by t_kernel_rfl)

/-- `shippedAriscaWasmUnit.mod` (`425` fns) satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det shippedAriscaWasmUnit]
public theorem shippedAriscaWasmUnit_opsDet : shippedAriscaWasmMod.opsDet = true := by
  have hGuest : guestTopoOrigMod.opsDet = true :=
    List.all_eq_true.mpr fun fn hfn =>
      lowerModule_opsDet_mem guestWm fn (guestTopoOrigMod_sub fn hfn)
  have hHost : baNativeHostMod.opsDet = true := baNativeHostMod_opsDet
  change (guestTopoOrigMod.fns ++ baNativeHostMod.fns).all Fn.opsDet = true
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨hGuest, hHost⟩

/-- `shippedAriscaWasmUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance shippedAriscaWasmUnit_noStackAlloc :
    ModuleNoStackAlloc shippedAriscaWasmUnit.mod :=
  ModuleNoStackAlloc.of_opsDet shippedAriscaWasmUnit_opsDet

#assert_std3 shippedAriscaWasmUnit_opsDet
#assert_std3 shippedAriscaWasmUnit_noStackAlloc

end LeanQbe.T.Examples.Native.AriscaWasmShippedDet
