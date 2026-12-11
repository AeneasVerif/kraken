/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWmMeta
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS00
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS01
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS02
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS03
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS04
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS05
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS06
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS07
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS08
import LeanQbe.T.FlatLemmas

/-! # Validated Core `WModule` for `arisca_certgen_cpp.wasm` (`Arisca.Build.GuestWm`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWm

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca.Build.GuestWmMeta

@[expose] def guestWmTypes : List WFuncTy := GuestWmMeta.guestWmTypes

@[expose] def guestWmFuncs : List WFunc :=
  GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02
  ++ GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05
  ++ GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08

/-- Validated core `WModule` for `arisca_certgen_cpp.wasm`. -/
@[expose] def guestWm : WModule where
  types := guestWmTypes
  funcs := guestWmFuncs
  memory := some ⟨17, none⟩
  globals := []

/-- Exported AIG solver `WFunc` inside `guestWm`. -/
abbrev guestWmEntryWf : WFunc := GuestWmS44.wf_306

/-- Kernel-checked Wasm SFI validation of `guestWm`. -/
theorem guestWm_valid : validateModule guestWm = true := by
  have hpre :
      ((guestWm.globals.all (fun g => !g.mut_) && validateMemory guestWm.memory &&
        validateDataSegs guestWm.memory guestWm.dataSegs &&
        (decide (guestWm.auxBytes ≤ 2 ^ 32) &&
          validateAuxInits guestWm.auxBytes guestWm.auxInits) &&
        distinctNames (guestWm.funcs.map (·.name)))) = true := by
    t_kernel_rfl
  have hres : resolveModuleFnTypes guestWm = some guestWmFnTypes := by
    t_kernel_rfl
  have hall : guestWm.funcs.all (validateFunc guestWm guestWmFnTypes) = true := by
    change (GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02 ++
      GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05 ++
      GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08).all
        (validateFunc guestWmMeta guestWmFnTypes) = true
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨GuestWmWasmS00.shardValidS00, GuestWmWasmS01.shardValidS01⟩,
      GuestWmWasmS02.shardValidS02⟩, GuestWmWasmS03.shardValidS03⟩,
      GuestWmWasmS04.shardValidS04⟩, GuestWmWasmS05.shardValidS05⟩,
      GuestWmWasmS06.shardValidS06⟩, GuestWmWasmS07.shardValidS07⟩,
      GuestWmWasmS08.shardValidS08⟩
  dsimp only [validateModule]
  rw [hres]
  dsimp only
  simp only [hpre, hall, Bool.true_and]

/-- `guestWmEntryWf` belongs to `guestWm.funcs`. -/
theorem guestWmEntryWf_mem : guestWmEntryWf ∈ guestWm.funcs := by
  rw [guestWm, guestWmFuncs]
  refine List.mem_append_right _ ?_
  simp [GuestWmWasmS08.funcsS08]

/-- `guestWmEntryWf` exports `"arisca_wasm_solve_aig"`. -/
theorem guestWmEntryWf_name : guestWmEntryWf.name = "arisca_wasm_solve_aig" := rfl

/-- `guestWm` declares a linear memory. -/
theorem guestWm_mem_isSome : guestWm.memory.isSome = true := rfl

/-- `guestWmEntryWf` has ABI signature `[.i32, .i32, .i32] → [.i32]`. -/
theorem guestWmEntryWf_type :
    ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩ := rfl

/-- `guestWm` uses zero auxiliary runtime bytes. -/
theorem guestWm_auxBytes : guestWm.auxBytes = 0 := rfl

/-- `guestWm.funcs` contains `310` functions. -/
theorem guestWm_funcs_length : guestWm.funcs.length = 310 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Arisca.Build.GuestWm
