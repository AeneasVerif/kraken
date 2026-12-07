/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS00
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS01
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS02
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS03
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS04
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS05
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS06
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS07
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS08
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS09
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS10
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS11
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS12
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS13
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS14
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS15
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS16
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS17
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS18
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS19
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS20
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS21
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS22
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS23
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS24
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS25
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS26
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS27
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS28
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS29
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS30
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS31
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS32
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS33
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS34
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS35
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS36
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS37
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS38
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS39
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS40
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS41
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS42
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS43
public import LeanQbe.T.Examples.Arisca.Build.GuestWmS44
import LeanQbe.T.FlatLemmas

/-! # Validated Core `WModule` for `arisca_certgen_cpp.wasm` (`Arisca.Build.GuestWm`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWm

open LeanQbe.T LeanQbe.T.Wasm

@[expose] def guestWmTypes : List WFuncTy := [⟨[], []⟩, ⟨[.i32], [.i32]⟩,
  ⟨[.i32, .i32, .i32, .i32], []⟩, ⟨[.i32, .i32, .i32, .i32], [.i32]⟩, ⟨[.i32, .i32], []⟩,
  ⟨[.i32, .i32, .i32], []⟩, ⟨[.i32, .i32], [.i32]⟩, ⟨[.i32, .i32, .i32], [.i32]⟩, ⟨[.i32], []⟩,
  ⟨[.i32, .i32, .i64, .i32], []⟩, ⟨[.i32, .i32, .i64], []⟩, ⟨[.i32, .i32, .i32, .i64], []⟩,
  ⟨[.i32, .i32, .i64, .i64], []⟩, ⟨[.i32, .i64, .i64, .i32], []⟩, ⟨[], [.i32]⟩]

@[expose] def guestWmFuncs : List WFunc :=
  GuestWmS00.funcsS00 ++ GuestWmS01.funcsS01 ++ GuestWmS02.funcsS02 ++ GuestWmS03.funcsS03
  ++ GuestWmS04.funcsS04 ++ GuestWmS05.funcsS05 ++ GuestWmS06.funcsS06 ++ GuestWmS07.funcsS07
  ++ GuestWmS08.funcsS08 ++ GuestWmS09.funcsS09 ++ GuestWmS10.funcsS10 ++ GuestWmS11.funcsS11
  ++ GuestWmS12.funcsS12 ++ GuestWmS13.funcsS13 ++ GuestWmS14.funcsS14 ++ GuestWmS15.funcsS15
  ++ GuestWmS16.funcsS16 ++ GuestWmS17.funcsS17 ++ GuestWmS18.funcsS18 ++ GuestWmS19.funcsS19
  ++ GuestWmS20.funcsS20 ++ GuestWmS21.funcsS21 ++ GuestWmS22.funcsS22 ++ GuestWmS23.funcsS23
  ++ GuestWmS24.funcsS24 ++ GuestWmS25.funcsS25 ++ GuestWmS26.funcsS26 ++ GuestWmS27.funcsS27
  ++ GuestWmS28.funcsS28 ++ GuestWmS29.funcsS29 ++ GuestWmS30.funcsS30 ++ GuestWmS31.funcsS31
  ++ GuestWmS32.funcsS32 ++ GuestWmS33.funcsS33 ++ GuestWmS34.funcsS34 ++ GuestWmS35.funcsS35
  ++ GuestWmS36.funcsS36 ++ GuestWmS37.funcsS37 ++ GuestWmS38.funcsS38 ++ GuestWmS39.funcsS39
  ++ GuestWmS40.funcsS40 ++ GuestWmS41.funcsS41 ++ GuestWmS42.funcsS42 ++ GuestWmS43.funcsS43
  ++ GuestWmS44.funcsS44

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
  t_kernel_rfl

/-- `guestWmEntryWf` belongs to `guestWm.funcs`. -/
theorem guestWmEntryWf_mem : guestWmEntryWf ∈ guestWm.funcs := by
  rw [guestWm, guestWmFuncs]
  refine List.mem_append_right _ ?_
  simp [GuestWmS44.funcsS44]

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
