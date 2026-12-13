/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS00
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS01
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS02
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS03
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS04
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS05

/-! # Concatenated Amd64 Oracle Hints for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestHints

open LeanQbe.T LeanQbe.T.Amd64

/-- Concatenated oracle hints aligned 1-to-1 with `GuestEmit.fns`. -/
@[expose] def hints : List x64Isa.Hints :=
  WasmGuestS00.hints ++
  WasmGuestS01.hints ++
  WasmGuestS02.hints ++
  WasmGuestS03.hints ++
  WasmGuestS04.hints ++
  WasmGuestS05.hints

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestHints
