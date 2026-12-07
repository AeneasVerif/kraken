/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS00
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS01
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS02
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS03
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS04
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS05
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS06
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS07
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS08
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS09
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS10
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS11
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS12
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS13
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS14
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS15
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS16
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS17
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS18
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS19
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS20
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS21
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS22
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS23
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS24
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS25

/-! # Concatenated Arm64 Oracle Hints for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestHints

open LeanQbe.T LeanQbe.T.Arm64

/-- Concatenated oracle hints aligned 1-to-1 with `GuestEmit.fns`. -/
@[expose] def hints : List armIsa.Hints :=
  WasmGuestS00.hints ++
  WasmGuestS01.hints ++
  WasmGuestS02.hints ++
  WasmGuestS03.hints ++
  WasmGuestS04.hints ++
  WasmGuestS05.hints ++
  WasmGuestS06.hints ++
  WasmGuestS07.hints ++
  WasmGuestS08.hints ++
  WasmGuestS09.hints ++
  WasmGuestS10.hints ++
  WasmGuestS11.hints ++
  WasmGuestS12.hints ++
  WasmGuestS13.hints ++
  WasmGuestS14.hints ++
  WasmGuestS15.hints ++
  WasmGuestS16.hints ++
  WasmGuestS17.hints ++
  WasmGuestS18.hints ++
  WasmGuestS19.hints ++
  WasmGuestS20.hints ++
  WasmGuestS21.hints ++
  WasmGuestS22.hints ++
  WasmGuestS23.hints ++
  WasmGuestS24.hints ++
  WasmGuestS25.hints

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestHints
