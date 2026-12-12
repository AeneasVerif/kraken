/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.BinaryProv

/-! # Metadata & Shared Bytecode Decode Helper for `arisca_certgen_cpp.wasm` (`GuestWmMeta`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmMeta

open LeanQbe.T LeanQbe.T.Wasm

/-- Type table of `arisca_certgen_cpp.wasm` (`15` function types). -/
@[expose] def guestWmTypes : List WFuncTy := [⟨[], []⟩, ⟨[.i32], [.i32]⟩,
  ⟨[.i32, .i32, .i32, .i32], []⟩, ⟨[.i32, .i32, .i32, .i32], [.i32]⟩, ⟨[.i32, .i32], []⟩,
  ⟨[.i32, .i32, .i32], []⟩, ⟨[.i32, .i32], [.i32]⟩, ⟨[.i32, .i32, .i32], [.i32]⟩, ⟨[.i32], []⟩,
  ⟨[.i32, .i32, .i64, .i32], []⟩, ⟨[.i32, .i32, .i64], []⟩, ⟨[.i32, .i32, .i32, .i64], []⟩,
  ⟨[.i32, .i32, .i64, .i64], []⟩, ⟨[.i32, .i64, .i64, .i32], []⟩, ⟨[], [.i32]⟩]

@[expose] def guestWmFnTypeIdxs : List Nat := [0, 1, 2, 3, 4, 5, 5, 5, 2, 4, 2, 3, 2, 2, 4, 2, 5,
  6, 5, 6, 2, 5, 2, 2, 2, 2, 4, 2, 4, 2, 4, 2, 2, 4, 4, 5, 5, 2, 5, 6, 4, 2, 2, 3, 5, 3, 7, 2, 2,
  2, 2, 2, 2, 4, 4, 2, 5, 4, 5, 2, 3, 4, 2, 2, 5, 2, 3, 4, 2, 5, 3, 2, 5, 4, 4, 5, 4, 4, 4, 4, 8,
  5, 5, 4, 9, 7, 9, 4, 4, 5, 5, 4, 4, 6, 4, 5, 4, 4, 6, 6, 4, 10, 4, 2, 4, 7, 2, 4, 4, 3, 5, 6,
  4, 4, 4, 8, 2, 2, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 2, 4, 5, 8, 8, 1, 2, 3, 4, 3,
  4, 2, 2, 4, 4, 6, 2, 5, 5, 2, 5, 2, 5, 4, 4, 4, 4, 2, 5, 4, 2, 2, 2, 1, 1, 2, 2, 4, 4, 6, 5, 6,
  5, 11, 5, 2, 2, 4, 6, 12, 2, 2, 5, 2, 2, 6, 6, 5, 3, 5, 1, 1, 4, 5, 5, 2, 2, 5, 5, 5, 2, 7, 4,
  2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 4, 1, 6, 4, 2, 2, 2, 1, 2, 2, 2, 6, 2, 5, 5, 4, 2, 6, 1, 2, 6, 2,
  2, 2, 4, 5, 2, 2, 2, 4, 5, 6, 2, 5, 3, 2, 2, 5, 2, 5, 5, 4, 2, 2, 2, 5, 2, 5, 2, 2, 2, 6, 4, 3,
  2, 5, 2, 5, 2, 7, 5, 6, 4, 1, 1, 5, 6, 3, 2, 5, 5, 5, 1, 1, 1, 8, 4, 1, 8, 7, 13, 7, 7, 7, 3,
  8, 6, 8, 14, 7, 4, 4, 1]

/-- Resolved `WFuncTy` for each of the `310` functions in `arisca_certgen_cpp.wasm`. -/
@[expose] def guestWmFnTypes : List WFuncTy :=
  guestWmFnTypeIdxs.map (fun i => guestWmTypes[i]!)

/-- Metadata-only core `WModule` shell shared by per-shard `validateFunc` proofs. -/
@[expose] def guestWmMeta : WModule where
  types := guestWmTypes
  funcs := []
  memory := some ⟨17, none⟩
  globals := []

/-- Materialize a `WFunc` from its static `(name, typeIdx)` metadata and encoded `CodeEntry`. -/
@[expose] def decodeWf (name : String) (typeIdx : Nat) (e : CodeEntry) : WFunc :=
  let decoded := (decodeFuncBodyL e.bodyLen e.bodyBytes).toOption.getD ([], [])
  { name := name, typeIdx := typeIdx, locals := decoded.1, body := decoded.2 }

/-- Derive `CodeEntry.Ok e (decodeWf name typeIdx e)` from a boolean kernel decode check. -/
theorem okOfDecode {e : CodeEntry} {name : String} {typeIdx : Nat}
    (hLen : decodeU32L e.lenBytes = .ok (UInt32.ofNat e.bodyLen, []))
    (hBytes : e.bodyBytes.length = e.bodyLen)
    (hBound : e.bodyLen < 2 ^ 32)
    (hDec : (match decodeFuncBodyL e.bodyLen e.bodyBytes with
      | .ok _ => true | .error _ => false) = true) :
    CodeEntry.Ok e (decodeWf name typeIdx e) := by
  refine ⟨hLen, hBytes, hBound, ?_⟩
  dsimp [decodeWf]
  cases h : decodeFuncBodyL e.bodyLen e.bodyBytes with
  | error _ => simp [h] at hDec
  | ok _ => rfl

end LeanQbe.T.Examples.Arisca.Build.GuestWmMeta
