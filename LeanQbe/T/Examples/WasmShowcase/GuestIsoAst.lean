module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Examples.WasmShowcase.GuestAst

/-! # Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 8) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.WasmShowcase

open LeanQbe.T.Wasm

@[expose] public section

def lz4IsoCoreFn0 : WFunc := mkLz4CompressFn true
def lz4IsoCoreFn1 : WFunc := mkLz4DecompressFn true
def lz4IsoCoreFn2 : WFunc := mkLz4DecompressHostileFn true
def lz4IsoCoreFn3 : WFunc := mkLz4Crc32Fn true
def lz4IsoCoreFn4 : WFunc := mkLz4RoundtripFn true

def lz4IsoCoreTypes : List WFuncTy :=
  [⟨[.i32, .i32, .i32, .i32], [.i32]⟩,
   ⟨[.i32, .i32], [.i32]⟩]

def lz4IsoCoreWm : WModule :=
  { types := lz4IsoCoreTypes
    funcs := [lz4IsoCoreFn0, lz4IsoCoreFn1, lz4IsoCoreFn2, lz4IsoCoreFn3, lz4IsoCoreFn4]
    memory := some { initPages := 8, maxPages := none }
    globals := []
    auxBytes := 8
    auxInits := [(0, .i32, 0x9000#64)] }

end

end LeanQbe.T.Examples.WasmShowcase
