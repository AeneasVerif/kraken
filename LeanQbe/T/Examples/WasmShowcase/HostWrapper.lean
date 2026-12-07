/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Notation
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.WasmShowcase.GuestAst
public import LeanQbe.T.Examples.WasmShowcase.GuestIsoAst
public import LeanQbe.T.Examples.FastInterp.Kit

/-!
# Host Wrappers & Closed Modules for Freestanding LZ4 Wasm32 Guest

Pure definitions (`0` theorems, M1-clean, `0` ISA/`*Lemmas*`/`Proof` imports):
- `lz4TopoOrder`, `lz4TopoMod`: callee-first topologically ordered lowered LZ4 Wasm module
  (`auxBytes = 0`).
- `lz4IsoTopoOrder`, `lz4IsoTopoMod`: callee-first topologically ordered isolated-aux module
  (`auxBytes = 8`).
- `lz4Sfi*`: thin 6-arg SysV-C-ABI host wrappers packing `(status << 32) | res` into `i64`.
- `lz4ClosedMod`: closed verified module (`lz4TopoMod ++ lz4HostMod`, `0` externs, `0` exits).
- `lz4FiFn`, `lz4FiMod`: canonical 6-arg base-0 FastInterp wrapper for `Pack64` execution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.WasmShowcase

open LeanQbe.T
open LeanQbe.T.Wasm

@[expose] public section

/-! ## 1. Topological Ordering of Lowered Wasm Modules -/

/-- Callee-first topological permutation over `lz4CoreWm.funcs` (`6` functions). -/
def lz4TopoOrder : List Nat :=
  [0, 1, 2, 3, 4, 5]

/-- Alternate valid callee-first topological permutation placing `lz4_roundtrip_check` (5)
before `lz4_decompress_hostile` (3). -/
def lz4TopoAltOrder : List Nat :=
  [0, 1, 2, 4, 5, 3]

/-- Callee-first topological permutation over `lz4IsoCoreWm.funcs` (`5` functions). -/
def lz4IsoTopoOrder : List Nat :=
  [0, 1, 2, 3, 4]

/-- Lowered `6`-function QBE `Module` for `lz4CoreWm` (`auxBytes = 0`) in topological order. -/
def lz4TopoMod : Module where
  fns := (lz4TopoOrder.filterMap (fun i => lz4CoreWm.funcs[i]?)).map (lowerFn lz4CoreWm)
  externs := []
  exits := []

/-- Lowered `5`-function QBE `Module` for `lz4IsoCoreWm` (`auxBytes = 8`) in topological order. -/
def lz4IsoTopoMod : Module where
  fns := (lz4IsoTopoOrder.filterMap (fun i => lz4IsoCoreWm.funcs[i]?)).map (lowerFn lz4IsoCoreWm)
  externs := []
  exits := []

/-! ## 2. SysV C-ABI Host Wrappers & Closed Module (`lz4ClosedMod`) -/

/-- Host wrapper calling Wasm `lz4_compress_block` and packing `(status << 32) | res`. -/
def lz4SfiCompressFn : Fn :=
  tqbe $lz4_sfi_compress(%vm:l, %fuel:l, %src:w, %slen:w, %dst:w, %dcap:w) -> l {
    %st:w, %rf:l, %res:w = call $lz4_compress_block(%vm, %fuel, %src, %slen, %dst, %dcap)
    %stu =l extuw %st
    %hi =l shl %stu, 32
    %lo =l extuw %res
    %out =l or %hi, %lo
    ret %out
  }

/-- Host wrapper calling Wasm `lz4_decompress_block` and packing `(status << 32) | res`. -/
def lz4SfiDecompressFn : Fn :=
  tqbe $lz4_sfi_decompress(%vm:l, %fuel:l, %src:w, %slen:w, %dst:w, %dcap:w) -> l {
    %st:w, %rf:l, %res:w = call $lz4_decompress_block(%vm, %fuel, %src, %slen, %dst, %dcap)
    %stu =l extuw %st
    %hi =l shl %stu, 32
    %lo =l extuw %res
    %out =l or %hi, %lo
    ret %out
  }

/-- Host wrapper calling Wasm `lz4_decompress_hostile` and packing `(status << 32) | res`. -/
def lz4SfiDecompressHostileFn : Fn :=
  tqbe $lz4_sfi_decompress_hostile(%vm:l, %fuel:l, %src:w, %slen:w, %dst:w, %dcap:w) -> l {
    %st:w, %rf:l, %res:w = call $lz4_decompress_hostile(%vm, %fuel, %src, %slen, %dst, %dcap)
    %stu =l extuw %st
    %hi =l shl %stu, 32
    %lo =l extuw %res
    %out =l or %hi, %lo
    ret %out
  }

/-- Host wrapper calling Wasm `lz4_crc32` and packing `(status << 32) | res`. -/
def lz4SfiCrc32Fn : Fn :=
  tqbe $lz4_sfi_crc32(%vm:l, %fuel:l, %buf:w, %len:w) -> l {
    %st:w, %rf:l, %res:w = call $lz4_crc32(%vm, %fuel, %buf, %len)
    %stu =l extuw %st
    %hi =l shl %stu, 32
    %lo =l extuw %res
    %out =l or %hi, %lo
    ret %out
  }

/-- Host wrapper calling Wasm `lz4_roundtrip_check` and packing `(status << 32) | res`. -/
def lz4SfiRoundtripFn : Fn :=
  tqbe $lz4_sfi_roundtrip(%vm:l, %fuel:l, %src:w, %slen:w, %tmp:w, %tcap:w) -> l {
    %st:w, %rf:l, %res:w = call $lz4_roundtrip_check(%vm, %fuel, %src, %slen, %tmp, %tcap)
    %stu =l extuw %st
    %hi =l shl %stu, 32
    %lo =l extuw %res
    %out =l or %hi, %lo
    ret %out
  }

/-- List of the `5` C-ABI host wrapper functions. -/
def lz4HostFns : List Fn :=
  [ lz4SfiCompressFn, lz4SfiDecompressFn, lz4SfiDecompressHostileFn,
    lz4SfiCrc32Fn, lz4SfiRoundtripFn ]

/-- Wasm guest extern signatures referenced by `lz4HostMod`. -/
def lz4GuestExterns : List Extern :=
  [ ⟨"lz4_compress_block", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩,
    ⟨"lz4_decompress_block", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩,
    ⟨"lz4_decompress_hostile", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩,
    ⟨"lz4_crc32", [i64, i64, i32, i32], [i32, i64, i32]⟩,
    ⟨"lz4_roundtrip_check", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]⟩ ]

/-- Open host module wrapping the `5` Wasm guest entrypoints. -/
def lz4HostMod : Module where
  fns := lz4HostFns
  externs := lz4GuestExterns
  exits := []

/-- Closed `11`-function QBE module (`6` lowered Wasm + `5` host wrappers, `0` externs/exits). -/
def lz4ClosedMod : Module where
  fns := lz4TopoMod.fns ++ lz4HostFns
  externs := []
  exits := []

/-! ## 3. Canonical Base-0 FastInterp Wrapper (`lz4_fi` / `lz4FiMod`) -/

/-- Fixed `48`-byte header size for `lz4_fi`:
`[op, fuel, src_off, dst_off, dst_cap, copy_off]` (`6 × u64`). -/
def lz4FiHdrBytes : Nat := 48

/-- Encode a `48`-byte `lz4_fi` header followed by `payload`. -/
def mkLz4FiInput (op fuel srcOff dstOff dstCap copyOff : UInt64)
    (payload : ByteArray) : ByteArray :=
  let h :=
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE op ++
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE fuel ++
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE srcOff ++
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE dstOff ++
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE dstCap ++
    LeanQbe.T.Examples.FastInterp.fiEncodeU64LE copyOff
  ByteArray.mk h.toArray ++ payload

/-- Base-0 6-argument FastInterp entrypoint executing any of the 5 Wasm LZ4 operations inside
a 64-byte-aligned `[wmem, wmem + mc)` sandbox carved inside `[po, po + n)`.
Returns `0x0000000300000000` on malformed FastInterp envelope, or `(status << 32) | res`. -/
def lz4FiFn : Fn :=
  tqbe $lz4_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 48
    jnz %short, { ret 0x300000000 }, {
      %po63 =l add %po, 63
      %w =l and %po63, -64
      %ovw =b cultl %w, %po
      jnz %ovw, { ret 0x300000000 }, {
        %pad =l sub %w, %po
        %badpad =b cugtl %pad, %n
        jnz %badpad, { ret 0x300000000 }, {
          %avail =l sub %n, %pad
          %small =b cultl %avail, 65600
          jnz %small, { ret 0x300000000 }, {
            %mb =l add %w, 64
            %mc0 =l sub %avail, 64
            %big =b cugtl %mc0, 0x10000000
            %mc =l select %big, 0x10000000, %mc0
            store l %mb, %w
            %w8 =l add %w, 8
            store l %mc, %w8
            %w16 =l add %w, 16
            store l %mc, %w16
            %op =l load %p1
            %p1_8 =l add %p1, 8
            %fuel =l load %p1_8
            %p1_16 =l add %p1, 16
            %src0 =l load %p1_16
            %p1_24 =l add %p1, 24
            %dst0 =l load %p1_24
            %p1_32 =l add %p1, 32
            %dcap0 =l load %p1_32
            %p1_40 =l add %p1, 40
            %cpy0 =l load %p1_40
            %zsrc =b ceql %src0, 0
            %src =l select %zsrc, 65536, %src0
            %zdst =b ceql %dst0, 0
            %dst =l select %zdst, 196608, %dst0
            %zdcap =b ceql %dcap0, 0
            %isrt =b ceql %op, 4
            %defcap =l select %isrt, 200000, 70000
            %dcap =l select %zdcap, %defcap, %dcap0
            %zcpy =b ceql %cpy0, 0
            %cpy =l select %zcpy, 65536, %cpy0
            %plen =l sub %len1, 48
            %pbig =b cugtl %plen, 0x10000000
            jnz %pbig, { ret 0x300000000 }, {
              %cpybad1 =b cugtl %cpy, %mc
              jnz %cpybad1, { ret 0x300000000 }, {
                %rem_mc =l sub %mc, %cpy
                %cpybad2 =b cugtl %plen, %rem_mc
                jnz %cpybad2, { ret 0x300000000 }, {
                  %src_base =l add %p1, 48
                  %dst_base =l add %mb, %cpy
                  loop @cp(%i:l = 0) {
                    %done =b cugel %i, %plen
                    jnz %done, {
                      %src32 =w trunc %src
                      %plen32 =w trunc %plen
                      %dst32 =w trunc %dst
                      %dcap32 =w trunc %dcap
                      switch %op {
                        0 => {
                          %r0 =l call $lz4_sfi_compress(
                            %w, %fuel, %src32, %plen32, %dst32, %dcap32)
                          ret %r0
                        }
                        1 => {
                          %r1 =l call $lz4_sfi_decompress(
                            %w, %fuel, %src32, %plen32, %dst32, %dcap32)
                          ret %r1
                        }
                        2 => {
                          %r2 =l call $lz4_sfi_decompress_hostile(
                            %w, %fuel, %src32, %plen32, %dst32, %dcap32)
                          ret %r2
                        }
                        3 => {
                          %r3 =l call $lz4_sfi_crc32(%w, %fuel, %src32, %plen32)
                          ret %r3
                        }
                        4 => {
                          %r4 =l call $lz4_sfi_roundtrip(
                            %w, %fuel, %src32, %plen32, %dst32, %dcap32)
                          ret %r4
                        }
                        _ => { ret 0x300000000 }
                      }
                    }, {
                      %sa =l add %src_base, %i
                      %b =i8 load %sa
                      %da =l add %dst_base, %i
                      store i8 %b, %da
                      %i1 =l add %i, 1
                      continue @cp(%i1)
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

/-- Closed `12`-function module combining `lz4ClosedMod` with `lz4_fi` for `FastInterp`. -/
def lz4FiMod : Module where
  fns := lz4ClosedMod.fns ++ [lz4FiFn]
  externs := []
  exits := []

end

end LeanQbe.T.Examples.WasmShowcase
