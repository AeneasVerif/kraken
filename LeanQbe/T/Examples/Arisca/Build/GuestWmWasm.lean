/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.BinaryProv
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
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

/-!
# Kernel `.wasm` Binary Decode Provenance for `arisca_certgen_cpp.wasm` (`GuestWmWasm`)

Embeds the canonical `225273`-byte WebAssembly 1.0/2.0 binary (`guestWmWasmBytes`) for the
shipped `310`-function C++20 ARiSCA solver `GuestWm.guestWm` and proves directly in the Lean
kernel (`<= std3`, `0` sorry, `0` unsafe, `0` `native_decide`):
- `guestWm_decodeWasmBytes : decodeWasmBytes guestWmWasmBytes = .ok guestWm`
- `guestWm_decodeAndLowerWasm`: core `decodeAndLowerWasm` -> `(guestWm, lowerModule guestWm)`
- `guestWm_decodeNormalizeWasm : decodeNormalizeWasm coreNormCfg guestWmWasmBytes = .ok guestWm`
- `guestWm_decodeNormalizeAndLowerWasm`: normalizing decode+validate+lower equality
- `guestWm_decodeNormalizeAndLowerWasm_semScc`: universal `Env.semScc` SFI safety from raw bytes
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca.Build.GuestWm

@[expose] def guestWmSec1Len : List UInt8 := [0x5a]
@[expose] def guestWmSec1Payload : List UInt8 := [0xf, 0x60, 0x0, 0x0, 0x60, 0x1, 0x7f, 0x1, 0x7f,
  0x60, 0x4, 0x7f, 0x7f, 0x7f, 0x7f, 0x0, 0x60, 0x4, 0x7f, 0x7f, 0x7f, 0x7f, 0x1, 0x7f, 0x60, 0x2,
  0x7f, 0x7f, 0x0, 0x60, 0x3, 0x7f, 0x7f, 0x7f, 0x0, 0x60, 0x2, 0x7f, 0x7f, 0x1, 0x7f, 0x60, 0x3,
  0x7f, 0x7f, 0x7f, 0x1, 0x7f, 0x60, 0x1, 0x7f, 0x0, 0x60, 0x4, 0x7f, 0x7f, 0x7e, 0x7f, 0x0, 0x60,
  0x3, 0x7f, 0x7f, 0x7e, 0x0, 0x60, 0x4, 0x7f, 0x7f, 0x7f, 0x7e, 0x0, 0x60, 0x4, 0x7f, 0x7f, 0x7e,
  0x7e, 0x0, 0x60, 0x4, 0x7f, 0x7e, 0x7e, 0x7f, 0x0, 0x60, 0x0, 0x1, 0x7f]

@[expose] def guestWmSec3Len : List UInt8 := [0xb8, 0x2]
@[expose] def guestWmSec3Payload : List UInt8 := [0xb6, 0x2, 0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x5,
  0x5, 0x2, 0x4, 0x2, 0x3, 0x2, 0x2, 0x4, 0x2, 0x5, 0x6, 0x5, 0x6, 0x2, 0x5, 0x2, 0x2, 0x2, 0x2,
  0x4, 0x2, 0x4, 0x2, 0x4, 0x2, 0x2, 0x4, 0x4, 0x5, 0x5, 0x2, 0x5, 0x6, 0x4, 0x2, 0x2, 0x3, 0x5,
  0x3, 0x7, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x4, 0x4, 0x2, 0x5, 0x4, 0x5, 0x2, 0x3, 0x4, 0x2, 0x2,
  0x5, 0x2, 0x3, 0x4, 0x2, 0x5, 0x3, 0x2, 0x5, 0x4, 0x4, 0x5, 0x4, 0x4, 0x4, 0x4, 0x8, 0x5, 0x5,
  0x4, 0x9, 0x7, 0x9, 0x4, 0x4, 0x5, 0x5, 0x4, 0x4, 0x6, 0x4, 0x5, 0x4, 0x4, 0x6, 0x6, 0x4, 0xa,
  0x4, 0x2, 0x4, 0x7, 0x2, 0x4, 0x4, 0x3, 0x5, 0x6, 0x4, 0x4, 0x4, 0x8, 0x2, 0x2, 0x4, 0x4, 0x5,
  0x4, 0x4, 0x4, 0x4, 0x4, 0x5, 0x4, 0x5, 0x5, 0x5, 0x4, 0x5, 0x5, 0x2, 0x4, 0x5, 0x8, 0x8, 0x1,
  0x2, 0x3, 0x4, 0x3, 0x4, 0x2, 0x2, 0x4, 0x4, 0x6, 0x2, 0x5, 0x5, 0x2, 0x5, 0x2, 0x5, 0x4, 0x4,
  0x4, 0x4, 0x2, 0x5, 0x4, 0x2, 0x2, 0x2, 0x1, 0x1, 0x2, 0x2, 0x4, 0x4, 0x6, 0x5, 0x6, 0x5, 0xb,
  0x5, 0x2, 0x2, 0x4, 0x6, 0xc, 0x2, 0x2, 0x5, 0x2, 0x2, 0x6, 0x6, 0x5, 0x3, 0x5, 0x1, 0x1, 0x4,
  0x5, 0x5, 0x2, 0x2, 0x5, 0x5, 0x5, 0x2, 0x7, 0x4, 0x2, 0x2, 0x2, 0x3, 0x2, 0x2, 0x2, 0x2, 0x2,
  0x2, 0x4, 0x1, 0x6, 0x4, 0x2, 0x2, 0x2, 0x1, 0x2, 0x2, 0x2, 0x6, 0x2, 0x5, 0x5, 0x4, 0x2, 0x6,
  0x1, 0x2, 0x6, 0x2, 0x2, 0x2, 0x4, 0x5, 0x2, 0x2, 0x2, 0x4, 0x5, 0x6, 0x2, 0x5, 0x3, 0x2, 0x2,
  0x5, 0x2, 0x5, 0x5, 0x4, 0x2, 0x2, 0x2, 0x5, 0x2, 0x5, 0x2, 0x2, 0x2, 0x6, 0x4, 0x3, 0x2, 0x5,
  0x2, 0x5, 0x2, 0x7, 0x5, 0x6, 0x4, 0x1, 0x1, 0x5, 0x6, 0x3, 0x2, 0x5, 0x5, 0x5, 0x1, 0x1, 0x1,
  0x8, 0x4, 0x1, 0x8, 0x7, 0xd, 0x7, 0x7, 0x7, 0x3, 0x8, 0x6, 0x8, 0xe, 0x7, 0x4, 0x4, 0x1]

@[expose] def guestWmSec5Len : List UInt8 := [0x3]
@[expose] def guestWmSec5Payload : List UInt8 := [0x1, 0x0, 0x11]

@[expose] def guestWmSec7Len : List UInt8 := [0xdb, 0x22]
@[expose] def guestWmSec7Words : List Nat := [0x726f6d656d0602b7, 0x6e695f5f0b000279,
  0x617461645f7469, 0x665f6d7361770900, 0x6177090100305f6e, 0x315f6e665f6d73, 0x665f6d7361770902,
  0x6177090300325f6e, 0x335f6e665f6d73, 0x665f6d7361770904, 0x6177090500345f6e, 0x355f6e665f6d73,
  0x665f6d7361770906, 0x6177090700365f6e, 0x375f6e665f6d73, 0x665f6d7361770908,
  0x6177090900385f6e, 0x395f6e665f6d73, 0x665f6d7361770a0a, 0x770a0b0030315f6e,
  0x315f6e665f6d7361, 0x6d7361770a0c0031, 0xd0032315f6e665f, 0x6e665f6d7361770a,
  0x61770a0e0033315f, 0x34315f6e665f6d73, 0x5f6d7361770a0f00, 0xa100035315f6e66,
  0x5f6e665f6d736177, 0x7361770a11003631, 0x37315f6e665f6d, 0x665f6d7361770a12,
  0x770a130038315f6e, 0x315f6e665f6d7361, 0x6d7361770a140039, 0x150030325f6e665f,
  0x6e665f6d7361770a, 0x61770a160031325f, 0x32325f6e665f6d73, 0x5f6d7361770a1700,
  0xa180033325f6e66, 0x5f6e665f6d736177, 0x7361770a19003432, 0x35325f6e665f6d, 0x665f6d7361770a1a,
  0x770a1b0036325f6e, 0x325f6e665f6d7361, 0x6d7361770a1c0037, 0x1d0038325f6e665f,
  0x6e665f6d7361770a, 0x61770a1e0039325f, 0x30335f6e665f6d73, 0x5f6d7361770a1f00,
  0xa200031335f6e66, 0x5f6e665f6d736177, 0x7361770a21003233, 0x33335f6e665f6d, 0x665f6d7361770a22,
  0x770a230034335f6e, 0x335f6e665f6d7361, 0x6d7361770a240035, 0x250036335f6e665f,
  0x6e665f6d7361770a, 0x61770a260037335f, 0x38335f6e665f6d73, 0x5f6d7361770a2700,
  0xa280039335f6e66, 0x5f6e665f6d736177, 0x7361770a29003034, 0x31345f6e665f6d, 0x665f6d7361770a2a,
  0x770a2b0032345f6e, 0x345f6e665f6d7361, 0x6d7361770a2c0033, 0x2d0034345f6e665f,
  0x6e665f6d7361770a, 0x61770a2e0035345f, 0x36345f6e665f6d73, 0x5f6d7361770a2f00,
  0xa300037345f6e66, 0x5f6e665f6d736177, 0x7361770a31003834, 0x39345f6e665f6d, 0x665f6d7361770a32,
  0x770a330030355f6e, 0x355f6e665f6d7361, 0x6d7361770a340031, 0x350032355f6e665f,
  0x6e665f6d7361770a, 0x61770a360033355f, 0x34355f6e665f6d73, 0x5f6d7361770a3700,
  0xa380035355f6e66, 0x5f6e665f6d736177, 0x7361770a39003635, 0x37355f6e665f6d, 0x665f6d7361770a3a,
  0x770a3b0038355f6e, 0x355f6e665f6d7361, 0x6d7361770a3c0039, 0x3d0030365f6e665f,
  0x6e665f6d7361770a, 0x61770a3e0031365f, 0x32365f6e665f6d73, 0x5f6d7361770a3f00,
  0xa400033365f6e66, 0x5f6e665f6d736177, 0x7361770a41003436, 0x35365f6e665f6d, 0x665f6d7361770a42,
  0x770a430036365f6e, 0x365f6e665f6d7361, 0x6d7361770a440037, 0x450038365f6e665f,
  0x6e665f6d7361770a, 0x61770a460039365f, 0x30375f6e665f6d73, 0x5f6d7361770a4700,
  0xa480031375f6e66, 0x5f6e665f6d736177, 0x7361770a49003237, 0x33375f6e665f6d, 0x665f6d7361770a4a,
  0x770a4b0034375f6e, 0x375f6e665f6d7361, 0x6d7361770a4c0035, 0x4d0036375f6e665f,
  0x6e665f6d7361770a, 0x61770a4e0037375f, 0x38375f6e665f6d73, 0x5f6d7361770a4f00,
  0xa500039375f6e66, 0x5f6e665f6d736177, 0x7361770a51003038, 0x31385f6e665f6d, 0x665f6d7361770a52,
  0x770a530032385f6e, 0x385f6e665f6d7361, 0x6d7361770a540033, 0x550034385f6e665f,
  0x6e665f6d7361770a, 0x61770a560035385f, 0x36385f6e665f6d73, 0x5f6d7361770a5700,
  0xa580037385f6e66, 0x5f6e665f6d736177, 0x7361770a59003838, 0x39385f6e665f6d, 0x665f6d7361770a5a,
  0x770a5b0030395f6e, 0x395f6e665f6d7361, 0x6d7361770a5c0031, 0x5d0032395f6e665f,
  0x6e665f6d7361770a, 0x61770a5e0033395f, 0x34395f6e665f6d73, 0x5f6d7361770a5f00,
  0xa600035395f6e66, 0x5f6e665f6d736177, 0x7361770a61003639, 0x37395f6e665f6d, 0x665f6d7361770a62,
  0x770a630038395f6e, 0x395f6e665f6d7361, 0x6d7361770b640039, 0x3030315f6e665f,
  0x665f6d7361770b65, 0xb66003130315f6e, 0x5f6e665f6d736177, 0x61770b6700323031,
  0x30315f6e665f6d73, 0x6d7361770b680033, 0x3430315f6e665f, 0x665f6d7361770b69, 0xb6a003530315f6e,
  0x5f6e665f6d736177, 0x61770b6b00363031, 0x30315f6e665f6d73, 0x6d7361770b6c0037,
  0x3830315f6e665f, 0x665f6d7361770b6d, 0xb6e003930315f6e, 0x5f6e665f6d736177, 0x61770b6f00303131,
  0x31315f6e665f6d73, 0x6d7361770b700031, 0x3231315f6e665f, 0x665f6d7361770b71, 0xb72003331315f6e,
  0x5f6e665f6d736177, 0x61770b7300343131, 0x31315f6e665f6d73, 0x6d7361770b740035,
  0x3631315f6e665f, 0x665f6d7361770b75, 0xb76003731315f6e, 0x5f6e665f6d736177, 0x61770b7700383131,
  0x31315f6e665f6d73, 0x6d7361770b780039, 0x3032315f6e665f, 0x665f6d7361770b79, 0xb7a003132315f6e,
  0x5f6e665f6d736177, 0x61770b7b00323231, 0x32315f6e665f6d73, 0x6d7361770b7c0033,
  0x3432315f6e665f, 0x665f6d7361770b7d, 0xb7e003532315f6e, 0x5f6e665f6d736177, 0x61770b7f00363231,
  0x32315f6e665f6d73, 0x7361770b01800037, 0x3832315f6e665f6d, 0x6d7361770b018100,
  0x3932315f6e665f, 0x5f6d7361770b0182, 0x83003033315f6e66, 0x665f6d7361770b01, 0x184003133315f6e,
  0x6e665f6d7361770b, 0xb0185003233315f, 0x5f6e665f6d736177, 0x770b018600333331,
  0x315f6e665f6d7361, 0x61770b0187003433, 0x33315f6e665f6d73, 0x7361770b01880035,
  0x3633315f6e665f6d, 0x6d7361770b018900, 0x3733315f6e665f, 0x5f6d7361770b018a,
  0x8b003833315f6e66, 0x665f6d7361770b01, 0x18c003933315f6e, 0x6e665f6d7361770b,
  0xb018d003034315f, 0x5f6e665f6d736177, 0x770b018e00313431, 0x315f6e665f6d7361,
  0x61770b018f003234, 0x34315f6e665f6d73, 0x7361770b01900033, 0x3434315f6e665f6d,
  0x6d7361770b019100, 0x3534315f6e665f, 0x5f6d7361770b0192, 0x93003634315f6e66,
  0x665f6d7361770b01, 0x194003734315f6e, 0x6e665f6d7361770b, 0xb0195003834315f,
  0x5f6e665f6d736177, 0x770b019600393431, 0x315f6e665f6d7361, 0x61770b0197003035,
  0x35315f6e665f6d73, 0x7361770b01980031, 0x3235315f6e665f6d, 0x6d7361770b019900,
  0x3335315f6e665f, 0x5f6d7361770b019a, 0x9b003435315f6e66, 0x665f6d7361770b01, 0x19c003535315f6e,
  0x6e665f6d7361770b, 0xb019d003635315f, 0x5f6e665f6d736177, 0x770b019e00373531,
  0x315f6e665f6d7361, 0x61770b019f003835, 0x35315f6e665f6d73, 0x7361770b01a00039,
  0x3036315f6e665f6d, 0x6d7361770b01a100, 0x3136315f6e665f, 0x5f6d7361770b01a2,
  0xa3003236315f6e66, 0x665f6d7361770b01, 0x1a4003336315f6e, 0x6e665f6d7361770b,
  0xb01a5003436315f, 0x5f6e665f6d736177, 0x770b01a600353631, 0x315f6e665f6d7361,
  0x61770b01a7003636, 0x36315f6e665f6d73, 0x7361770b01a80037, 0x3836315f6e665f6d,
  0x6d7361770b01a900, 0x3936315f6e665f, 0x5f6d7361770b01aa, 0xab003037315f6e66,
  0x665f6d7361770b01, 0x1ac003137315f6e, 0x6e665f6d7361770b, 0xb01ad003237315f,
  0x5f6e665f6d736177, 0x770b01ae00333731, 0x315f6e665f6d7361, 0x61770b01af003437,
  0x37315f6e665f6d73, 0x7361770b01b00035, 0x3637315f6e665f6d, 0x6d7361770b01b100,
  0x3737315f6e665f, 0x5f6d7361770b01b2, 0xb3003837315f6e66, 0x665f6d7361770b01, 0x1b4003937315f6e,
  0x6e665f6d7361770b, 0xb01b5003038315f, 0x5f6e665f6d736177, 0x770b01b600313831,
  0x315f6e665f6d7361, 0x61770b01b7003238, 0x38315f6e665f6d73, 0x7361770b01b80033,
  0x3438315f6e665f6d, 0x6d7361770b01b900, 0x3538315f6e665f, 0x5f6d7361770b01ba,
  0xbb003638315f6e66, 0x665f6d7361770b01, 0x1bc003738315f6e, 0x6e665f6d7361770b,
  0xb01bd003838315f, 0x5f6e665f6d736177, 0x770b01be00393831, 0x315f6e665f6d7361,
  0x61770b01bf003039, 0x39315f6e665f6d73, 0x7361770b01c00031, 0x3239315f6e665f6d,
  0x6d7361770b01c100, 0x3339315f6e665f, 0x5f6d7361770b01c2, 0xc3003439315f6e66,
  0x665f6d7361770b01, 0x1c4003539315f6e, 0x6e665f6d7361770b, 0xb01c5003639315f,
  0x5f6e665f6d736177, 0x770b01c600373931, 0x315f6e665f6d7361, 0x61770b01c7003839,
  0x39315f6e665f6d73, 0x7361770b01c80039, 0x3030325f6e665f6d, 0x6d7361770b01c900,
  0x3130325f6e665f, 0x5f6d7361770b01ca, 0xcb003230325f6e66, 0x665f6d7361770b01, 0x1cc003330325f6e,
  0x6e665f6d7361770b, 0xb01cd003430325f, 0x5f6e665f6d736177, 0x770b01ce00353032,
  0x325f6e665f6d7361, 0x61770b01cf003630, 0x30325f6e665f6d73, 0x7361770b01d00037,
  0x3830325f6e665f6d, 0x6d7361770b01d100, 0x3930325f6e665f, 0x5f6d7361770b01d2,
  0xd3003031325f6e66, 0x665f6d7361770b01, 0x1d4003131325f6e, 0x6e665f6d7361770b,
  0xb01d5003231325f, 0x5f6e665f6d736177, 0x770b01d600333132, 0x325f6e665f6d7361,
  0x61770b01d7003431, 0x31325f6e665f6d73, 0x7361770b01d80035, 0x3631325f6e665f6d,
  0x6d7361770b01d900, 0x3731325f6e665f, 0x5f6d7361770b01da, 0xdb003831325f6e66,
  0x665f6d7361770b01, 0x1dc003931325f6e, 0x6e665f6d7361770b, 0xb01dd003032325f,
  0x5f6e665f6d736177, 0x770b01de00313232, 0x325f6e665f6d7361, 0x61770b01df003232,
  0x32325f6e665f6d73, 0x7361770b01e00033, 0x3432325f6e665f6d, 0x6d7361770b01e100,
  0x3532325f6e665f, 0x5f6d7361770b01e2, 0xe3003632325f6e66, 0x665f6d7361770b01, 0x1e4003732325f6e,
  0x6e665f6d7361770b, 0xb01e5003832325f, 0x5f6e665f6d736177, 0x770b01e600393232,
  0x325f6e665f6d7361, 0x61770b01e7003033, 0x33325f6e665f6d73, 0x7361770b01e80031,
  0x3233325f6e665f6d, 0x6d7361770b01e900, 0x3333325f6e665f, 0x5f6d7361770b01ea,
  0xeb003433325f6e66, 0x665f6d7361770b01, 0x1ec003533325f6e, 0x6e665f6d7361770b,
  0xb01ed003633325f, 0x5f6e665f6d736177, 0x770b01ee00373332, 0x325f6e665f6d7361,
  0x61770b01ef003833, 0x33325f6e665f6d73, 0x7361770b01f00039, 0x3034325f6e665f6d,
  0x6d7361770b01f100, 0x3134325f6e665f, 0x5f6d7361770b01f2, 0xf3003234325f6e66,
  0x665f6d7361770b01, 0x1f4003334325f6e, 0x6e665f6d7361770b, 0xb01f5003434325f,
  0x5f6e665f6d736177, 0x770b01f600353432, 0x325f6e665f6d7361, 0x61770b01f7003634,
  0x34325f6e665f6d73, 0x7361770b01f80037, 0x3834325f6e665f6d, 0x6d7361770b01f900,
  0x3934325f6e665f, 0x5f6d7361770b01fa, 0xfb003035325f6e66, 0x665f6d7361770b01, 0x1fc003135325f6e,
  0x6e665f6d7361770b, 0xb01fd003235325f, 0x5f6e665f6d736177, 0x770b01fe00333532,
  0x325f6e665f6d7361, 0x61770b01ff003435, 0x35325f6e665f6d73, 0x7361770b02800035,
  0x3635325f6e665f6d, 0x6d7361770b028100, 0x3735325f6e665f, 0x5f6d7361770b0282,
  0x83003835325f6e66, 0x665f6d7361770b02, 0x284003935325f6e, 0x6e665f6d7361770b,
  0xb0285003036325f, 0x5f6e665f6d736177, 0x770b028600313632, 0x325f6e665f6d7361,
  0x61770b0287003236, 0x36325f6e665f6d73, 0x7361770b02880033, 0x3436325f6e665f6d,
  0x6d7361770b028900, 0x3536325f6e665f, 0x5f6d7361770b028a, 0x8b003636325f6e66,
  0x665f6d7361770b02, 0x28c003736325f6e, 0x6e665f6d7361770b, 0xb028d003836325f,
  0x5f6e665f6d736177, 0x770b028e00393632, 0x325f6e665f6d7361, 0x61770b028f003037,
  0x37325f6e665f6d73, 0x7361770b02900031, 0x3237325f6e665f6d, 0x6d7361770b029100,
  0x3337325f6e665f, 0x5f6d7361770b0292, 0x93003437325f6e66, 0x665f6d7361770b02, 0x294003537325f6e,
  0x6e665f6d7361770b, 0xb0295003637325f, 0x5f6e665f6d736177, 0x770b029600373732,
  0x325f6e665f6d7361, 0x61770b0297003837, 0x37325f6e665f6d73, 0x7361770b02980039,
  0x3038325f6e665f6d, 0x6d7361770b029900, 0x3138325f6e665f, 0x5f6d7361770b029a,
  0x9b003238325f6e66, 0x665f6d7361770b02, 0x29c003338325f6e, 0x6e665f6d7361770b,
  0xb029d003438325f, 0x5f6e665f6d736177, 0x770b029e00353832, 0x325f6e665f6d7361,
  0x61770b029f003638, 0x38325f6e665f6d73, 0x7361770b02a00037, 0x3838325f6e665f6d,
  0x6d7361770b02a100, 0x3938325f6e665f, 0x5f6d7361770b02a2, 0xa3003039325f6e66,
  0x665f6d7361770b02, 0x2a4003139325f6e, 0x6e665f6d7361770b, 0xb02a5003239325f,
  0x5f6e665f6d736177, 0x770b02a600333932, 0x325f6e665f6d7361, 0x61770b02a7003439,
  0x39325f6e665f6d73, 0x7361770b02a80035, 0x3639325f6e665f6d, 0x6d7361770b02a900,
  0x3739325f6e665f, 0x5f6d7361770b02aa, 0xab003839325f6e66, 0x665f6d7361770b02, 0x2ac003939325f6e,
  0x6e665f6d7361770b, 0xb02ad003030335f, 0x5f6e665f6d736177, 0x770b02ae00313033,
  0x335f6e665f6d7361, 0x61770b02af003230, 0x30335f6e665f6d73, 0x6972611502b00033,
  0x6d7361775f616373, 0x61625f706165685f, 0x72611502b1006573, 0x7361775f61637369,
  0x5f65766c6f735f6d, 0x770b02b200676961, 0x335f6e665f6d7361, 0x61770b02b3003630,
  0x30335f6e665f6d73, 0x7361770b02b40037, 0x3830335f6e665f6d, 0x2b500]
@[expose] def guestWmSec7Payload : List UInt8 := unpackWords 4443 guestWmSec7Words

@[expose] def guestWmCodeCountBytes : List UInt8 := [0xb6, 0x2]
@[expose] def guestWmSec10Len : List UInt8 := [0xf3, 0xb9, 0xd]

@[expose] def guestWmCodeEntries : List CodeEntry :=
  GuestWmWasmS00.entriesS00 ++ GuestWmWasmS01.entriesS01 ++ GuestWmWasmS02.entriesS02
  ++ GuestWmWasmS03.entriesS03 ++ GuestWmWasmS04.entriesS04 ++ GuestWmWasmS05.entriesS05
  ++ GuestWmWasmS06.entriesS06 ++ GuestWmWasmS07.entriesS07 ++ GuestWmWasmS08.entriesS08

@[expose] def guestWmSec10Payload : List UInt8 :=
  guestWmCodeCountBytes ++ guestWmCodeEntries.flatMap CodeEntry.rawBytes

/-- Canonical `225273`-byte WebAssembly 1.0/2.0 binary for `GuestWm.guestWm` (`310` fns). -/
@[expose] def guestWmWasmBytes : ByteArray :=
  ⟨(wasmHeaderBytes
    ++ frameSection 1 guestWmSec1Len guestWmSec1Payload
    ++ frameSection 3 guestWmSec3Len guestWmSec3Payload
    ++ frameSection 5 guestWmSec5Len guestWmSec5Payload
    ++ frameSection 7 guestWmSec7Len guestWmSec7Payload
    ++ frameSection 10 guestWmSec10Len guestWmSec10Payload).toArray⟩

private theorem guestWmSec7Payload_len :
    guestWmSec7Payload.length = 4443 :=
  unpackWords_length 4443 guestWmSec7Words (of_decide_eq_true (by t_kernel_rfl))

private theorem guestWmSec10Payload_len :
    guestWmSec10Payload.length = 220403 := by
  simp only [guestWmSec10Payload, guestWmCodeEntries, List.flatMap_append, List.length_append,
    GuestWmWasmS00.shardRawLenS00, GuestWmWasmS01.shardRawLenS01,
    GuestWmWasmS02.shardRawLenS02, GuestWmWasmS03.shardRawLenS03,
    GuestWmWasmS04.shardRawLenS04, GuestWmWasmS05.shardRawLenS05,
    GuestWmWasmS06.shardRawLenS06, GuestWmWasmS07.shardRawLenS07,
    GuestWmWasmS08.shardRawLenS08]
  decide

/-- Exact byte size of `guestWmWasmBytes` (`225273` bytes). -/
theorem guestWmWasmBytes_size : guestWmWasmBytes.size = 225273 := by
  have hsz : guestWmWasmBytes.size =
      (wasmHeaderBytes
        ++ frameSection 1 guestWmSec1Len guestWmSec1Payload
        ++ frameSection 3 guestWmSec3Len guestWmSec3Payload
        ++ frameSection 5 guestWmSec5Len guestWmSec5Payload
        ++ frameSection 7 guestWmSec7Len guestWmSec7Payload
        ++ frameSection 10 guestWmSec10Len guestWmSec10Payload).length := by
    simp only [guestWmWasmBytes, ByteArray.size, List.size_toArray]
  have h3 : guestWmSec3Payload.length = 312 := by t_kernel_rfl
  rw [hsz]
  simp only [List.length_append, frameSection, List.length_cons,
    h3, guestWmSec7Payload_len, guestWmSec10Payload_len]
  decide

private theorem guestWmCodeShardOk : CodeShardOk guestWmCodeEntries guestWm.funcs := by
  have hfuncs : guestWm.funcs =
      GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02
      ++ GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05
      ++ GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08 := by
    simp only [guestWm, guestWmFuncs, GuestWmWasmS00.funcsS00, GuestWmWasmS01.funcsS01,
      GuestWmWasmS02.funcsS02, GuestWmWasmS03.funcsS03, GuestWmWasmS04.funcsS04,
      GuestWmWasmS05.funcsS05, GuestWmWasmS06.funcsS06, GuestWmWasmS07.funcsS07,
      GuestWmWasmS08.funcsS08, List.append_assoc]
  rw [hfuncs, guestWmCodeEntries]
  exact (((((((GuestWmWasmS00.shardOkS00.append GuestWmWasmS01.shardOkS01).append
    GuestWmWasmS02.shardOkS02).append GuestWmWasmS03.shardOkS03).append
    GuestWmWasmS04.shardOkS04).append GuestWmWasmS05.shardOkS05).append
    GuestWmWasmS06.shardOkS06).append GuestWmWasmS07.shardOkS07).append
    GuestWmWasmS08.shardOkS08

private theorem guestWmClean :
    guestWm.funcs.all (fun f => coreSeqNormClean guestWm.funcs.length f.body) = true := by
  rw [guestWm_funcs_length]
  have hfuncs : guestWm.funcs =
      GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02
      ++ GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05
      ++ GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08 := by
    simp only [guestWm, guestWmFuncs, GuestWmWasmS00.funcsS00, GuestWmWasmS01.funcsS01,
      GuestWmWasmS02.funcsS02, GuestWmWasmS03.funcsS03, GuestWmWasmS04.funcsS04,
      GuestWmWasmS05.funcsS05, GuestWmWasmS06.funcsS06, GuestWmWasmS07.funcsS07,
      GuestWmWasmS08.funcsS08, List.append_assoc]
  rw [hfuncs]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨GuestWmWasmS00.shardCleanS00, GuestWmWasmS01.shardCleanS01⟩,
    GuestWmWasmS02.shardCleanS02⟩, GuestWmWasmS03.shardCleanS03⟩,
    GuestWmWasmS04.shardCleanS04⟩, GuestWmWasmS05.shardCleanS05⟩,
    GuestWmWasmS06.shardCleanS06⟩, GuestWmWasmS07.shardCleanS07⟩,
    GuestWmWasmS08.shardCleanS08⟩

/-- Combined core & normalizing binary provenance witnesses for `guestWmWasmBytes` -> `guestWm`. -/
theorem guestWm_binaryProv_pair :
    WasmCoreBinaryProv guestWmWasmBytes guestWm ∧
      WasmBinaryGuestProv coreNormCfg guestWmWasmBytes guestWm := by
  have hprov := binaryProv_of_sections5
    (types := guestWm.types) (funcs := guestWm.funcs) (memory := guestWm.memory)
    (l1 := guestWmSec1Len) (p1 := guestWmSec1Payload)
    (l3 := guestWmSec3Len) (p3 := guestWmSec3Payload)
    (l5 := guestWmSec5Len) (p5 := guestWmSec5Payload)
    (l7 := guestWmSec7Len) (p7 := guestWmSec7Payload)
    (l10 := guestWmSec10Len) (countBytes := guestWmCodeCountBytes)
    (entries := guestWmCodeEntries)
    (by t_kernel_rfl) (of_decide_eq_true (by t_kernel_rfl))
    (by t_kernel_rfl) (of_decide_eq_true (by t_kernel_rfl))
    (by t_kernel_rfl) (by decide)
    (by rw [guestWmSec7Payload_len]; t_kernel_rfl)
    (by rw [guestWmSec7Payload_len]; decide)
    (by rw [guestWm_funcs_length]; t_kernel_rfl)
    (by rw [guestWm_funcs_length]; decide)
    (by change decodeU32L guestWmSec10Len = .ok (UInt32.ofNat guestWmSec10Payload.length, [])
        rw [guestWmSec10Payload_len]; t_kernel_rfl)
    (by change guestWmSec10Payload.length < 2 ^ 32
        rw [guestWmSec10Payload_len]; decide)
    (by t_kernel_rfl)
    (by t_kernel_rfl)
    (by t_kernel_rfl)
    (by t_kernel_rfl)
    guestWmCodeShardOk
    (by t_kernel_rfl)
    (by t_kernel_rfl)
    (by t_kernel_rfl)
    guestWmClean
    guestWm_valid
  exact hprov

/-- Kernel-checked core `.wasm` binary provenance witness for `guestWm`. -/
theorem guestWmCoreBinaryProv : WasmCoreBinaryProv guestWmWasmBytes guestWm :=
  guestWm_binaryProv_pair.1

/-- Kernel-checked normalizing `.wasm` binary provenance witness for `guestWm`. -/
theorem guestWmBinaryProv : WasmBinaryGuestProv coreNormCfg guestWmWasmBytes guestWm :=
  guestWm_binaryProv_pair.2

/-- Kernel-checked core decode equality: `decodeWasmBytes guestWmWasmBytes = .ok guestWm`. -/
theorem guestWm_decodeWasmBytes : decodeWasmBytes guestWmWasmBytes = .ok guestWm :=
  guestWmCoreBinaryProv.decode_ok

/-- Kernel-checked core decode+validate+lower equality for `guestWmWasmBytes`. -/
theorem guestWm_decodeAndLowerWasm :
    decodeAndLowerWasm guestWmWasmBytes = .ok (guestWm, lowerModule guestWm) :=
  guestWmCoreBinaryProv.decodeAndLower_ok

/-- Kernel-checked normalizing decode equality for `guestWmWasmBytes` -> `guestWm`. -/
theorem guestWm_decodeNormalizeWasm :
    decodeNormalizeWasm coreNormCfg guestWmWasmBytes = .ok guestWm :=
  guestWmBinaryProv.decodeNorm_ok

/-- Kernel-checked normalizing decode+validate+lower equality for `guestWmWasmBytes`. -/
theorem guestWm_decodeNormalizeAndLowerWasm :
    decodeNormalizeAndLowerWasm coreNormCfg guestWmWasmBytes = .ok (guestWm, lowerModule guestWm) :=
  guestWmBinaryProv.decodeNormalizeAndLower_ok

/-- Universal `Env.semScc` SFI safety (`auxBytes = 0`) for `guestWmWasmBytes` via
`decodeNormalizeAndLowerWasm_semScc`. -/
theorem guestWm_decodeNormalizeAndLowerWasm_semScc (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv guestWm i) ((lowerModule guestWm).fns.map Fn.sig))
      (Env.semScc (lowerModule guestWm) Γext) :=
  guestWmBinaryProv.semScc guestWm_auxBytes Γext

end LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
