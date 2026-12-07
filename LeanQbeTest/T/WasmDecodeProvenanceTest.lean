/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.Claims.Core.WasmSfi
import LeanQbe.T.Wasm.BinaryProv
import LeanQbe.T.Examples.Native.AriscaWasmShipped
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.Claims.Core.WasmSfi
meta import LeanQbe.T.Wasm.BinaryProv
meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel `.wasm` Binary Decoder Provenance Test Suite (`WasmDecodeProvenanceTest`)

End-to-end kernel verification and `Std3Guard` audit of `LeanQbe.T.Wasm.BinaryProv`,
`LeanQbe.T.Examples.Arisca.Build.GuestWmWasm`, and `LeanQbe.T.Examples.Native.AriscaWasmShipped`:

1. **Shipped `310`-Fn C++20 `AriscaWasmShipped` Binary Provenance (`225,273` B):**
   Verifies `shippedAriscaWasmBytes` (`\0asm\x01\x00\x00\x00`), kernel-checked
   `decodeWasmBytes` / `decodeAndLowerWasm` / `decodeNormalizeWasm` /
   `decodeNormalizeAndLowerWasm`, and universal `Env.semScc` safety via
   `decodeNormalizeAndLowerWasm_semScc` & `decodeNormalizeAndLowerWasm_state_semScc`.
2. **Core Sample Wasm-SFI Modules (`wasmDivMod`, `wasmAuditMod`, Clang `realCBytes`):**
   Kernel-checked `WasmCoreBinaryProv` + `WasmBinaryGuestProv` + `order_checkAcyclic` +
   `decodeNormalizeAndLowerWasm_semScc`.
3. **Normalized Wasm-SFI Modules (`Sec 6` mutable globals, `Sec 11` Data, `Sec 12` DataCount,
   empty `Sec 4` Table, `>4`-param shadow-stack spill):**
   Direct kernel-checked `WasmBinaryGuestProv` (`by t_kernel_rfl`) in both `isolatedState = true`
   (`auxBytes > 0`, `state_semScc`) and `isolatedState = false` (`auxBytes = 0`, `semScc_false`),
   exercising the reusable provenance kit for future `GRIND-DIRECT-L1/L2` Wasm-SFI solvers.
4. **`Std3Guard` Audit (`<= std3`, `0` sorry, `0` unsafe, `0` `@[extern]`, `0` non-`Std`
   `@[implemented_by]`):**
   Checks every provenance theorem in `BinaryProv`, `GuestWmWasm`, `AriscaWasmShipped`, and this
   test module.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmDecodeProvenanceTest

open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.Claims.Core.WasmSfi
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped

/-! ## 1. Shipped `310`-Fn `AriscaWasmShipped` Binary Provenance (`225,273` B) -/

#guard shippedAriscaWasmBytes.size == 225273
#guard shippedAriscaWasmBytes.extract 0 8 ==
  ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]⟩
#guard (decodeWasmBytes shippedAriscaWasmBytes).isOk
#guard (decodeNormalizeWasm shippedAriscaWasmNormCfg shippedAriscaWasmBytes).isOk

theorem shipped_provenance_chain (Γext : Env) :
    decodeNormalizeAndLowerWasm shippedAriscaWasmNormCfg shippedAriscaWasmBytes =
      .ok (shippedAriscaWasmGuestPkg.wm, shippedAriscaWasmGuestPkg.qm) ∧
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv shippedAriscaWasmGuestPkg.wm i)
        (shippedAriscaWasmGuestPkg.qm.fns.map Fn.sig))
      (Env.semScc shippedAriscaWasmGuestPkg.qm Γext) :=
  ⟨shippedAriscaWasm_decodeNormalizeAndLowerWasm,
   shippedAriscaWasm_decodeNormalizeAndLowerWasm_semScc Γext⟩

/-! ## 2. Small Sample Core Wasm-SFI Modules (`wasmDivMod`, `wasmAuditMod`, Clang `square`) -/

/-- Raw `43`-byte `.wasm` binary for `Claims.Core.WasmSfi.wasmDivMod` (`div_u`). -/
def wasmDivBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f,
  0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x07, 0x09, 0x01, 0x05, 0x64, 0x69, 0x76, 0x5f, 0x75,
  0x00, 0x00, 0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6e, 0x0b
]⟩

theorem wasmDiv_coreProv : WasmCoreBinaryProv wasmDivBytes wasmDivMod :=
  ⟨by t_kernel_rfl, wasmDivMod_valid⟩

theorem wasmDiv_normProv : WasmBinaryGuestProv coreNormCfg wasmDivBytes wasmDivMod :=
  ⟨by t_kernel_rfl, wasmDivMod_valid⟩

theorem wasmDiv_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv wasmDivMod i) ((lowerModule wasmDivMod).fns.map Fn.sig))
      (Env.semScc (lowerModule wasmDivMod) Γext) :=
  wasmDiv_normProv.semScc_false rfl Γext

/-- Raw `194`-byte `.wasm` binary for `Claims.Core.WasmSfi.wasmAuditMod`
(`mix32`, `write_hash`, `sum_mix`). -/
def wasmAuditBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f,
  0x01, 0x7f, 0x03, 0x04, 0x03, 0x00, 0x00, 0x00, 0x05, 0x04, 0x01, 0x01, 0x01, 0x02, 0x07,
  0x29, 0x04, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x05, 0x6d, 0x69, 0x78,
  0x33, 0x32, 0x00, 0x00, 0x0a, 0x77, 0x72, 0x69, 0x74, 0x65, 0x5f, 0x68, 0x61, 0x73, 0x68,
  0x00, 0x01, 0x07, 0x73, 0x75, 0x6d, 0x5f, 0x6d, 0x69, 0x78, 0x00, 0x02, 0x0a, 0x78, 0x03,
  0x18, 0x00, 0x20, 0x00, 0x20, 0x01, 0x69, 0x6a, 0x41, 0xb1, 0xf3, 0xdd, 0xf1, 0x79, 0x6c,
  0x20, 0x01, 0x41, 0x07, 0x72, 0x70, 0x20, 0x00, 0x73, 0x0b, 0x27, 0x01, 0x01, 0x7f, 0x20,
  0x01, 0x04, 0x40, 0x41, 0xdf, 0xb7, 0xde, 0x9a, 0x01, 0x20, 0x01, 0x10, 0x00, 0x21, 0x02,
  0x05, 0x41, 0xe0, 0xd9, 0xa2, 0xa3, 0x02, 0x21, 0x02, 0x0b, 0x20, 0x00, 0x20, 0x02, 0x36,
  0x00, 0x00, 0x3f, 0x00, 0x0b, 0x35, 0x01, 0x02, 0x7f, 0x41, 0x00, 0x21, 0x02, 0x41, 0x00,
  0x21, 0x03, 0x02, 0x40, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x4f, 0x0d, 0x01, 0x20, 0x03,
  0x20, 0x00, 0x20, 0x02, 0x41, 0x04, 0x6c, 0x6a, 0x28, 0x00, 0x00, 0x10, 0x00, 0x21, 0x03,
  0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x03, 0x0b
]⟩

theorem wasmAudit_coreProv : WasmCoreBinaryProv wasmAuditBytes wasmAuditMod :=
  ⟨by t_kernel_rfl, wasmAuditMod_valid⟩

theorem wasmAudit_normProv : WasmBinaryGuestProv coreNormCfg wasmAuditBytes wasmAuditMod :=
  ⟨by t_kernel_rfl, wasmAuditMod_valid⟩

theorem wasmAudit_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv wasmAuditMod i) ((lowerModule wasmAuditMod).fns.map Fn.sig))
      (Env.semScc (lowerModule wasmAuditMod) Γext) :=
  wasmAudit_normProv.semScc_false rfl Γext

theorem wasmAudit_order_acyclic :
    ({ fns := ([0, 1, 2].filterMap fun i => wasmAuditMod.funcs[i]?).map (lowerFn wasmAuditMod),
       externs := [], exits := [] } : Module).checkAcyclic = true :=
  wasmAudit_normProv.order_checkAcyclic (by decide) (by t_kernel_rfl)

/-- Clang-compiled C `square(x)` guest (`63` bytes). -/
def clangSquareBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x02, 0x01, 0x00,
  0x05, 0x03, 0x01, 0x00, 0x02,
  0x06, 0x08, 0x01, 0x7f, 0x00, 0x41, 0x80, 0x88, 0x04, 0x0b,
  0x07, 0x13, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
  0x06, 0x73, 0x71, 0x75, 0x61, 0x72, 0x65, 0x00, 0x00,
  0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x00, 0x6c, 0x0b
]⟩

def clangSquareMod : WModule :=
  { types := [⟨[.i32], [.i32]⟩]
    funcs := [{ name := "square", typeIdx := 0, locals := [],
                body := [.local_get 0, .local_get 0, .binop .i32 .mul] }]
    memory := some ⟨2, none⟩
    globals := [⟨.i32, false, 66560#64⟩]
    dataSegs := [] }

theorem clangSquare_normProv : WasmBinaryGuestProv {} clangSquareBytes clangSquareMod :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

theorem clangSquare_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv clangSquareMod i)
        ((lowerModule clangSquareMod).fns.map Fn.sig))
      (Env.semScc (lowerModule clangSquareMod) Γext) :=
  clangSquare_normProv.semScc rfl Γext

/-! ## 3. Normalized Wasm-SFI Guests (Mut Globals, Sec 11/12 Data, Empty Table, >4-Param Spill) -/

/-- `117`-byte `.wasm` binary with mutable `i32`/`i64` globals (`global.set`), active `Sec 11`
Data (`13` bytes at offset `1024`), `Sec 12` DataCount (`1`), and empty `Sec 4` Table. -/
def mutGlobDataBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x06, 0x01, 0x60,
  0x01, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x04, 0x04, 0x01, 0x70,
  0x00, 0x01, 0x05, 0x03, 0x01, 0x00, 0x01, 0x06, 0x0d, 0x02, 0x7f, 0x01,
  0x41, 0x90, 0xce, 0x00, 0x0b, 0x7e, 0x01, 0x42, 0x07, 0x0b, 0x07, 0x11,
  0x01, 0x0d, 0x62, 0x75, 0x6d, 0x70, 0x5f, 0x61, 0x6e, 0x64, 0x5f, 0x72,
  0x65, 0x61, 0x64, 0x00, 0x00, 0x0c, 0x01, 0x01, 0x0a, 0x1f, 0x01, 0x1d,
  0x00, 0x23, 0x00, 0x20, 0x00, 0x6a, 0x24, 0x00, 0x23, 0x01, 0x42, 0x03,
  0x7c, 0x24, 0x01, 0x41, 0x80, 0x08, 0x28, 0x02, 0x00, 0x23, 0x00, 0x6a,
  0x23, 0x01, 0xa7, 0x6a, 0x0b, 0x0b, 0x14, 0x01, 0x00, 0x41, 0x80, 0x08,
  0x0b, 0x0d, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a,
  0x0b, 0x0c, 0x0d
]⟩

/-- Helper extracting the normalized `WModule` from `decodeNormalizeWasm` for zero-boilerplate
provenance instantiation (reusable pattern for `GRIND-DIRECT-L1/L2` Wasm-SFI solvers). -/
def mutGlobDataIsoMod : WModule :=
  (decodeNormalizeWasm {} mutGlobDataBytes).toOption.getD {}

theorem mutGlobDataIso_prov : WasmBinaryGuestProv {} mutGlobDataBytes mutGlobDataIsoMod :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

theorem mutGlobDataIso_state_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxStateEnv mutGlobDataIsoMod i)
        ((lowerModule mutGlobDataIsoMod).fns.map Fn.sig))
      (Env.semScc (lowerModule mutGlobDataIsoMod) Γext) :=
  mutGlobDataIso_prov.state_semScc Γext

def mutGlobDataLegacyCfg : WNormConfig := { isolatedState := false }

def mutGlobDataLegacyMod : WModule :=
  (decodeNormalizeWasm mutGlobDataLegacyCfg mutGlobDataBytes).toOption.getD {}

theorem mutGlobDataLegacy_prov :
    WasmBinaryGuestProv mutGlobDataLegacyCfg mutGlobDataBytes mutGlobDataLegacyMod :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

theorem mutGlobDataLegacy_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxEnv mutGlobDataLegacyMod i)
        ((lowerModule mutGlobDataLegacyMod).fns.map Fn.sig))
      (Env.semScc (lowerModule mutGlobDataLegacyMod) Γext) :=
  mutGlobDataLegacy_prov.semScc_false rfl Γext

/-- `115`-byte `.wasm` binary with a `6`-param (`> maxWasmParams`) nested call + mutable
`$__stack_pointer` + empty `Sec 4` Table. -/
def spill6NestedBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60,
  0x06, 0x7f, 0x7f, 0x7f, 0x7f, 0x7e, 0x7f, 0x01, 0x7f, 0x60, 0x01, 0x7f,
  0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x04, 0x05, 0x01, 0x70, 0x01,
  0x01, 0x01, 0x05, 0x03, 0x01, 0x00, 0x01, 0x06, 0x08, 0x01, 0x7f, 0x01,
  0x41, 0x80, 0x80, 0x04, 0x0b, 0x07, 0x0e, 0x01, 0x0a, 0x63, 0x61, 0x6c,
  0x6c, 0x5f, 0x6c, 0x65, 0x61, 0x66, 0x36, 0x00, 0x01, 0x0a, 0x27, 0x02,
  0x14, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6a, 0x20, 0x02, 0x6a, 0x20, 0x03,
  0x6a, 0x20, 0x04, 0xa7, 0x6a, 0x20, 0x05, 0x6a, 0x0b, 0x10, 0x00, 0x20,
  0x00, 0x41, 0x01, 0x41, 0x02, 0x41, 0x03, 0x42, 0x04, 0x41, 0x05, 0x10,
  0x00, 0x0b
]⟩

def spill6NestedMod : WModule :=
  (decodeNormalizeWasm {} spill6NestedBytes).toOption.getD {}

theorem spill6Nested_prov : WasmBinaryGuestProv {} spill6NestedBytes spill6NestedMod :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

theorem spill6Nested_state_semScc (Γext : Env) :
    ∀ i, Env.le
      (Env.restrict (WasmSandboxStateEnv spill6NestedMod i)
        ((lowerModule spill6NestedMod).fns.map Fn.sig))
      (Env.semScc (lowerModule spill6NestedMod) Γext) :=
  spill6Nested_prov.state_semScc Γext

theorem spill6Nested_order_acyclic :
    ({ fns := ([0, 1].filterMap fun i => spill6NestedMod.funcs[i]?).map (lowerFn spill6NestedMod),
       externs := [], exits := [] } : Module).checkAcyclic = true :=
  spill6Nested_prov.order_checkAcyclic (by decide) (by t_kernel_rfl)

/-! ## 4. `Std3Guard` Kernel, Axiom, `unsafe`, & `@[implemented_by]` Audit -/

#assert_std3 LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWmWasmBytes_size
#assert_std3 LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeWasmBytes
#assert_std3 LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeNormalizeWasm
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmBytes_size
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_decodeWasmBytes
#assert_std3 LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_decodeNormalizeWasm

run_meta do
  for declNm in
      [ ``LeanQbe.T.Wasm.binaryProv_of_sections5
      , ``LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeWasmBytes
      , ``LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeAndLowerWasm
      , ``LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeNormalizeWasm
      , ``LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeNormalizeAndLowerWasm
      , ``LeanQbe.T.Examples.Arisca.Build.GuestWmWasm.guestWm_decodeNormalizeAndLowerWasm_semScc
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasmBytes_size
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_coreBinaryProv
      , ``LeanQbe.T.Examples.Native.AriscaWasmShipped.shippedAriscaWasm_binaryProv
      , ``shippedAriscaWasm_decodeAndLowerWasm
      , ``shippedAriscaWasm_decodeNormalizeAndLowerWasm
      , ``shippedAriscaWasm_decodeNormalizeAndLowerWasm_semScc
      , ``shippedAriscaWasm_decodeNormalizeAndLowerWasm_state_semScc
      , ``shipped_provenance_chain
      , ``wasmDiv_semScc
      , ``wasmAudit_semScc
      , ``wasmAudit_order_acyclic
      , ``clangSquare_semScc
      , ``mutGlobDataIso_state_semScc
      , ``mutGlobDataLegacy_semScc
      , ``spill6Nested_state_semScc
      , ``spill6Nested_order_acyclic ] do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 declNm
    if !rep.disallowedAxioms.isEmpty || !rep.unsafeDecls.isEmpty ||
        !rep.externDecls.isEmpty || !rep.missingDecls.isEmpty || rep.kernelError?.isSome then
      let msg := rep.formatErrors s!"{declNm}"
      throwError "WasmDecodeProvenanceTest audit failed on {declNm}:\n{msg}"
    for (c, _) in rep.implementedByDecls do
      unless c.getRoot == `Std do
        throwError "unexpected non-Std @[implemented_by] {c} in {declNm}"

end LeanQbeTest.T.WasmDecodeProvenanceTest
