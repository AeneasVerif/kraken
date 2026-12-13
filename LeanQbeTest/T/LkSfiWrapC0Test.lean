/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Proofs
meta import Lean
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Proofs

/-!
# Arch-Free Verification Suite for `JitCommon` & `SfiWrapC0` (`LkSfiWrapC0Test`)

Arch-isolated (`0` `Amd64`/`Arm64` imports, `[M6]` leaf test, `<= std3`):
1. Architecture-isolation guard (`0` `Kraken.X64`/`Kraken.AArch64`/`Amd64`/`Arm64` imports).
2. Executable `interpFlatCallBA` tests on `sfiWrapC0_module`'s `sfi_materialize_mod`:
   - `progCopyXor` (`wrap_mode = 1` via `sfi_wrap_mod` with `O(1)` `fn_offs` & `pm`),
   - `sfiWrap progCopyXor` (`ModuleOk` fast path via `sfi_copy_mod`),
   - Jump-onto-guarded-op `ModuleOk` bypass rejection (forces `sfi_wrap_mod`),
   - Invalid instruction inside valid header (replaced with `mkTrap = 29`),
   - Empty function (`code_len = 0` wrapped to `[mkTrap]`),
   - Malformed / truncated / `headerOk = false` inputs (4-word `trapMod0` fallback, `rc = 1`),
   - Undersized `ws_cap_words` (`0`, `3`, `4`, `3 * totalWords - 1` → `rc = 0`, Wave 3 P0-2).
3. `#assert_std3` guards on `sfiWrapC0Mod_ok` and `JitBackend.emitC0_meta_returns_ok_reflect`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkSfiWrapC0Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LkSfiWrapC0Test leaked arch imports: {arch.toList}"

/-! ## 2. Executable `sfi_materialize_mod` Helpers & Fixtures -/

private def sfiFlatMod : FlatModule :=
  FlatModule.ofModule sfiWrapC0_module

private def sfiMatAbi (wsWords : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .imm (UInt64.ofNat wsWords)]
    #[8 * wsWords]
    #[(0, 8 * wsWords)]

private def decodeWordsLE : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    decodeU64LE [b0, b1, b2, b3, b4, b5, b6, b7] :: decodeWordsLE rest
  | _ => []

private def runMat (progBs : List UInt8) (wsWords : Nat) (fuel : Nat := 200000) :
    Option (Nat × List Nat) :=
  match (interpFlatCallBA sfiFlatMod "sfi_materialize_mod" (sfiMatAbi wsWords)
      (inputsToByteArrays #[progBs]) fuel).toCallResult with
  | .ok obs =>
    if obs.outs.size == 1 then
      some (obs.rc.toNat, decodeWordsLE obs.outs[0]!)
    else none
  | _ => none

private def modBytes (m : FlatMod0) : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 m)

private def checkMat (progBs : List UInt8) (wsWords expectedRc : Nat) : Bool :=
  match runMat progBs wsWords with
  | some (rc, wsWordsOut) =>
    if rc != expectedRc then false
    else if expectedRc == 0 then true
    else
      let expected := encodeMod0Words (emitMod progBs)
      wsWordsOut.take expected.length == expected
  | none => false

/-- Guard-bypass attempt: `jmp 1` jumps directly onto `opLoad8`, skipping `opSfiCheckMem`. -/
private def progJumpOntoGuard : FlatMod0 :=
  { outLen := 0
    maxDepth := 0
    fns :=
      [ { numArgs := 6
          numRegs := 7
          code := [mkSfiCheckMem 0 1, mkLoad opLoad8 6 0, mkJmp 1, mkRet 6] } ] }

/-- Valid header containing an invalid opcode (`30`) and out-of-range dst register (`7 >= 6`). -/
private def progBadInstrs : FlatMod0 :=
  { outLen := 0
    maxDepth := 0
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [mkInstr0 30 0 0 0 0, mkConstLo 7 42, mkRet 0] } ] }

/-- Valid header with an empty function (`code_len = 0`). -/
private def progEmptyFn : FlatMod0 :=
  { outLen := 0
    maxDepth := 0
    fns := [{ numArgs := 6, numRegs := 6, code := [] }] }

/-- Invalid header (`num_fns = 0`) with hostile huge `w1` (`outLen = 2^32-1, maxDepth = 2^32-1`). -/
private def hostileInvalidHdr : List UInt8 :=
  encodeU64LE lqb0Magic ++ encodeU64LE (u64Mod - 1)

/-! ## 3. Concrete `#guard` Suite -/

-- `progCopyXor` (`wrap_mode = 1`: `sfi_wrap_mod` with `O(1)` `fn_offs` & `pm`)
#guard moduleOkBool progCopyXor == false
#guard checkMat (modBytes progCopyXor) (requiredSfiWsWords (modBytes progCopyXor).length) 2 == true

-- `sfiWrap progCopyXor` (`ModuleOk` fast path: `sfi_copy_mod`)
#guard moduleOkBool (sfiWrap progCopyXor) == true
#guard checkMat (modBytes (sfiWrap progCopyXor))
    (requiredSfiWsWords (modBytes (sfiWrap progCopyXor)).length) 2 == true

-- Guard-bypass jump onto `opLoad8` is rejected by `sfi_module_ok` and wrapped
#guard moduleOkBool progJumpOntoGuard == false
#guard checkMat (modBytes progJumpOntoGuard)
    (requiredSfiWsWords (modBytes progJumpOntoGuard).length) 2 == true

-- Invalid instructions inside valid header replaced with `mkTrap`
#guard checkMat (modBytes progBadInstrs)
    (requiredSfiWsWords (modBytes progBadInstrs).length) 2 == true

-- Empty function (`code_len = 0`) wrapped to `[mkTrap]`
#guard checkMat (modBytes progEmptyFn)
    (requiredSfiWsWords (modBytes progEmptyFn).length) 2 == true

-- Malformed / truncated / invalid-header streams → `rc = 1` + 4-word `trapMod0`
#guard checkMat [0x4C, 0x51, 0x42] 4 1 == true
#guard checkMat hostileInvalidHdr 4 1 == true
#guard checkMat hostileInvalidHdr (requiredSfiWsWords hostileInvalidHdr.length) 1 == true

-- Undersized `ws_cap_words` → `rc = 0` (`WORK_TOO_SMALL`, Wave 3 P0-2)
#guard checkMat [0x4C, 0x51, 0x42] 0 0 == true
#guard checkMat [0x4C, 0x51, 0x42] 3 0 == true
#guard checkMat (modBytes progCopyXor) 4 0 == true
#guard checkMat (modBytes progCopyXor) (requiredSfiWsWords (modBytes progCopyXor).length - 1) 0 ==
  true

/-! ## 4. `<= std3` Hygiene Guards -/

private theorem lkSfiWrapC0_std3_bundle : True :=
  let _ := @SfiWrapC0.sfiWrapC0Mod_ok
  let _ := @SfiWrapC0.sfi_materialize_mod_wp
  let _ := @JitBackend.emitC0_meta_returns_ok_reflect
  True.intro

#assert_std3 lkSfiWrapC0_std3_bundle

end LeanQbeTest.T.LkSfiWrapC0Test
