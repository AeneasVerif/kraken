/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert

/-!
# LeanKernel JIT Milestone 1 (`CoreVM`) Arch-Free Verification Suite (`LkM1CoreVmTest`)

Arch-isolated (`0` `Amd64` / `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
1. Architecture-isolation guard (`0` `Kraken.X64`/`Kraken.AArch64`/`Amd64`/`Arm64` imports).
2. Executable parity witnesses (`runCoreVmQbeBA` over the verified 15-function C0/QBE
   `coreVm_module` vs `InterpSpec.runSafeLqb0` / `evalFuelFree`) covering **all 30 `LQB0` opcodes
   (`0..29`)**, 6-register ABI, contiguous `[in | out | scr]` arena, and `sfiWrap`.
3. Adversarial & edge-case suite: OOB `load8`, straddling `load64`, 64-bit wraparound `store64`,
   call-depth overflow, invalid `jmp`, invalid register, explicit `trap`, bad opcode `30`,
   malformed wire headers (bad magic, non-8-aligned length, trailing bytes, nonzero reserved bits,
   `numFns = 0`, entry `numArgs ≠ 6`), `fuel = 0` (`OUT_OF_FUEL = 2`), and undersized workspace
   (`WORK_TOO_SMALL = 3`).
4. Kernel-verified `SoundInterp` / `Det.soundOutcome_det` / `evalFuelFree` agreement theorems and
   `#assert_std3` axiom hygiene guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM1CoreVmTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LkM1CoreVmTest leaked arch imports: {arch.toList}"

/-! ## 2. Full 30-Opcode & Adversarial Test Fixtures -/

private def progAllOps : FlatMod0 :=
  { outLen := 24
    maxDepth := 2
    fns :=
      [ { numArgs := 6
          numRegs := 27
          code :=
            [ mkLoad opLoad32 6 0
            , mkStore opStore32 4 6
            , mkLoad opLoad8 26 4
            , mkConstLo 7 0xFFFFFFF0
            , mkConstHi 7 0xFFFFFFFF
            , mkConstLo 8 2
            , mkBin opAshr 9 7 8
            , mkBin opLshr 10 7 8
            , mkBin opCslt 11 7 8
            , mkBin opCult 12 7 8
            , mkBin opCeq 13 11 12
            , mkConstLo 14 0
            , mkBin opUdiv 15 6 14
            , mkBin opUmod 16 6 14
            , mkBin opUdiv 17 6 8
            , mkBin opUmod 18 6 8
            , mkBin opSub 19 17 15
            , mkBin opMul 20 19 8
            , mkBin opBand 21 20 6
            , mkBin opBor 22 21 11
            , mkBin opBxor 23 22 11
            , mkBin opShl 24 11 8
            , mkMov 25 23
            , mkStore opStore64 2 9
            , mkConstLo 14 8
            , mkBin opAdd 15 2 14
            , mkStore opStore64 15 10
            , mkBin opAdd 15 15 14
            , mkStore opStore64 15 25
            , mkBin opAdd 24 24 11
            , mkBin opAdd 24 24 12
            , mkBin opAdd 24 24 13
            , mkBin opAdd 24 24 16
            , mkBin opAdd 24 24 18
            , mkBin opAdd 24 24 26
            , mkRet 24 ] } ] }

private def allOpsInBytes : List UInt8 := [0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0]
private def allOpsIn : Nat := encodeBytesU8 allOpsInBytes
private def allOpsExpectedOut : Nat :=
  encodeBytesU8
    [ 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    , 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F
    , 0x78, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00 ]

private def sampleInBytes : List UInt8 := [0x10, 0x20, 0x30, 0x40]

/-- Exercises explicit `opSfiCheckMem` (27) and `opSfiCheckDepth` (28) passing. -/
private def progCheckGuardsOk : FlatMod0 :=
  { outLen := 8
    maxDepth := 2
    fns :=
      [ { numArgs := 6
          numRegs := 7
          code :=
            [ mkSfiCheckMem 2 8
            , mkSfiCheckDepth
            , mkConstLo 6 0xCAFE
            , mkStore opStore64 2 6
            , mkRet 6 ] } ] }

/-- Exercises explicit `opTrap` (29) trapping cleanly. -/
private def progExplicitTrap : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns := [{ numArgs := 6, numRegs := 6, code := [mkTrap] }] }

/-- Exercises invalid opcode `30` trapping cleanly. -/
private def progBadOpcode30 : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [{ op := 30, dst := 0, src1 := 0, src2 := 0, imm := 0 }] } ] }

/-- Straddling OOB `load64` at offset 4 inside an 8-byte arena. -/
private def progOobStraddleLoad64 : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code := [mkConstLo 6 4, mkLoad opLoad64 7 6, mkRet 7] } ] }

/-- Invalid `jmp 999` past `code_len`. -/
private def progInvalidJump : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns := [{ numArgs := 6, numRegs := 6, code := [mkJmp 999] }] }

/-- Invalid register index `99 >= numRegs`. -/
private def progInvalidReg : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns := [{ numArgs := 6, numRegs := 6, code := [mkConstLo 99 1, mkRet 0] }] }

/-- Explicit `opSfiCheckDepth` trap at `maxDepth = 0`. -/
private def progCheckDepthTrap : FlatMod0 :=
  { outLen := 0
    maxDepth := 0
    fns := [{ numArgs := 6, numRegs := 6, code := [mkSfiCheckDepth, mkRet 0] }] }

/-- Explicit `opSfiCheckMem` trap on OOB pointer. -/
private def progCheckMemTrap : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns := [{ numArgs := 6, numRegs := 6, code := [mkSfiCheckMem 0 99, mkRet 0] }] }

/-- Run the verified C0/QBE `CoreVM` bytecode interpreter (`runCoreVmQbeBA`) and return
`(status, decodeCoreVmOk)` for clean `#guard` parity checks. -/
private def execCoreVm (progBs inBs : List UInt8) (scrLen fuel workLen : Nat)
    (qbeFuel : Nat := 200000) : Option (BitVec 64 × Option (Nat × Nat)) :=
  match runCoreVmQbeBA progBs inBs scrLen fuel workLen qbeFuel with
  | .ok obs => some (obs.rc, decodeCoreVmOk inBs.length obs)
  | _ => none

private def modBytes (m : FlatMod0) : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 m)

/-! ## 3. Executable 30-Opcode & SFI Parity Checks (`CoreVM` vs `InterpSpec`) -/

-- `progCopyXor` (6-register ABI, loop, scratchpad load64/store64, 2-arg call/ret, load8/store8)
#guard execCoreVm (modBytes progCopyXor) sampleInBytes 8 64
    (requiredWorkLen (4 + 4 + 8) 4) == some (lqb0StatusOk, some (4, sampleOutBuf))

-- Non-8-aligned `arena_len = 19` (`4 + 4 + 11`): `vm_state` padded to 8B boundary (`+24`)
#guard execCoreVm (modBytes progCopyXor) sampleInBytes 11 64
    (requiredWorkLen (4 + 4 + 11) 4) == some (lqb0StatusOk, some (4, sampleOutBuf))
#guard execCoreVm (modBytes progCopyXor) sampleInBytes 11 64
    (requiredWorkLen (4 + 4 + 11) 4 - 1) == some (lqb0StatusWorkTooSmall, none)

-- `sfiWrap progCopyXor` (adds opSfiCheckMem=27 & opSfiCheckDepth=28 before every mem/call)
#guard execCoreVm (modBytes (sfiWrap progCopyXor)) sampleInBytes 8 128
    (requiredWorkLen (4 + 4 + 8) 4) == some (lqb0StatusOk, some (4, sampleOutBuf))

-- `progAllOps` (all ALU/shift/cmp/div0/mod0/load32/store32/load8/store64/constLo/constHi/mov)
#guard execCoreVm (modBytes progAllOps) allOpsInBytes 16 64
    (requiredWorkLen (8 + 24 + 16) 2) == some (lqb0StatusOk, some (0x123456F5, allOpsExpectedOut))

-- `sfiWrap progAllOps`
#guard execCoreVm (modBytes (sfiWrap progAllOps)) allOpsInBytes 16 128
    (requiredWorkLen (8 + 24 + 16) 2) == some (lqb0StatusOk, some (0x123456F5, allOpsExpectedOut))

-- Explicit `opSfiCheckMem` (27) + `opSfiCheckDepth` (28) passing
#guard execCoreVm (modBytes progCheckGuardsOk) [] 0 32
    (requiredWorkLen 8 2) ==
    some (lqb0StatusOk, some (0xCAFE, encodeBytesU8 (encodeU64LE 0xCAFE)))

/-! ## 4. Adversarial Trapping, Malformed Wire Format, Out-Of-Fuel, & Work-Too-Small Checks -/

-- OOB `load8`, straddling `load64`, 64-bit wraparound `store64`, infinite recursion past maxDepth
#guard execCoreVm (modBytes progOobLoad) [1, 2] 0 32 (requiredWorkLen 2 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progOobStraddleLoad64) [1, 2, 3, 4] 4 32 (requiredWorkLen 8 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progWraparoundStore) [1, 2] 8 32 (requiredWorkLen 10 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progInfiniteRec) [] 0 64 (requiredWorkLen 0 3) ==
  some (lqb0StatusStuck, none)

-- Invalid jump, invalid reg, explicit trap (29), bad opcode 30, failing checkMem/checkDepth
#guard execCoreVm (modBytes progInvalidJump) [] 0 16 (requiredWorkLen 0 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progInvalidReg) [] 0 16 (requiredWorkLen 0 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progExplicitTrap) [] 0 16 (requiredWorkLen 0 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progBadOpcode30) [] 0 16 (requiredWorkLen 0 1) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progCheckDepthTrap) [] 0 16 (requiredWorkLen 0 0) ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progCheckMemTrap) [1, 2] 0 16 (requiredWorkLen 2 1) ==
  some (lqb0StatusStuck, none)

-- Malformed binary wire headers: bad magic, legacy "LQB0" (0x3042514C) magic, truncated
-- non-8-aligned, trailing bytes, reserved != 0, numFns = 0, bad entry ABI (numArgs = 5)
#guard execCoreVm (List.replicate 16 0) [] 0 16 4096 == some (lqb0StatusStuck, none)
#guard execCoreVm
    (encodeU64LE (0x3042514C ||| (1 <<< 32)) ++ encodeU64LE 0 ++
      encodeU64LE (6 ||| (6 <<< 8) ||| (1 <<< 32)) ++ encodeU64LE (opRet)) [] 0 16 4096 ==
  some (lqb0StatusStuck, none)
#guard execCoreVm [1, 2, 3, 4, 5, 6, 7] [] 0 16 4096 == some (lqb0StatusStuck, none)
#guard execCoreVm (modBytes progCopyXor ++ List.replicate 8 0) sampleInBytes 8 64
    (requiredWorkLen 16 4) == some (lqb0StatusStuck, none)
#guard execCoreVm
    (encodeU64LE (lqb0Magic ||| (1 <<< 32)) ++ encodeU64LE 0 ++
      encodeU64LE (6 ||| (6 <<< 8) ||| (1 <<< 16))) [] 0 16 4096 ==
  some (lqb0StatusStuck, none)
#guard execCoreVm (encodeU64LE lqb0Magic ++ encodeU64LE 0) [] 0 16 4096 ==
  some (lqb0StatusStuck, none)
#guard execCoreVm
    (encodeU64LE (lqb0Magic ||| (1 <<< 32)) ++ encodeU64LE 0 ++
      encodeU64LE (5 ||| (6 <<< 8))) [] 0 16 4096 ==
  some (lqb0StatusStuck, none)

-- `fuel = 0` -> status 2 (`OUT_OF_FUEL`), undersized workspace -> status 3 (`WORK_TOO_SMALL`)
#guard execCoreVm (modBytes progCopyXor) sampleInBytes 8 0
    (requiredWorkLen (4 + 4 + 8) 4) == some (lqb0StatusOutOfFuel, none)
#guard execCoreVm (modBytes progCopyXor) sampleInBytes 8 64
    (requiredWorkLen (4 + 4 + 8) 4 - 1) == some (lqb0StatusWorkTooSmall, none)

/-! ## 5. Certified `SoundInterp`, `Det.soundOutcome_det`, & `evalFuelFree` Witnesses (`<= std3`) -/

private theorem hCopyXorSafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, rfl⟩

private theorem hCopyXorDom : CoreVmDom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨2 ^ 6, by decide, rfl⟩

private theorem hAllOpsSafe : CallSafe (encodeMod0 progAllOps) allOpsIn 16 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, rfl⟩

private theorem hAllOpsDom : CoreVmDom (encodeMod0 progAllOps) allOpsIn 16 :=
  ⟨2 ^ 6, by decide, rfl⟩

theorem test_coreVmQbeInterp_copyXor :
    coreVmQbeInterp.run (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXorSafe hCopyXorDom =
      (4, sampleOutBuf) := by
  rw [← coreVmQbeInterp_eq_evalFuelFree _ _ _ hCopyXorSafe hCopyXorDom]
  exact evalFuelFree_eq_of_runSafe (e := 6) rfl _

theorem test_coreVmQbeInterp_allOps :
    coreVmQbeInterp.run (encodeMod0 progAllOps) allOpsIn 16 hAllOpsSafe hAllOpsDom =
      (0x123456F5, allOpsExpectedOut) := by
  rw [← coreVmQbeInterp_eq_evalFuelFree _ _ _ hAllOpsSafe hAllOpsDom]
  exact evalFuelFree_eq_of_runSafe (e := 6) rfl _

theorem test_coreVm_soundInterp_det :
    refInterp.run (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXorSafe trivial =
      coreVmQbeInterp.run (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXorSafe hCopyXorDom :=
  soundInterp_det refInterp coreVmQbeInterp _ _ _ hCopyXorSafe trivial hCopyXorDom
    hCopyXorSafe.toSingleton

theorem test_coreVm_soundFuelInterp_det {prog inBuf scrLen f₁ f₂ : Nat} {out₁ out₂ : Nat × Nat}
    (h₁ : refFuelInterp.run prog inBuf scrLen f₁ = .ok out₁)
    (h₂ : coreVmQbeFuelInterp.run prog inBuf scrLen f₂ = .ok out₂) :
    out₁ = out₂ :=
  soundFuelInterp_det refFuelInterp coreVmQbeFuelInterp h₁ h₂

theorem test_coreVm_cannot_ok_trap (fuel : Nat) (out : Nat × Nat) :
    coreVmQbeFuelInterp.run (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 fuel ≠ .ok out := by
  refine coreVmQbeFuelInterp.not_ok_of_not_safe ?_
  intro hsafe
  exact runSafeLqb0_ne_stuck hsafe 32 rfl

theorem test_coreVmCert_closed : CoreVmCert := coreVmCert

/-! ## 6. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 test_coreVmQbeInterp_copyXor
#assert_std3 test_coreVmQbeInterp_allOps
#assert_std3 test_coreVm_soundInterp_det
#assert_std3 test_coreVm_soundFuelInterp_det
#assert_std3 test_coreVm_cannot_ok_trap
#assert_std3 test_coreVmCert_closed
#assert_std3 coreVmCert

end LeanQbeTest.T.LkM1CoreVmTest
