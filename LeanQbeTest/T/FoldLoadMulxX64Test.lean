/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.FoldLoadMulx
import LeanQbe.T.Amd64.FoldLoadMulxHostLemmas
import LeanQbe.T.Amd64.FoldLoadMulxLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.Codec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.FoldLoadMulx
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.Codec

/-!
# SysV x86-64 `foldLoadMulxDirs` Unit Tests & Axiom Audit (`FoldLoadMulxX64Test`)

Kernel-reducible (`rfl`) and `#guard` unit tests verifying:
1. `W64` and `W32` folding for both `r = rlo` and `r = rhi`, including `8(%rsp)` and SIB addressing;
2. Soundness rejections: `r = .rdx`, `r ∉ {rlo, rhi}`, `%rip`-relative / label displacements,
   intervening `.label`, and mismatched widths never fold;
3. `AsmV2` (`lowerDirectives`, `assembleX64With`, `assembleDirectivesToElf64`) encodes folded
   `mulx mem, lo, hi` cleanly for both 64-bit and 32-bit widths and `%rsp`-based memory operands;
4. `#assert_std3` constructive axiom audit on `x64PostPairOk` and all composed soundness theorems.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.FoldLoadMulxX64Test

open Kraken.X64
open LeanQbe.T.Amd64

private def mkMovMem (w : Width) (r : Reg64) (a : AddrExpr) : Directive :=
  .instr (.regular .W64 w (.mov (.reg (.low r w)) (.regOrMem (.mem a))))

private def mkMulxReg (w : Width) (rhi rlo rs : Reg64) : Directive :=
  .instr (.regular .W64 w (.mulx (.low rhi w) (.low rlo w) (.reg (.low rs w))))

private def mkMulxMem (w : Width) (rhi rlo : Reg64) (a : AddrExpr) : Directive :=
  .instr (.regular .W64 w (.mulx (.low rhi w) (.low rlo w) (.mem a)))

private def addrRsp8 : AddrExpr :=
  { disp := .int64 8, base := some (.reg .rsp), idx := none }

private def addrRdi : AddrExpr :=
  { disp := .int64 0, base := some (.reg .rdi), idx := none }

private def addrSib : AddrExpr :=
  { disp := .int64 16, base := some (.reg .rsi), idx := some ⟨.rcx, .W64⟩ }

private def addrRipRel : AddrExpr :=
  { disp := .label "sym", base := some .rip, idx := none }

private def addrLabDisp : AddrExpr :=
  { disp := .label "sym", base := some (.reg .rdi), idx := none }

private def xRet : Directive := .instr (.regular .W64 .W64 .ret)

/-! ## 1. Positive Folding Cases (`W64` & `W32`, `r = rlo` & `r = rhi`, `8(%rsp)`, SIB) -/

-- W64, r = rlo, 8(%rsp)
example :
    foldLoadMulxDirs [mkMovMem .W64 .rax addrRsp8, mkMulxReg .W64 .rcx .rax .rax] =
      [mkMulxMem .W64 .rcx .rax addrRsp8] := rfl

-- W64, r = rhi, 8(%rsp)
example :
    foldLoadMulxDirs [mkMovMem .W64 .rcx addrRsp8, mkMulxReg .W64 .rcx .rax .rcx] =
      [mkMulxMem .W64 .rcx .rax addrRsp8] := rfl

-- W64, r = rlo, SIB 16(%rsi,%rcx,8)
example :
    foldLoadMulxDirs [mkMovMem .W64 .r8 addrSib, mkMulxReg .W64 .r9 .r8 .r8] =
      [mkMulxMem .W64 .r9 .r8 addrSib] := rfl

-- W64, r = rlo = rhi
example :
    foldLoadMulxDirs [mkMovMem .W64 .r8 addrRdi, mkMulxReg .W64 .r8 .r8 .r8] =
      [mkMulxMem .W64 .r8 .r8 addrRdi] := rfl

-- W32, r = rlo
example :
    foldLoadMulxDirs [mkMovMem .W32 .rax addrRdi, mkMulxReg .W32 .rcx .rax .rax] =
      [mkMulxMem .W32 .rcx .rax addrRdi] := rfl

-- W32, r = rhi
example :
    foldLoadMulxDirs [mkMovMem .W32 .rcx addrRsp8, mkMulxReg .W32 .rcx .rax .rcx] =
      [mkMulxMem .W32 .rcx .rax addrRsp8] := rfl

-- Back-to-back fold pairs both collapse in one pass
example :
    foldLoadMulxDirs
      [mkMovMem .W64 .r8 addrRsp8, mkMulxReg .W64 .r9 .r8 .r8,
       mkMovMem .W64 .r10 addrSib, mkMulxReg .W64 .r10 .r11 .r10] =
      [mkMulxMem .W64 .r9 .r8 addrRsp8, mkMulxMem .W64 .r10 .r11 addrSib] := rfl

/-! ## 2. Negative Soundness Guards (Must NOT Fold) -/

-- r = .rdx (implicit mulx source clobbered by mov!)
example :
    let ds := [mkMovMem .W64 .rdx addrRsp8, mkMulxReg .W64 .rcx .rdx .rdx]
    foldLoadMulxDirs ds = ds := rfl

example :
    let ds := [mkMovMem .W64 .rdx addrRsp8, mkMulxReg .W64 .rdx .rax .rdx]
    foldLoadMulxDirs ds = ds := rfl

-- r ∉ {rlo, rhi} (r remains live after mulx)
example :
    let ds := [mkMovMem .W64 .r8 addrRsp8, mkMulxReg .W64 .rcx .rax .r8]
    foldLoadMulxDirs ds = ds := rfl

-- r ≠ rs (unrelated mov)
example :
    let ds := [mkMovMem .W64 .r8 addrRsp8, mkMulxReg .W64 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

-- %rip-relative address (x64AddrPure = false)
example :
    let ds := [mkMovMem .W64 .rax addrRipRel, mkMulxReg .W64 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

-- Label displacement (x64AddrPure = false)
example :
    let ds := [mkMovMem .W64 .rax addrLabDisp, mkMulxReg .W64 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

-- Intervening label (branch target between mov and mulx)
example :
    let ds := [mkMovMem .W64 .rax addrRsp8, .label ".Lmid", mkMulxReg .W64 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

-- Width mismatch (W32 mov + W64 mulx, and W64 mov + W32 mulx)
example :
    let ds := [mkMovMem .W32 .rax addrRdi, mkMulxReg .W64 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

example :
    let ds := [mkMovMem .W64 .rax addrRdi, mkMulxReg .W32 .rcx .rax .rax]
    foldLoadMulxDirs ds = ds := rfl

/-! ## 3. AsmV2 Encoding & ELF64 Emission Smoke Checks on Folded `mulx mem` -/

private def foldedTestDirs : List Directive :=
  .label "mulx_fold_smoke" ::
    foldLoadMulxDirs [
      mkMovMem .W64 .rax addrRsp8, mkMulxReg .W64 .rcx .rax .rax,
      mkMovMem .W64 .r8 addrSib, mkMulxReg .W64 .r9 .r8 .r8,
      mkMovMem .W32 .r10 addrRdi, mkMulxReg .W32 .r10 .r11 .r10,
      xRet
    ]

#guard foldedTestDirs.length == 5

#guard
  match LeanQbe.T.Amd64.AsmV2.assembleX64With {} foldedTestDirs none with
  | .ok blob => blob.bytes.size > 0
  | .error _ => false

#guard
  match LeanQbe.T.Amd64.AsmV2.lowerDirectives ["mulx_fold_smoke"] foldedTestDirs with
  | .ok m => m.bytes.size > 0
  | .error _ => false

#guard
  match LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 ["mulx_fold_smoke"] foldedTestDirs with
  | .ok elf => elf.size > 64
  | .error _ => false

/-! ## 4. Constructive Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Amd64.foldLoadMulxStep_effects_iff
#assert_std3 LeanQbe.T.Amd64.foldLoadMulxDirs_filterMap_label
#assert_std3 LeanQbe.T.Amd64.label_mem_foldLoadMulxDirs_iff
#assert_std3 LeanQbe.T.Amd64.foldLoadMulxDirs_labelsUnique
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_fold_correct
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_fold_tables_correct
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_fold_tables_ro_correct
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_fold_gen_correct
#assert_std3 LeanQbe.T.Amd64.x64PostPairOk
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_tables_correct
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_tables_ro_correct
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_gen_correct

end LeanQbeTest.T.FoldLoadMulxX64Test

end
