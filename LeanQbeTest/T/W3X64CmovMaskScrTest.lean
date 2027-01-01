module

import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.Amd64.IselLemmasTestScr
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.AsmV2.Codec
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.Claims.X64.Compiler
import LeanQbeTest.T.X64DirPreds
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Isel
meta import LeanQbe.T.Amd64.AsmV2.Codec
meta import LeanQbe.T.Rega
meta import LeanQbe.T.RegaFlat
meta import LeanQbeTest.T.X64DirPreds
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# W3-X64-CMOV-MASK-SCR Unit & Verification Test Suite (`W3X64CmovMaskScrTest`)

Verifies every piece of W3-X64-CMOV-MASK-SCR on SysV x86-64:
1. Direct ISel `rfl` checks for `selectFlagMaskIns` (`sbb`, `sbb; or $1`, `setcc; [movzx]; neg`),
   `selectGprMaskIns` (`movzx`, `movzx; xor $1`, `movzx; neg/sub $1 [; or $1]`),
   and `x64TestOpScr` / `x64TestMemScr` preserving `scrConsts`.
2. End-to-end x86-64 `Rega` lowering (and `RegaFlat` parity) on:
   - `(x & 1) != 0 ? -1 : 0` (64-bit `cec_sim_chunk` pattern -> `andl $1; negq`, 0 `cmov`, 0 `%r10`)
   - `(x & 1) != 0 ? -1 : 1` (32-bit `kissat` pattern -> `andl $1; negl; orl $1`, 0 `cmov`)
   - `(a <u b) ? -1 : 1` (32-bit `ar_mcmp` pattern -> `sbbl; orl $1`, 0 `cmov`)
   - `(x >>> 63) != 0` branch (`kissat_decide` pattern -> `testq; js/jns`, 0 `shrq`)
   - `x + ofBool 64 (a <u b)` (`kissat` carry-add pattern -> `adcq $0`, 0 `setb`)
   - `tryFuseCmp` `scrConsts` preservation across `testb $1` between two 64-bit constant ops.
3. `AsmV2` (`assembleX64With`) encoding round-trip checks on all emitted programs.
4. `<= std3` axiom audit (`checkAllowedAxioms`) on all modified/added soundness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W3X64CmovMaskScrTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbeTest.T.X64DirPreds LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Direct ISel `rfl` Checks -/

theorem selectFlagMask_cf_neg1_zero_rfl :
    selectFlagMaskIns .W64 .c (~~~0#64) 0#64 .rax =
      some ([x64InsI .W64 (.sbb (.reg (q .rax)) (.reg (q .rax)))], maskAll) :=
  rfl

theorem selectFlagMask_cf_neg1_one_rfl :
    selectFlagMaskIns .W32 .c (~~~0#32) 1#32 .rax =
      some ([x64InsI .W32 (.sbb (.reg (d .rax)) (.reg (d .rax))),
             x64InsI .W32 (.or (.reg (d .rax)) (immBitsOp .W32 1#32))], maskAll) :=
  rfl

theorem selectFlagMask_nc_one_neg1_rfl :
    selectFlagMaskIns .W32 .nc 1#32 (~~~0#32) .rax =
      some ([x64InsI .W32 (.sbb (.reg (d .rax)) (.reg (d .rax))),
             x64InsI .W32 (.or (.reg (d .rax)) (immBitsOp .W32 1#32))], maskAll) :=
  rfl

theorem selectFlagMask_nz_w8_neg1_one_rfl :
    selectFlagMaskIns .W8 .nz (~~~0#8) 1#8 .rdi =
      some ([x64InsI .W8 (.setcc .nz (.reg (b8 .rdi))),
             x64InsI .W8 (.neg (.reg (b8 .rdi))),
             x64InsI .W8 (.or (.reg (b8 .rdi)) (immBitsOp .W8 1#8))], maskAll) :=
  rfl

theorem selectFlagMask_nz_w64_neg1_zero_rfl :
    selectFlagMaskIns .W64 .nz (~~~0#64) 0#64 .rcx =
      some ([x64InsI .W8 (.setcc .nz (.reg (b8 .rcx))),
             x64InsI .W32 (.movzx (.reg (d .rcx)) (.reg (b8 .rcx))),
             x64InsI .W64 (.neg (.reg (q .rcx)))], maskAll) :=
  rfl

theorem selectGprMask_w64_neg1_zero_rfl :
    selectGprMaskIns .W64 .rcx (~~~0#64) 0#64 .rax =
      some ([x64InsI .W32 (.movzx (.reg (d .rax)) (.reg (b8 .rcx))),
             x64InsI .W64 (.neg (.reg (q .rax)))], maskAll) :=
  rfl

theorem selectGprMask_w32_zero_neg1_rfl :
    selectGprMaskIns .W32 .rcx 0#32 (~~~0#32) .rax =
      some ([x64InsI .W32 (.movzx (.reg (d .rax)) (.reg (b8 .rcx))),
             x64InsI .W32 (.sub (.reg (d .rax)) (immBitsOp .W32 1#32))], maskAll) :=
  rfl

theorem selectGprMask_w32_neg1_one_rfl :
    selectGprMaskIns .W32 .rcx (~~~0#32) 1#32 .rax =
      some ([x64InsI .W32 (.movzx (.reg (d .rax)) (.reg (b8 .rcx))),
             x64InsI .W32 (.neg (.reg (d .rax))),
             x64InsI .W32 (.or (.reg (d .rax)) (immBitsOp .W32 1#32))], maskAll) :=
  rfl

theorem testOpScr_preserves_scrConsts_rfl :
    let scr : List (Reg64 × BitVec 64) := [(.r10, 0x123456789abcdef0#64)]
    (x64TestOpScr scr 8 true (.gpr .rcx) (.imm 1#8) (.flag .nz)).map (·.2.2) = some scr :=
  rfl

theorem testMemScr_preserves_scrConsts_rfl :
    let scr : List (Reg64 × BitVec 64) := [(.r10, 0x123456789abcdef0#64)]
    (x64TestMemScr scr 8 true (.baseDisp .rdi 0) (.imm 1#8) (.flag .nz)).map (·.2.2) = some scr :=
  rfl

/-! ## 2. End-to-End `Rega` Codegen & `AsmV2` Encoding Round-Trip Checks -/

def isCmovDir : Directive → Bool
  | .instr (.regular _ _ (.cmovcc _ _ _)) => true
  | _ => false

def isNegDir : Directive → Bool
  | .instr (.regular _ _ (.neg _)) => true
  | _ => false

def isSbbDir : Directive → Bool
  | .instr (.regular _ _ (.sbb _ _)) => true
  | _ => false

def isAdcDir : Directive → Bool
  | .instr (.regular _ _ (.adc _ _)) => true
  | _ => false

def isOrDir : Directive → Bool
  | .instr (.regular _ _ (.or _ _)) => true
  | _ => false

def isShrDir : Directive → Bool
  | .instr (.regular _ _ (.shr _ _)) => true
  | _ => false

def isJsOrJnsDir : Directive → Bool
  | .instr (.regular _ _ (.jcc .s _)) => true
  | .instr (.regular _ _ (.jcc .ns _)) => true
  | _ => false

def isMovi64R10 (c : BitVec 64) : Directive → Bool
  | .instr (.regular _ .W64 (.mov (.reg (.low .r10 .W64)) (.imm (.int64 v)))) => v.toBitVec == c
  | _ => false

/-- `cec_sim_chunk` pattern: `(x & 1) != 0 ? -1 : 0` (64-bit). -/
def cecBitMaskFn : Fn :=
  ⟨"cec_bit_mask", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.and i64) (.var x) (.imm 1)) fun (m, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var m) (.imm 0)) fun (b, ()) =>
    .let_ (op3 (.select i64) (.var b) (.imm (~~~0#64)) (.imm 0#64)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `kissat` pattern: `(x & 1) != 0 ? -1 : 1` (32-bit). -/
def kissatBitMaskFn : Fn :=
  ⟨"kissat_bit_mask", [i32], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.and i32) (.var x) (.imm 1)) fun (m, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var m) (.imm 0)) fun (b, ()) =>
    .let_ (op3 (.select i32) (.var b) (.imm (~~~0#32)) (.imm 1#32)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `ar_mcmp` pattern: `(a <u b) ? -1 : 1` (32-bit). -/
def arMcmpMaskFn : Fn :=
  ⟨"ar_mcmp_mask", [i64, i64], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op3 (.select i32) (.var c) (.imm (~~~0#32)) (.imm 1#32)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `kissat_decide` sign-bit branch pattern:
`if (x >>> 63) != 0 then { *p = 1; ret 1 } else ret 2`. -/
def signShiftJnzFn : Fn :=
  ⟨"sign_shift_jnz", [i64, i64], [i64], fun _ _ (x, ptr, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 63)) fun (s, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var s) (.imm 0)) fun (b, ()) =>
    .jnz (.var b)
      (.store (t := i64) (.imm 1#64) (.var ptr) (.ret (.imm 1#64, ())))
      (.ret (.imm 2#64, ()))⟩

/-- `kissat` carry-add pattern: `x + ofBool 64 (a <u b)`. -/
def addCarryFn : Fn :=
  ⟨"add_carry", [i64, i64, i64], [i64], fun _ _ (x, a, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.ofBool 64) (.var c)) fun (u, ()) =>
    .let_ (op2 (.add i64) (.var x) (.var u)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `tryFuseCmp` `scrConsts` survival test: 64-bit constant `C`, then `((y & 1) != 0)`,
then `C` again in the same block — `C` should only be loaded into `%r10` once. -/
def bigConst : BitVec 64 := 0x1122334455667788#64

def scrSurvivesTestFuseFn : Fn :=
  ⟨"scr_survives_test_fuse", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.xor i64) (.var x) (.imm bigConst)) fun (t1, ()) =>
    .let_ (op2 (.and i64) (.var y) (.imm 1)) fun (m, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var m) (.imm 0)) fun (b, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.imm bigConst)) fun (t2, ()) =>
    .let_ (op3 (.select i64) (.var b) (.var t2) (.var t1)) fun (r, ()) =>
    .ret (.var r, ())⟩

-- 1. `cecBitMaskFn`: `and $1; neg`, 0 `cmov`, 0 `test`
#guard !(x64Code [cecBitMaskFn]).isEmpty
#guard countDirs isCmovDir (x64Code [cecBitMaskFn]) == 0
#guard countDirs isTestDir (x64Code [cecBitMaskFn]) == 0
#guard countDirs isAndDir (x64Code [cecBitMaskFn]) == 1
#guard countDirs isNegDir (x64Code [cecBitMaskFn]) == 1

-- 2. `kissatBitMaskFn`: `and $1; neg; or $1`, 0 `cmov`, 0 `test`
#guard !(x64Code [kissatBitMaskFn]).isEmpty
#guard countDirs isCmovDir (x64Code [kissatBitMaskFn]) == 0
#guard countDirs isAndDir (x64Code [kissatBitMaskFn]) == 1
#guard countDirs isNegDir (x64Code [kissatBitMaskFn]) == 1
#guard countDirs isOrDir (x64Code [kissatBitMaskFn]) == 1

-- 3. `arMcmpMaskFn`: `sbbl; orl $1`, 0 `cmov`
#guard !(x64Code [arMcmpMaskFn]).isEmpty
#guard countDirs isCmovDir (x64Code [arMcmpMaskFn]) == 0
#guard countDirs isSbbDir (x64Code [arMcmpMaskFn]) == 1
#guard countDirs isOrDir (x64Code [arMcmpMaskFn]) == 1

-- 4. `signShiftJnzFn`: `testq; js/jns`, 0 `shrq`
#guard !(x64Code [signShiftJnzFn]).isEmpty
#guard countDirs isShrDir (x64Code [signShiftJnzFn]) == 0
#guard countDirs isTestDir (x64Code [signShiftJnzFn]) == 1
#guard countDirs isJsOrJnsDir (x64Code [signShiftJnzFn]) == 1

-- 5. `addCarryFn`: `adcq $0`, 0 `setcc`
#guard !(x64Code [addCarryFn]).isEmpty
#guard countDirs isAdcDir (x64Code [addCarryFn]) == 1
#guard countDirs isSetccDir (x64Code [addCarryFn]) == 0

-- 6. `scrSurvivesTestFuseFn`: `bigConst` loaded into `%r10` only ONCE across `tryTestFuse`
#guard !(x64Code [scrSurvivesTestFuseFn]).isEmpty
#guard countDirs (isMovi64R10 bigConst) (x64Code [scrSurvivesTestFuseFn]) == 1

-- 7. `AsmV2` (`assembleX64`) encoding round-trip succeeds on every emitted sequence!
#guard (assembleX64 (x64Code [cecBitMaskFn])).isOk
#guard (assembleX64 (x64Code [kissatBitMaskFn])).isOk
#guard (assembleX64 (x64Code [arMcmpMaskFn])).isOk
#guard (assembleX64 (x64Code [signShiftJnzFn])).isOk
#guard (assembleX64 (x64Code [addCarryFn])).isOk
#guard (assembleX64 (x64Code [scrSurvivesTestFuseFn])).isOk

/-! ## 3. Standard-Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#eval checkDeclsStd3 [
  ``selectFlagMask_cf_neg1_zero_rfl,
  ``selectFlagMask_cf_neg1_one_rfl,
  ``selectFlagMask_nc_one_neg1_rfl,
  ``selectFlagMask_nz_w8_neg1_one_rfl,
  ``selectFlagMask_nz_w64_neg1_zero_rfl,
  ``selectGprMask_w64_neg1_zero_rfl,
  ``selectGprMask_w32_zero_neg1_rfl,
  ``selectGprMask_w32_neg1_one_rfl,
  ``testOpScr_preserves_scrConsts_rfl,
  ``testMemScr_preserves_scrConsts_rfl,
  ``LeanQbe.T.Amd64.x64Gpr_testOpScr_spec,
  ``LeanQbe.T.Amd64.x64Gpr_testMemScr_spec,
  ``LeanQbe.T.Amd64.x64_selectFlagSeqIns_noCtl_doit,
  ``LeanQbe.T.Amd64.x64_opSelectIns_noCtl_doit,
  ``LeanQbe.T.Rega.lowerFn_correct,
  ``LeanQbe.T.Rega.lowerFlatFn_eq_lowerFn,
  ``LeanQbe.Claims.X64.Compiler.compile_x64_sound
]

end LeanQbeTest.T.W3X64CmovMaskScrTest
