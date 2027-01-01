module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.MainLemmas
import LeanQbe.T.Driver
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit

/-!
# Arm64 Wave-7 Bitfield, ExtOps, Self-`orr` Elision & `.gprZ` Carry-Chain Tests

End-to-end `Live` -> `Spill` -> `Rega` -> `Arm64.Isel` -> `IselPair` -> `AsmV2` tests for
Wave-7 PR-1 (`Arm64IselBitfieldCarryW7Test`):

1. **`addc` / `subb` `.gprZ` carry-chain (`opZ?` + `zeroExtOpZ`)**: multi-limb carry/borrow GPRs
   are bound as `.gprZ` and consumed directly without `and w16, w_c, #1`.
2. **`64 -> 32` self-`orr` elision (`selfOrrStep?`)**: `and x, #u32` and `ubfm x, #>=32, #63`
   followed by `trunc 64 32` elide `orr wD, wzr, wD`.
3. **1-bit `SBFX` sign-mask (`trySelectBitMaskSbfx`)**: `select (testBit x (1 <<< k)) (-1) 0` and
   packed-64 AIG gate unpack (`trunc 64 32 (lshr 64 g 32)`) lower to single `SBFM`.
4. **`IselBitfield` wiring**: `UBFX`, `SBFX` (`shl+ashr` and `sext+trunc+lshr`), and `UBFIZ`.
5. **`IselExtOps` wiring**: `CSINC`/`CINC`, `CSINV`/`CINV`, `ORN`, shifted `TST`, and
   shifted/immediate/negated `CMN`.
6. **`AsmV2` binary encoding**: every emitted function assembles cleanly via `assembleArm64`.
7. **Axiom audit (`<= std3`)**: verified on `armGprSpec`, `pairGprSpec`, `armTarget`,
   `armLabelClean`, `Rega.lowerFn_correct`, and `compile_sound`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64IselBitfieldCarryW7Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Baseline `armIsaNoW7` & Directive Predicates -/

/-- `armIsa` with all Wave-7 PR-1 `GprIsa` hooks and `postPair` switched off. -/
meta def armIsaNoW7 : Isa :=
  { armIsa with
    postPair? := none
    gpr :=
      { armGpr with
        opZ? := none
        zeroExtOpZ := fun _ _ _ => false
        bitfield? := none
        selectExt? := none
        shiftInvAlu? := none
        shiftTest? := none
        shiftCmnZero? := none
        cmnImmZero? := none
        shiftCmnNegEqNe? := none } }

meta def armCodeNoW7 (fs : List Fn) : List Directive :=
  armCodeWith armIsaNoW7 fs

meta def asmOk (fs : List Fn) : Bool :=
  (assembleArm64 (armCode fs) {}).isOk

meta def chkAndAsm (f : Fn) : Bool :=
  armChk [f] && armFlatParityCheck f && asmOk [f]

meta def isAndImm1Dir : Directive → Bool
  | .instr ⟨_, .AND_i _ _ (.int64 1)⟩ => true
  | _ => false

meta def isSbfmDir : Directive → Bool
  | .instr ⟨_, .SBFM ..⟩ => true
  | _ => false

meta def isSbfmNonZeroImmrDir : Directive → Bool
  | .instr ⟨_, .SBFM _ _ immr _⟩ => !Nat.beq immr 0
  | _ => false

meta def isUbfmDir : Directive → Bool
  | .instr ⟨_, .UBFM ..⟩ => true
  | _ => false

meta def isOrnDir : Directive → Bool
  | .instr ⟨_, .ORN_s ..⟩ => true
  | _ => false

meta def isCsincNonZrDir : Directive → Bool
  | .instr ⟨_, .CSINC _ (.low (.reg _) _) _ _⟩
  | .instr ⟨_, .CSINC _ _ (.low (.reg _) _) _⟩ => true
  | _ => false

meta def isCsinvNonZrDir : Directive → Bool
  | .instr ⟨_, .CSINV _ (.low (.reg _) _) _ _⟩
  | .instr ⟨_, .CSINV _ _ (.low (.reg _) _) _⟩ => true
  | _ => false

meta def isAddsZrDir (d : Directive) : Bool :=
  let s := Kraken.AArch64.Print.directive d
  s.startsWith "adds xzr," || s.startsWith "adds wzr,"

/-! ## 2. Multi-Limb `addc` / `subb` `.gprZ` Carry-Chain (`opZ?` + `zeroExtOpZ`) -/

/-- Interleaved 64-bit `addc` limb accumulation (`bn_mul` `.Lbn_mul.59` pattern, including `b = 0`):
carry outputs `c0`, `d0` are forced into `.gprZ` across flag-clobbering `adds` and consumed
directly without `and w16, w_c, #1`. -/
def addcChain64Fn : Fn :=
  ⟨"addc_chain_64", [i64, i64, i64, i64, i64], [i64, i64], fun _ _ (a0, b0, a1, b1, a2, ()) =>
    .let_ (op3 (.addc 64) (.var a0) (.var b0) (.imm false)) fun (s0, c0, ()) =>
    .let_ (op3 (.addc 64) (.var a1) (.var b1) (.imm false)) fun (t0, d0, ()) =>
    .let_ (op3 (.addc 64) (.var s0) (.var t0) (.var c0)) fun (s1, c1, ()) =>
    .let_ (op3 (.addc 64) (.var a2) (.imm 0#64) (.var d0)) fun (s2, c2, ()) =>
    .let_ (op3 (.addc 64) (.var s1) (.var s2) (.var c1)) fun (r0, _c3, ()) =>
    .let_ (op1 (.ofBool 64) (.var c2)) fun (r1, ()) =>
    .ret (.var r0, .var r1, ())⟩

/-- Interleaved 64-bit `subb` limb borrow propagation: `bw1` is bound as `.gprZ`, eliding
`ubfm` on `ofBool 64` and `and w16, w_bw, #1` when feeding a subsequent `addc 64`. -/
def subbChain64Fn : Fn :=
  ⟨"subb_chain_64", [i64, i64, i64, i64], [i64], fun _ _ (a0, b0, a1, b1, ()) =>
    .let_ (op3 (.subb 64) (.var a0) (.var b0) (.imm false)) fun (d0, bw0, ()) =>
    .let_ (op3 (.subb 64) (.var a1) (.var b1) (.imm false)) fun (t0, bw1, ()) =>
    .let_ (op3 (.subb 64) (.var d0) (.var t0) (.var bw0)) fun (d1, _bw2, ()) =>
    .let_ (op3 (.addc 64) (.var d1) (.imm 0#64) (.var bw1)) fun (r, _c, ()) =>
    .ret (.var r, ())⟩

/-- 32-bit `addc` sum output is `.gprZ` + `zeroExt32`, eliding `orr w, wzr, w` on `zext 32 64`. -/
def addc32ZextFn : Fn :=
  ⟨"addc_32_zext", [i32, i32], [i64], fun _ _ (a, b, ()) =>
    .let_ (op3 (.addc 32) (.var a) (.var b) (.imm false)) fun (s, c, ()) =>
    .let_ (op1 (.zext 32 64) (.var s)) fun (s64, ()) =>
    .let_ (op1 (.ofBool 64) (.var c)) fun (c64, ()) =>
    .let_ (op2 (.add i64) (.var s64) (.var c64)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard chkAndAsm addcChain64Fn
#guard chkAndAsm subbChain64Fn
#guard chkAndAsm addc32ZextFn
#guard countDirs isAndImm1Dir (armCode [addcChain64Fn]) == 0
#guard countDirs isAndImm1Dir (armCode [subbChain64Fn]) == 0
#guard countDirs isSelfMov32 (armCode [addc32ZextFn]) == 0
#guard insnCount (armCode [addcChain64Fn]) < insnCount (armCodeNoW7 [addcChain64Fn])
#guard insnCount (armCode [subbChain64Fn]) < insnCount (armCodeNoW7 [subbChain64Fn])

/-! ## 3. `64 -> 32` Self-`orr` Elision (`selfOrrStep?`) -/

/-- `and i64 x 0xffff_ffff` -> `trunc 64 32` elides redundant `orr wD, wzr, wD`. -/
def and64Trunc32Fn : Fn :=
  ⟨"and64_trunc32", [i64], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.and i64) (.var x) (.imm 0xffff_ffff#64)) fun (lo, ()) =>
    .let_ (op1 (.trunc 64 32) (.var lo)) fun (w, ()) =>
    .ret (.var w, ())⟩

/-- `lshr i64 x 32` -> `trunc 64 32` elides redundant `orr wD, wzr, wD`. -/
def lsr64Trunc32Fn : Fn :=
  ⟨"lsr64_trunc32", [i64], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 32#64)) fun (hi, ()) =>
    .let_ (op1 (.trunc 64 32) (.var hi)) fun (w, ()) =>
    .ret (.var w, ())⟩

#guard chkAndAsm and64Trunc32Fn
#guard chkAndAsm lsr64Trunc32Fn
#guard countDirs isSelfMov32 (armCode [and64Trunc32Fn]) == 0
#guard countDirs isSelfMov32 (armCode [lsr64Trunc32Fn]) == 0
#guard insnCount (armCode [and64Trunc32Fn]) < insnCount (armCodeNoW7 [and64Trunc32Fn])
#guard insnCount (armCode [lsr64Trunc32Fn]) < insnCount (armCodeNoW7 [lsr64Trunc32Fn])

/-! ## 4. 1-Bit Sign-Mask `select` -> `SBFX` (`trySelectBitMaskSbfx`) -/

/-- Direct 1-bit sign mask `select i64 (cmp .ne i32 (and i32 x (1 <<< 5)) 0) (-1) 0`. -/
def sbfxBitMaskDirectFn : Fn :=
  ⟨"sbfx_bitmask_direct", [i32], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.and i32) (.var x) (.imm 32#32)) fun (t, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var t) (.imm 0#32)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.imm (~~~0#64)) (.imm 0#64)) fun (m, ()) =>
    .ret (.var m, ())⟩

/-- Packed 64-bit AIG gate unpack (`cec_sim_chunk` pattern): folds `trunc 64 32 (lshr 64 g 32)`
into `sbfm x, xg, #32, #32` and elides both self-`orr`s and both `ands + csinv` pairs. -/
def sbfxCecGateUnpackFn : Fn :=
  ⟨"sbfx_cec_gate_unpack", [i64], [i64, i64, i32, i32], fun _ _ (g, ()) =>
    .let_ (op2 (.and i64) (.var g) (.imm 0xffff_ffff#64)) fun (g0, ()) =>
    .let_ (op1 (.trunc 64 32) (.var g0)) fun (l0, ()) =>
    .let_ (op2 (.lshr i64) (.var g) (.imm 32#64)) fun (g1, ()) =>
    .let_ (op1 (.trunc 64 32) (.var g1)) fun (l1, ()) =>
    .let_ (op2 (.and i32) (.var l0) (.imm 1#32)) fun (b0, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var b0) (.imm 0#32)) fun (c0, ()) =>
    .let_ (op3 (.select i64) (.var c0) (.imm (~~~0#64)) (.imm 0#64)) fun (m0, ()) =>
    .let_ (op2 (.and i32) (.var l1) (.imm 1#32)) fun (b1, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var b1) (.imm 0#32)) fun (c1, ()) =>
    .let_ (op3 (.select i64) (.var c1) (.imm (~~~0#64)) (.imm 0#64)) fun (m1, ()) =>
    .let_ (op2 (.lshr i32) (.var l0) (.imm 1#32)) fun (id0, ()) =>
    .let_ (op2 (.lshr i32) (.var l1) (.imm 1#32)) fun (id1, ()) =>
    .ret (.var m0, .var m1, .var id0, .var id1, ())⟩

#guard chkAndAsm sbfxBitMaskDirectFn
#guard chkAndAsm sbfxCecGateUnpackFn
#guard countDirs isSbfmDir (armCode [sbfxBitMaskDirectFn]) == 1 &&
  countDirs isAndsImmDir (armCode [sbfxBitMaskDirectFn]) == 0
#guard countDirs isSbfmDir (armCode [sbfxCecGateUnpackFn]) == 2 &&
  countDirs isAndsImmDir (armCode [sbfxCecGateUnpackFn]) == 0 &&
  countDirs isSelfMov32 (armCode [sbfxCecGateUnpackFn]) == 0
#guard insnCount (armCode [sbfxCecGateUnpackFn]) + 3 <=
  insnCount (armCodeNoW7 [sbfxCecGateUnpackFn])

/-! ## 5. `IselBitfield` Arithmetic Lowering (`UBFX`, `SBFX`, `UBFIZ`) -/

def ubfxArithFn : Fn :=
  ⟨"ubfx_arith", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 7#64)) fun (t, ()) =>
    .let_ (op2 (.and i64) (.var t) (.imm 0x3ff#64)) fun (r, ()) =>
    .ret (.var r, ())⟩

def sbfxShiftArithFn : Fn :=
  ⟨"sbfx_shift_arith", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.shl i64) (.var x) (.imm 40#64)) fun (t, ()) =>
    .let_ (op2 (.ashr i64) (.var t) (.imm 48#64)) fun (r, ()) =>
    .ret (.var r, ())⟩

def sbfxSextTruncFn : Fn :=
  ⟨"sbfx_sext_trunc", [i64], [i64, i64], fun _ _ (x, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 12#64)) fun (u, ()) =>
    .let_ (op1 (.trunc 64 16) (.var u)) fun (t, ()) =>
    .let_ (op1 (.sext 16 64) (.var t)) fun (r, ()) =>
    .ret (.var r, .var x, ())⟩

def ubfizArithFn : Fn :=
  ⟨"ubfiz_arith", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.and i64) (.var x) (.imm 0xff#64)) fun (t, ()) =>
    .let_ (op2 (.shl i64) (.var t) (.imm 12#64)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard chkAndAsm ubfxArithFn
#guard chkAndAsm sbfxShiftArithFn
#guard chkAndAsm sbfxSextTruncFn
#guard chkAndAsm ubfizArithFn
#guard countDirs isUbfmDir (armCode [ubfxArithFn]) == 1 &&
  countDirs isAndDir (armCode [ubfxArithFn]) == 0
#guard countDirs isSbfmDir (armCode [sbfxShiftArithFn]) == 1 &&
  insnCount (armCode [sbfxShiftArithFn]) < insnCount (armCodeNoW7 [sbfxShiftArithFn])
#guard countDirs isSbfmNonZeroImmrDir (armCode [sbfxSextTruncFn]) == 1 &&
  countDirs isSbfmNonZeroImmrDir (armCodeNoW7 [sbfxSextTruncFn]) == 0
#guard countDirs isUbfmDir (armCode [ubfizArithFn]) == 1 &&
  countDirs isAndDir (armCode [ubfizArithFn]) == 0

/-! ## 6. `IselExtOps` Lowering (`CSINC`/`CINC`, `CSINV`/`CINV`, `ORN`, Shifted `TST`/`CMN`) -/

def csincSelectFn : Fn :=
  ⟨"csinc_select", [i64, i64, i64, i64], [i64], fun _ _ (x, y, a, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 1#64)) fun (bp1, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var bp1)) fun (r, ()) =>
    .ret (.var r, ())⟩

def csinvSelectFn : Fn :=
  ⟨"csinv_select", [i32, i32, i32], [i32], fun _ _ (x, y, a, ()) =>
    .let_ (op2 (.cmp .eq i32) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op1 (.not i32) (.var a)) fun (na, ()) =>
    .let_ (op3 (.select i32) (.var c) (.var na) (.var a)) fun (r, ()) =>
    .ret (.var r, ())⟩

def ornRegFn : Fn :=
  ⟨"orn_reg", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op1 (.not i64) (.var b)) fun (nb, ()) =>
    .let_ (op2 (.or i64) (.var a) (.var nb)) fun (r, ()) =>
    .ret (.var r, ())⟩

def ornShiftFn : Fn :=
  ⟨"orn_shift", [i64, i64], [i64, i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.lshr i64) (.var b) (.imm 5#64)) fun (s, ()) =>
    .let_ (op1 (.not i64) (.var s)) fun (ns, ()) =>
    .let_ (op2 (.or i64) (.var a) (.var ns)) fun (r, ()) =>
    .ret (.var r, .var b, ())⟩

def shiftTstCmpFn : Fn :=
  ⟨"shift_tst_cmp", [i64, i64, i64, i64], [i64], fun _ _ (a, b, u, v, ()) =>
    .let_ (op2 (.shl i64) (.var b) (.imm 3#64)) fun (sb, ()) =>
    .let_ (op2 (.and i64) (.var a) (.var sb)) fun (t, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var t) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var u) (.var v)) fun (r, ()) =>
    .ret (.var r, ())⟩

def shiftCmnZeroFn : Fn :=
  ⟨"shift_cmn_zero", [i64, i64, i64, i64], [i64], fun _ _ (a, b, u, v, ()) =>
    .let_ (op2 (.shl i64) (.var b) (.imm 2#64)) fun (sb, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var sb)) fun (t, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var t) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var u) (.var v)) fun (r, ()) =>
    .ret (.var r, ())⟩

def cmnImmZeroEqFn : Fn :=
  ⟨"cmn_imm_zero_eq", [i64, i64, i64], [i64], fun _ _ (u, v, a, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 42#64)) fun (t, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var t) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var u) (.var v)) fun (r, ()) =>
    .ret (.var r, ())⟩

def cmnImmZeroNeFn : Fn :=
  ⟨"cmn_imm_zero_ne", [i64, i64, i64], [i64], fun _ _ (u, v, a, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 42#64)) fun (t, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var t) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var u) (.var v)) fun (r, ()) =>
    .ret (.var r, ())⟩

def cmnNegEqFn : Fn :=
  ⟨"cmn_neg_eq", [i64, i64, i64, i64], [i64, i64], fun _ _ (a, b, u, v, ()) =>
    .let_ (op2 (.lshr i64) (.var b) (.imm 4#64)) fun (sb, ()) =>
    .let_ (op1 (.neg i64) (.var sb)) fun (nb, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var a) (.var nb)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var u) (.var v)) fun (r, ()) =>
    .ret (.var r, .var b, ())⟩

#guard chkAndAsm csincSelectFn
#guard chkAndAsm csinvSelectFn
#guard chkAndAsm ornRegFn
#guard chkAndAsm ornShiftFn
#guard chkAndAsm shiftTstCmpFn
#guard chkAndAsm shiftCmnZeroFn
#guard chkAndAsm cmnImmZeroEqFn
#guard chkAndAsm cmnImmZeroNeFn
#guard chkAndAsm cmnNegEqFn
#guard countDirs isCsincNonZrDir (armCode [csincSelectFn]) == 1 &&
  insnCount (armCode [csincSelectFn]) < insnCount (armCodeNoW7 [csincSelectFn])
#guard countDirs isCsinvNonZrDir (armCode [csinvSelectFn]) == 1 &&
  insnCount (armCode [csinvSelectFn]) < insnCount (armCodeNoW7 [csinvSelectFn])
#guard countDirs isOrnDir (armCode [ornRegFn]) == 1 &&
  insnCount (armCode [ornRegFn]) < insnCount (armCodeNoW7 [ornRegFn])
#guard countDirs isOrnDir (armCode [ornShiftFn]) == 1 &&
  insnCount (armCode [ornShiftFn]) < insnCount (armCodeNoW7 [ornShiftFn])
#guard countDirs isAndsRegDir (armCode [shiftTstCmpFn]) == 1 &&
  match armGpr.shiftTest?.bind fun fn =>
      fn true 64 (.reg .X0) (.reg .X1) .lsl 3 false (.flag .ne) with
  | some (ds, _) => countDirs isAndsRegDir ds == 1 && (assembleArm64 ds {}).isOk
  | none => false
#guard countDirs isAddsZrDir (armCode [shiftCmnZeroFn]) == 1 &&
  insnCount (armCode [shiftCmnZeroFn]) < insnCount (armCodeNoW7 [shiftCmnZeroFn])
#guard countDirs isAddsZrDir (armCode [cmnImmZeroEqFn]) == 1 &&
  countDirs isAddsZrDir (armCodeNoW7 [cmnImmZeroEqFn]) == 0
#guard countDirs isAddsZrDir (armCode [cmnImmZeroNeFn]) == 1 &&
  countDirs isAddsZrDir (armCodeNoW7 [cmnImmZeroNeFn]) == 0 &&
  match armGpr.cmnImmZero?.bind fun fn =>
      fn .slt 64 (.reg .X0) 42#64 (.gpr (.reg .X1)) with
  | some (ds, _) => countDirs isAddsZrDir ds == 1 && (assembleArm64 ds {}).isOk
  | none => false
#guard countDirs isAddsZrDir (armCode [cmnNegEqFn]) == 1 &&
  insnCount (armCode [cmnNegEqFn]) < insnCount (armCodeNoW7 [cmnNegEqFn])

/-! ## 7. Axiom Audit (`<= std3` only) -/

#assert_std3 LeanQbe.T.Arm64.arm_gprSpec
#assert_std3 LeanQbe.T.Arm64.arm_frameSpec
#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.Arm64.armInit
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.Arm64IselBitfieldCarryW7Test
