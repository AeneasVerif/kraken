module

import LeanQbe.T.Arm64.Native.AbiClean
import LeanQbe.T.Arm64.Examples.NativeCollatz
import LeanQbe.T.Arm64.LratBytes
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64AbiCleanTest

open Kraken.AArch64
open LeanQbe.T.Arm64.Native

private def x0 : RegOrZr .W64 := .low (.reg .X0) .W64
private def x18Zr : RegOrZr .W64 := .low (.reg .X18) .W64
private def w18Zr : RegOrZr .W32 := .low (.reg .X18) .W32
private def x18Sp : RegOrSp .W64 := .low (.reg .X18) .W64
private def x30Zr : RegOrZr .W64 := .low (.reg .X30) .W64
private def sp64 : RegOrSp .W64 := .low .SP .W64

theorem empty_clean : abiClean [] = true := by t_kernel_rfl
#assert_std3 empty_clean

theorem scalar_and_x18_read_clean :
    abiClean [
      .label "f",
      .instr ⟨.W64, .MOVZ x0 (.int64 1) .LSL0⟩,
      .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) x18Sp (.imm ⟨.int64 0, .S0⟩)⟩,
      .instr ⟨.W64, .STR x0 ⟨x18Sp, .imm ⟨.int64 0, none⟩⟩⟩,
      .instr ⟨.W64, .RET x30Zr⟩
    ] = true := by t_kernel_rfl
#assert_std3 scalar_and_x18_read_clean

theorem collatz_abiClean :
    abiClean LeanQbe.T.Arm64.Examples.NativeCollatz.collatzCert.code = true := by
  t_kernel_rfl
#assert_std3 collatz_abiClean

theorem lratBytes_abiClean :
    abiClean LeanQbe.T.Arm64.LratBytes.lratCert.code = true := by
  t_kernel_rfl
#assert_std3 lratBytes_abiClean

theorem rejects_movz_x18 :
    abiClean [.instr ⟨.W64, .MOVZ x18Zr (.int64 1) .LSL0⟩] = false := by t_kernel_rfl
#assert_std3 rejects_movz_x18

theorem rejects_movz_w18 :
    abiClean [.instr ⟨.W32, .MOVZ w18Zr (.int64 1) .LSL0⟩] = false := by t_kernel_rfl
#assert_std3 rejects_movz_w18

theorem rejects_add_e_x18 :
    abiClean [
      .instr ⟨.W64, .ADD_e x18Sp sp64 (.imm ⟨.int64 8, .S0⟩)⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_add_e_x18

theorem rejects_ldr_x18 :
    abiClean [
      .instr ⟨.W64, .LDR x18Zr (.addr ⟨sp64, .imm ⟨.int64 0, none⟩⟩)⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_ldr_x18

theorem rejects_ldp_dst2_x18 :
    abiClean [
      .instr ⟨.W64, .LDP x0 x18Zr ⟨sp64, .imm ⟨.int64 0, none⟩⟩⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_ldp_dst2_x18

theorem rejects_str_pre_x18 :
    abiClean [
      .instr ⟨.W64, .STR x0 ⟨x18Sp, .imm ⟨.int64 16, some .Pre⟩⟩⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_str_pre_x18

theorem rejects_ldr_post_x18 :
    abiClean [
      .instr ⟨.W64, .LDR x0 (.addr ⟨x18Sp, .imm ⟨.int64 16, some .Post⟩⟩)⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_ldr_post_x18

theorem rejects_raw_fmov_d8_bytes :
    abiClean [.byteArray (ByteArray.mk #[0x08, 0x00, 0x67, 0x9e])] = false := by t_kernel_rfl
#assert_std3 rejects_raw_fmov_d8_bytes

theorem rejects_raw_msr_fpcr_bytes :
    abiClean [.byteArray (ByteArray.mk #[0x00, 0x44, 0x1b, 0xd5])] = false := by t_kernel_rfl
#assert_std3 rejects_raw_msr_fpcr_bytes

theorem rejects_raw_word :
    abiClean [.word 4 (.int64 0)] = false := by t_kernel_rfl
#assert_std3 rejects_raw_word

theorem rejects_mixed_prog_with_x18 :
    abiClean [
      .label "f",
      .instr ⟨.W64, .MOVZ x18Zr (.int64 0) .LSL0⟩,
      .instr ⟨.W64, .RET x30Zr⟩
    ] = false := by t_kernel_rfl
#assert_std3 rejects_mixed_prog_with_x18

end LeanQbeTest.T.Arm64AbiCleanTest
