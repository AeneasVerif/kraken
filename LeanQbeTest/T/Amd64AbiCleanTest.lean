module

import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.Amd64.Examples.NativeCollatz
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64AbiCleanTest

open Kraken.X64
open LeanQbe.T.Amd64.Native

private def rbp64 : Reg .W64 := .low .rbp .W64
private def rax64 : Reg .W64 := .low .rax .W64
private def xmm0 : AvxReg .W128 := .xmm .mm0
private def xmm1 : AvxReg .W128 := .xmm .mm1

theorem empty_clean : abiClean [] = true := by t_kernel_rfl
#assert_std3 empty_clean

theorem scalar_clean :
    abiClean [
      .label "f",
      .instr (.regular .W64 .W64 (.push (.reg rbp64))),
      .instr (.regular .W64 .W64 (.mov (.reg rax64) (.imm (.int64 42)))),
      .instr (.regular .W64 .W64 (.pop (.reg rbp64))),
      .instr (.regular .W64 .W64 .ret)
    ] = true := by t_kernel_rfl
#assert_std3 scalar_clean

theorem int_simd_clean :
    abiClean [
      .instr (.avx .W64 .W128 (.padd .W32 (.avx xmm0) (.avx xmm1))),
      .instr (.avx .W64 .W128 .vzeroupper)
    ] = true := by t_kernel_rfl
#assert_std3 int_simd_clean

theorem collatz_abiClean :
    abiClean LeanQbe.T.Amd64.Examples.NativeCollatz.collatzCert.code = true := by
  t_kernel_rfl
#assert_std3 collatz_abiClean

theorem lratBytes_abiClean :
    abiClean LeanQbe.T.Amd64.LratBytes.lratCert.code = true := by
  t_kernel_rfl
#assert_std3 lratBytes_abiClean

theorem rejects_std :
    abiClean [.instr (.regular .W64 .W64 .std)] = false := by t_kernel_rfl
#assert_std3 rejects_std

theorem rejects_cld :
    abiClean [.instr (.regular .W64 .W64 .cld)] = false := by t_kernel_rfl
#assert_std3 rejects_cld

theorem rejects_movs :
    abiClean [.instr (.regular .W64 .W64 (.movs true))] = false := by t_kernel_rfl
#assert_std3 rejects_movs

theorem rejects_stos :
    abiClean [.instr (.regular .W64 .W64 (.stos false))] = false := by t_kernel_rfl
#assert_std3 rejects_stos

theorem rejects_addps_mxcsr :
    abiClean [.instr (.avx .W64 .W128 (.addps (.avx xmm0) (.avx xmm1)))] = false := by
  t_kernel_rfl
#assert_std3 rejects_addps_mxcsr

theorem rejects_subps_mxcsr :
    abiClean [.instr (.avx .W64 .W128 (.subps (.avx xmm0) (.avx xmm1)))] = false := by
  t_kernel_rfl
#assert_std3 rejects_subps_mxcsr

theorem rejects_raw_ldmxcsr_bytes :
    abiClean [.byteArray (ByteArray.mk #[0x0f, 0xae, 0x14, 0x24])] = false := by t_kernel_rfl
#assert_std3 rejects_raw_ldmxcsr_bytes

theorem rejects_raw_fldcw_bytes :
    abiClean [.byteArray (ByteArray.mk #[0xd9, 0x2c, 0x24])] = false := by t_kernel_rfl
#assert_std3 rejects_raw_fldcw_bytes

theorem rejects_raw_word :
    abiClean [.word 4 (.int64 0)] = false := by t_kernel_rfl
#assert_std3 rejects_raw_word

theorem rejects_mixed_prog_with_std :
    abiClean [
      .label "f",
      .instr (.regular .W64 .W64 .ret),
      .instr (.regular .W64 .W64 .std)
    ] = false := by t_kernel_rfl
#assert_std3 rejects_mixed_prog_with_std

end LeanQbeTest.T.Amd64AbiCleanTest
