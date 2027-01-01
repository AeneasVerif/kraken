/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

/-! # Shared Amd64 Symbol Tables & Decoder for `WasmGuestS00..S05` -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestCommon

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  ((Reg64.rax)), ((Reg64.rcx)), ((Reg64.rsi)), ((Reg64.rdi)), ((Reg64.r8)), ((Reg64.rdx)),
  ((Reg64.r9)), ((Reg64.r15)), ((Reg64.r13)), ((Reg64.rbp)), ((Reg64.r14)), ((Reg64.r12)),
  ((Reg64.rbx)), ((Reg64.r10))]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr ((Reg64.rax))), (.flag ((CondCode.nc))), (.gpr ((Reg64.rdx))), (.gpr ((Reg64.rsi))),
  (.gpr ((Reg64.rbx))), (.gpr ((Reg64.r12))), (.gpr ((Reg64.rcx))), (.gpr ((Reg64.r14))),
  (.gpr ((Reg64.r15))), (.gpr ((Reg64.rbp))), (.gpr ((Reg64.rdi))), (.gpr ((Reg64.r13))),
  (.gpr ((Reg64.r8))), (.gpr ((Reg64.r9))), (.flag ((CondCode.z))), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 5 .w64), (.slot 0 .w64), (.slot 1 .w64), (.slot 6 .w64),
  (.slot 7 .w64), (.slot 8 .w64), (.slot 9 .w64), (.slot 11 .w64), (.slot 12 .w64),
  (.slot 10 .w64), (.slot 13 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 16 .w64),
  (.slot 18 .w64), (.slot 20 .w64), (.slot 19 .w64), (.slot 17 .w64), (.slot 21 .w64),
  (.slot 22 .w64), (.flag ((CondCode.nz))), (.slot 23 .w64), (.flag ((CondCode.c))),
  (.slot 24 .w64), (.slot 25 .w64), (.slot 26 .w64), (.slot 27 .w64), (.slot 28 .w64),
  (.slot 30 .w64), (.slot 29 .w64), (.slot 31 .w64), (.slot 32 .w64), (.slot 33 .w64),
  (.slot 34 .w64), (.slot 35 .w64), (.slot 36 .w64), (.slot 38 .w64), (.slot 37 .w64),
  (.slot 39 .w64), (.slot 40 .w64), (.slot 41 .w64), (.slot 42 .w64), (.slot 43 .w64),
  (.slot 44 .w64), (.slot 45 .w64), (.slot 46 .w64), (.slot 52 .w64), (.slot 48 .w64),
  (.slot 49 .w64), (.slot 51 .w64), (.slot 47 .w64), (.slot 50 .w64), (.slot 58 .w64),
  (.slot 55 .w64), (.slot 57 .w64), (.slot 56 .w64), (.slot 54 .w64), (.slot 53 .w64),
  (.flag ((CondCode.l))), (.flag ((CondCode.ge))), (.slot 61 .w64), (.slot 62 .w64),
  (.slot 63 .w64), (.slot 64 .w64), (.slot 65 .w64), (.slot 60 .w64), (.slot 59 .w64),
  (.flag ((CondCode.le)))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestCommon
