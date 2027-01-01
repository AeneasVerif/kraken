module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KernelsOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64
open Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r9), (Reg64.rdx), (Reg64.rbx), (Reg64.r12), (Reg64.r14), (Reg64.r15), (Reg64.rbp),
  (Reg64.r13), (Reg64.r8), (Reg64.rax), (Reg64.rdi)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.r8)), (.gpr (Reg64.rsi)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.r12)), (.gpr (Reg64.r14)), (.gpr (Reg64.r15)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.r13)), (.gpr (Reg64.rdx)), (.gpr (Reg64.r9)),
  (.flag (CondCode.c)), (.flag (CondCode.o)), (.vec (RegMm.mm4)), (.vec (RegMm.mm5)),
  (.vec (RegMm.mm6)), (.vec (RegMm.mm7)), (.vec (RegMm.mm1)), (.vec (RegMm.mm2)),
  (.vec (RegMm.mm3)), (.vec (RegMm.mm0)), (.flag (CondCode.nz)), (.gpr (Reg64.rdi)),
  (.flag (CondCode.z))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_mul4x4_mul4x4 : x64Isa.Hints := _decH #[
  "Z6301112130415161708090A0B090C0A0B0B0C0B040A0C040C0A0B090C0A0B0A0D0B0C0A0B0B0D0A0C050A",
  "040D050C0A0D040C0A0B0B0C0A0B0B0D0A0C0A0B050D050C060A040D060C0A0D0A0C0004000C010B050D01",
  "0C0204060D020C030B0A0D030C0B0D0B0C0NH2300043102000230002211123110102320083403312102020",
  "22030233008320301211204022100230102202453102030233008340321210201022120232104300204222",
  "0043202F2213X8E30313132301030201030201030201021301030201030201030201021301030201030201",
  "03020102rgqWWWWWWWWWbfA0000000Z//+WWeWXWWaZ//V0005623456700"]
@[expose] def ext_mul4x4_mul4x4 : List (SigEntry × Nat) := []

@[expose] def hint_addMod25519_addMod25519 : x64Isa.Hints := _decH #[
  "S30111A1304151B16000C010C0A0C030C020C040C050C0B0C00010A0301020810YqWWbfA0000000l+We//V",
  "0000323400"]
@[expose] def ext_addMod25519_addMod25519 : List (SigEntry × Nat) := []

@[expose] def hint_subMod25519_subMod25519 : x64Isa.Hints := _decH #[
  "S311A1B1204151316010C0A0C030C0200040C050C060C0B0C010A030201020910YqWWbfA0000000l/ye//V",
  "0000323400"]
@[expose] def ext_subMod25519_subMod25519 : List (SigEntry × Nat) := []

@[expose] def hint_chacha20_chacha20Block : x64Isa.Hints := _decH #[
  "X82E1F1G1H5I0J0J0K0L0L0I0J0J0K0L0L0L0K0J0I0J0J0K0L0L0I0J0J0K0L0L0L0K0J000M0E0F0G0H1054",
  "NCHAG8F6E5ILKJ0505G00XgWWWWWWWXA0XWWWWWWW00mWWWWWW0000l/+l//////V0000000"]
@[expose] def ext_chacha20_chacha20Block : List (SigEntry × Nat) := []

@[expose] def hint_uf_find : x64Isa.Hints := _decH #[
  "C400O2001010A0O4001010A0O200100010114N21A102000cWZ3000eWaW80XYWn10ll/t/F0000000"]
@[expose] def ext_uf_find : List (SigEntry × Nat) := []

@[expose] def hint_uf_union : x64Isa.Hints := _decH #[
  "15O1000000020404102A020390XG00040G0/N0000323400"]
@[expose] def ext_uf_union : List (SigEntry × Nat) := [(("find", [i64, i64], [i64]), 0)]

@[expose] def hint_uf_unionInline : x64Isa.Hints := _decH #[
  "J3000010O430000010O2101020O4A0101020O1O50000000026A4N2032020026A4N201202022K0L31A20100",
  "3K0L34N212302000ZWWWi0000YaWYWmW80nWeYa10Zxt/x+//F0000000"]
@[expose] def ext_uf_unionInline : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_mul4x4_mul4x4, hint_addMod25519_addMod25519,
    hint_subMod25519_subMod25519, hint_chacha20_chacha20Block, hint_uf_find, hint_uf_union,
    hint_uf_unionInline]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def mul4x4Hints : List x64Isa.Hints := [hint_mul4x4_mul4x4]
@[expose] def addMod25519Hints : List x64Isa.Hints := [hint_addMod25519_addMod25519]
@[expose] def subMod25519Hints : List x64Isa.Hints := [hint_subMod25519_subMod25519]
@[expose] def chacha20Hints : List x64Isa.Hints := [hint_chacha20_chacha20Block]
@[expose] def ufHints : List x64Isa.Hints := [hint_uf_find, hint_uf_union, hint_uf_unionInline]

end LeanQbe.T.Amd64.KernelsOracle
