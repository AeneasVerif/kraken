module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.WasmBulkOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rsi, Reg64.rbx, Reg64.r10, Reg64.r8, Reg64.rax, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.gpr Reg64.r9), (.gpr Reg64.rsi), (.flag CondCode.nc), (.flag CondCode.z), (.gpr Reg64.rdi),
  (.flag CondCode.c)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_test_mem_size : x64Isa.Hints := _decH #["33000000102001010000000V0000000"]
@[expose] def ext_test_mem_size : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_grow : x64Isa.Hints := _decH #[
  "N51220203040505000606000001073804032003080601085003342003100242002033D2H5493461303026T",
  "4D2H549R1Q60600006T4D2H549R1Q620360204D23010231104321211022120R0gaWW00aYWaXYWW00XW00X/",
  "nu/tz/Z/V00031200"]
@[expose] def ext_test_mem_grow : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_fill : x64Isa.Hints := _decH #[
  "P880406030703050307000309090A380406030A38380406030850023400210014001031L03463103002L0O",
  "93463203031L034631030106031014043070XWm00YXYYXYWme80ea00luzxuzx+ldF0000000"]
@[expose] def ext_test_mem_fill : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_copy : x64Isa.Hints := _decH #[
  "XJ56280400030102050705090509070700060A4804030006090A484804030006090804000A480406090300",
  "0A484804060903000880023400210014001040443060040004430600403044306004030446300040004463",
  "000403044630004020430105452316060meW00XWaeeXYWmYaaWnYeaW80aWW00dyXtlWjx+WxtmczxdulF000",
  "21200"]
@[expose] def ext_test_mem_copy : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_test_mem_size, hint_test_mem_grow,
    hint_test_mem_fill, hint_test_mem_copy]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Amd64.WasmBulkOracle
