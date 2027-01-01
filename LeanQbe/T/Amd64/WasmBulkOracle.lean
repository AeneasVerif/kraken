module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.WasmBulkOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64
open Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rsi), (Reg64.rbx), (Reg64.r10), (Reg64.r8), (Reg64.rax), (Reg64.rcx)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rcx)), (.gpr (Reg64.r8)), (.gpr (Reg64.rbx)), (.gpr (Reg64.rax)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.r9)), (.flag (CondCode.c)), (.flag (CondCode.nc)),
  (.flag (CondCode.z)), (.gpr (Reg64.rsi)), (.gpr (Reg64.rdi))]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_test_mem_size : x64Isa.Hints := _decH #["33000000102001010000000V0000000"]
@[expose] def ext_test_mem_size : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_grow : x64Isa.Hints := _decH #[
  "L5122020304050506070701073804032008030908015003342003100242002053D2H54A3491303026R4D2H",
  "54AP1O90600006R4D2H54AP1O9203602000R0XeoeW00eaWmafaW00XW00d/dp+/tap/V00001200"]
@[expose] def ext_test_mem_grow : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_fill : x64Isa.Hints := _decH #[
  "P88040903070305030700030A0A06380409030638380409080350023400210014001031L03493103002L0O",
  "A3493203031L034931030106031014043070XWm00XXYYXYWme80ea00lyzxuzx+ldF0000000"]
@[expose] def ext_test_mem_fill : List (SigEntry × Nat) := []

@[expose] def hint_test_mem_copy : x64Isa.Hints := _decH #[
  "XI5928040103000207070A050A070700090648040300090A064848040300090A080400064804090A030006",
  "484804090A0803008002340021001400105044309004000443090040304430900403044930004000449300",
  "0403044930004020430105472316060XWoW00memmYaXWaeeXYamfW80eWW00l+Zk+WxtyXtlWjxslalF00021",
  "200"]
@[expose] def ext_test_mem_copy : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_test_mem_size, hint_test_mem_grow,
    hint_test_mem_fill, hint_test_mem_copy]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Amd64.WasmBulkOracle
