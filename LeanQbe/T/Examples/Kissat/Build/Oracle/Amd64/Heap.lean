module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.r14, Reg64.rax, Reg64.rbp,
  Reg64.r13, Reg64.rdx, Reg64.r8, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r15), (.gpr Reg64.rcx), (.flag CondCode.nc), (.gpr Reg64.r8), (.gpr Reg64.r12),
  (.gpr Reg64.rdi), (.gpr Reg64.rax), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.r14),
  (.gpr Reg64.rdx), (.gpr Reg64.rbx), (.gpr Reg64.rsi), (.gpr Reg64.r13), (.gpr Reg64.r9),
  (.gpr Reg64.rbp), (.slot 1 .w64), (.slot 0 .w64), (.flag CondCode.z), (.slot 2 .w64),
  (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_bubble_up : x64Isa.Hints := _decH #[
  "M201102131415260622073829081A0A310112320648163000000044D46050B316441107D46050B3F5U94B1",
  "674111040010230iWjnvdWckZcr20YWWWWWWWWWW00XWYYWWmmqWW80cWaueZeYYWYW00Z//z/xx/+++d//F00",
  "004245000"]
@[expose] def ext_kissat_bubble_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bubble_down : x64Isa.Hints := _decH #[
  "X63B0C021A1D1E2F140F020738260506026101022003072505072C07060105322121030506021640000000",
  "45DD8G5C5GBA195C1008DD8G5GBAFE7BK4UH4F56984402AX59DD8G5GBAFE7BK4X2FUH3615A8323U2306123",
  "11XL22110uWXpWZWucZWckWsr10eYWWWWWWWW00YWWeWaXWmYWmqWW80iWWvWXWeYXWYYWYW00d//v//iltz+/",
  "v++d//F0002624507800"]
@[expose] def ext_kissat_bubble_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_push_heap : x64Isa.Hints := _decH #[
  "X02011021C1A3816020106062102030415160612073829081A0A3101123206481640000000300000044T46",
  "050S316441107T46050S3V5XC94B1674111040010230iWjnvdWckYgWiWpr20YWWWWWWWWWWWWWW00XWYYWWm",
  "mqWaWYaW80cWaueZeYYWWWcWWW00X///z/xx/+++d/t/xt/F00004245000"]
@[expose] def ext_kissat_push_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_pop_heap : x64Isa.Hints :=
  let h := _decH #[
  "XM26160I07111C0A0A26060728060724020A0D131F000F020738210C06026101022905072C0C072E070601",
  "0C322121050C060216260206600160010276JFKJG45ECC1GA07600126JFK02200666JFKX0DPGJGVA1B6I10",
  "0A6JFKX0DPGJGVAX23T4X50XFH4FC6BAI402CXMB6JFKX0DPGJGVAX23T4X50XJFXFH361CCX4329323269233",
  "9443162A3A2261V23161230BXK22B102261522630XmWZcWcXmicWiyWqXmWiZXe50maWWWWWWWWYaXWWW00aW",
  "WmWeYXWaXXeWeXYWmWYG0uWXoWYWmaYWaaWWWWWaXWW00+///p/+u/lxz/pzyl/Xrx+//uV0004624507800"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_pop_heap }
@[expose] def ext_kissat_pop_heap : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_bubble_up, hint_kissat_bubble_down,
    hint_kissat_push_heap, hint_kissat_pop_heap]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap
