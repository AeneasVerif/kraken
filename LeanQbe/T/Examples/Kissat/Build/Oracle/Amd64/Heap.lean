module

public import LeanQbe.T.Main
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Heap
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rsi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.rax, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.gpr Reg64.r15), (.flag CondCode.nc), (.gpr Reg64.r8), (.gpr Reg64.r12),
  (.gpr Reg64.r9), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.flag CondCode.c), (.flag CondCode.nz),
  (.gpr Reg64.r14), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r13), (.gpr Reg64.rbp),
  (.gpr Reg64.rdi), (.slot 1 .w64), (.slot 0 .w64), (.flag CondCode.z)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_bubble_up : x64Isa.Hints := _decH #[
  "N3001021314152606170208392A091B0B370702320649163000000044D48151B316441107D48151B3F5UA7",
  "01674111020010cWcuydWckXcr10XWWWWWWWWWW00mXXWWmmqWW80ZWYiaZeYYWYW00X//+/zz/+++d//F0000",
  "4234000"]
@[expose] def ext_kissat_bubble_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bubble_down : x64Isa.Hints := _decH #[
  "X6300C021B1D152E140E020839260F06026707022103082F0F082C0806070132272A0E0F06021640000000",
  "45DD8G5C5GBB1A5C1008DD8G5GBBF570K4UH4EF6A84402AX5ADD8G5GBBF570K4X2EUH3671A8323U2305123",
  "11XL22110uWXpWZWucZWckWsr10eYWWWWWWWW00YWWeWaXWmYWmqWW80iWWvWXWeYXWYYWYW00d//v//iltz+/",
  "v++d//F0002623406700"]
@[expose] def ext_kissat_bubble_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_push_heap : x64Isa.Hints := _decH #[
  "X12117021C1B39160207060620020304151606070208392A091B0B3707023206491640000000300000044T",
  "46151S316441107T46151S3V5XCAQ01674111020010cWcuydWckWgWiWpr20XWWWWWWWWWWWWWW00mXXWWmmq",
  "WaWYaW80ZWYiaZeYYWWWcWWW00///+/zz/+++d/t/xt/F00004234000"]
@[expose] def ext_kissat_push_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_pop_heap : x64Isa.Hints := _decH #[
  "H20160I081713040B2C0408290C0824020440014001000000002760F44FJCE3C7GB07A001260F40220000X",
  "mWiZXe50YaXWWW00XYWmWYG0mWaXWW00Zz/zx+//uV000022300"]
@[expose] def ext_kissat_pop_heap : List (SigEntry × Nat) :=
  Oracle.Heap.sigs_kissat_pop_heap.zip [72]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_bubble_up, hint_kissat_bubble_down,
    hint_kissat_push_heap, hint_kissat_pop_heap]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap
