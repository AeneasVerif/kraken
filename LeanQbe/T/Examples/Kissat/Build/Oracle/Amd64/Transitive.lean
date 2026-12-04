module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS39

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rdi, Reg64.rax, Reg64.rsi, Reg64.rbx, Reg64.r9, Reg64.rcx, Reg64.rdx,
  Reg64.rbp, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r13), (.flag CondCode.z), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.flag CondCode.c),
  (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.r15),
  (.gpr Reg64.rsi), (.flag CondCode.l), (.slot 13 .w64), (.gpr Reg64.r12), (.slot 0 .w64),
  (.slot 9 .w64), (.slot 2 .w64), (.slot 11 .w64), (.slot 8 .w64), (.slot 4 .w64),
  (.slot 12 .w64), (.slot 1 .w64), (.slot 6 .w64), (.slot 10 .w64), (.slot 7 .w64),
  (.slot 3 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_transitive_reduce_literal : x64Isa.Hints :=
  let h := _decH #[
  "b9403112131412023202350506070558595701221602020A0A21070B2209016C0B0C4B0B3D0D0D07094406",
  "1606060209020E110F0F060E04060409092G06091709090727490204110E0E0607090209490134091C2424",
  "240902020A0D043C0C32070607093B0211090C0C090B0609190C0A6D3D3D3D020D0A096C02093202223C5F",
  "3809080908090809080921094206110D0972040809240809080919020AA2040A093209050505420A02O001",
  "2001026QHX25G34I5JEK2EF6G200CQHX25G34I5JEK6LX1MIN80LOX8P32F8CYaG300CQHX25G34I5JEK6LX1M",
  "IN80LOX8P2F8CYaG207HXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLOEK3E7BHtW0300IY3S4IEKICIN6",
  "LXJ85JG3XSQXIR80LOXRQQHX25X8PX1M427B4Icea0402IXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLO",
  "YGTEK3274ItW0300NY9UYCVY3S4IYGTEKINYTDYNB6LXJ85JYHCG3XSQXIR80LOXRQQHX25X8PX1M272NcecW0",
  "203QY9UXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLOYCVYGTEKYTDYNBYHCZ44Z07Z120QiXkW000JIaS",
  "EQHX25G34I5JEK6LX1MIN80LOXJ8XIFXRQX8PXSQaUB0IXmf0000LXSQ4IXIFaUBY3DY3S80I2INaSEQHX25XJ",
  "8G3XRQX8P5J6LX1MLOEK14LhmW0102EaSEQHX25G34I5JEK6LX1MIN80LOX8PXJ81FEaf0101GaSEQHX25G34I",
  "5JEK6LX1MIN80LOXJ8XIFXRQX8P0GXmf0002LaSEQHX25XJ84IXIFG3XRQX8PbGDXSQbRVbH4bT75J6LX1MIN8",
  "0LOEK12LYmi0100LaSEQHX25XJ84IXIFG3XRQX8PbGDXSQbRVbH4bT75J6LX1MIN80LOEK1CLYmi0105LaSEQH",
  "X25G34I5JEK6LX1MIN80LOXJ8XIFXRQX8PbGDXSQbRVbH4bT70LXmf0000LaSEQHX25XJ84IXIFG3XRQX8PbGU",
  "XSQbRVbH4bT75J6LX1MIN80LOEK12LYmi0100LaSEQHX25XJ84IXIFG3XRQX8PbGUXSQbRVbH4bT75J6LX1MIN",
  "80LOEK12LYmi010B44I545JeGE04600184I5JeGEeHFEKX25QHG314821008X25G34I5JeGEeHFEKQH2848820",
  "774I5JeGEeHFEKX25QH07200084I5JeGEeHFEKX25QHG3128210084I5JeGEeHFEKX25QHG3128210V02001D2",
  "39244342219M43D2303183C43B5386327P226B022702221802312223A80236322363023639437827994356",
  "332Y12238V2287C223602236S222182355X0233702337S2273C22735222512261A226C02271XA224DYQ422",
  "92605a15l///////////VXM5l///////////VYH52Y56aH6XuWhmWiWYrgsWWWXmX+uYcWWWWWWWu/dWukWlmW",
  "dddduWWWWauWkkWWZcuWWXWWWaWZiuWeWuWWaWWYcWddnmWiXmXiWX+/WkkgqT0YYWWaWeWWWWWnXWYWWYWWXX",
  "WmmmmWWWWWWeWXWWWWWWYYWmWWWWWWfWWWWXaXWmWWmWWeXWXWWWafWWWWWWWeWWWWXWWWWWWWWW00XWWYWbWW",
  "WWaemmXWWXamammeeeeWWWWWWaWWqWWWWWnXeeeWoWWaWmWWaWoWmeWWeWWbWrWqmWYaqmaWWWXaWYbYWmYWWY",
  "WWWX00ZWaWmWWYYWWWmWseWYWWWWWWWWZWWXcWbmYZZZYueWWYWeWcaYWXYeWWWWWWoWWaeWWWWWWoWWWYWpYm",
  "mWaWWWaWWYaWcaWW00Z//z//v/m////pkklyX+ys/s+ldddd//////p/+Z////+jzdXl+x//t+///t+x+lgl/l",
  "//r+n+mglvss/t///zt/xmh+/x//x///zV000E64809AB"]
  { h with crossData := CrossOracleS39.cd_kissat_transitive_reduce_literal }
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X4291F1510280402020A13030911120I093B3707371A1C243D0D3D19060A1A3E0902030301B000000015A5",
  "C0F88F5J13501006I25J8FA5C0F813601025A5C0F88F5J13501016A5C0F88F5JQ30600007A5C0F8SIQ38F5",
  "J1E701019UEA5C0F8SIQ38F5JX1B179e01019A5C0F8SIQ38F5JUEX1B129e0100AA5C0F88F5JQ3UEX1BXB7S",
  "I12Aa0101DXD2A5C0F88F5JQ3UEX1BXECSIXH4XB71DDYe0102DXECA5C0F88F5JQ3UEX1BXB7SIXH4XD20DYe",
  "000232303722700XmaWXuyuXuyuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuie",
  "aWWWW00+/d+/jl///l//+/kll/T000264809AB"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XN411B12260606251410014C0C060409360409240E04091A312116112B5136002606161116002606110I09",
  "160I09110I092I095I092202298001B001002485I0200048CU48K5ILMJO0OQ5I1E80100A48ABO0OQM2MJK5",
  "5ICUIL2E4A02069CU48XFEK5ILMJO0OQ5I0900012CU481B201008CU48XFEK5ILMJO0OQ1I80104ACU48XFEK",
  "5ILMJO0OQXLIXUB0Am000C04003041J23326231A04306322Y82220122A1X222A1722A1722A1722A1P22232",
  "22231XM6XoW/WWZWaWmYWWoeWXu/ienXqWWiWyWcXgWcq30eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YW",
  "aWWWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlby",
  "sdzsu/xz/+zxx/td/b/a/t/rl/N000464809AB"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 72),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 456),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
