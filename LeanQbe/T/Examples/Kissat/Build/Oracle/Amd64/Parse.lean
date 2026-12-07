module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS10

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.rax, Reg64.rcx, Reg64.r14, Reg64.r15,
  Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.r12), (.flag CondCode.nc), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.r8),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.r9),
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.flag CondCode.g), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : x64Isa.Hints := _decH #[
  "R30010213241504064317080407191613242402400010100020076520000000254A5181S7X2305A0050400",
  "1023F2304R2240Q2304122502Q51V6XnonafcXhgmgyXj10aWWWWWWWWWWWWWW00YWWWWWWmWWWWWYW80mWWWY",
  "WWWYWWWW00lx/////+///v//x/F000122000"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_parse_clause : x64Isa.Hints :=
  let h := _decH #[
  "ZU311B1C1720007D0D1903030E02240D0002040E120613130600160610061000230909230303042D050F0G",
  "122G3502051023030318133303031813330303181333030318100302081023030318000810080523203H0D",
  "030806260308151B26060B080D0D1D00010B0B22300200351913141C1G1607651005002D2500008000K001",
  "000100000000049B4A71BC3GF64031099B4A71BCD7DIHJ565K2GF90213AMGNF4ABCD7DIHJ5K719B294A122",
  "1BMGNF4ABCD7DIHJ5K719BS914B11156YHG71BC4AYIFYJ60610007YHGYIFYJ69B4A71BC107111079B4A71Y",
  "HGYIFYJ6BC107811389B4A71YHGYIFYJ6BCYN008a800189B4A71YHGYIFYJ6BCYN008a800189B4A71YHGYIF",
  "YJ6BCYN008a800189B4A71YHGYIFYJ6BCYN008a800824A711C201104YHG71BC4A2634123534A71b5C03400",
  "034A71b5C1B34114000000394AbK1cBCcDGbMBbLBc94c73c5909X200284AbK1cBCcDGbMBbLBc94c7308X20",
  "07020237230374334311D223022230K2325822421fQ6ZijviZZWaligrfukiWWWcWWcWXxWWYWeuWXYdYakae",
  "yenmWWXnWiWWnYaammWcWaXywL0eWXWWWWWWWWWWeWWaWaWWWXWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWW",
  "WW00aWmmWWWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWWXWemaXeWW00aWWWWWWWXaWWWeWWWWW",
  "ZWWZWWfmWWWWiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00d//////tt++////xz+/xZp/xv/vZ/z+lo//m/",
  "t//l/+//z//Xl/xu///////ymk/tyl//V0004620678900"]
  { h with crossData := CrossOracleS10.cd_x64_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 72),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 360),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_tumble_finish : x64Isa.Hints := _decH #[
  "X63E0213140500000E101D00020002363D06163D06163D0619062D0900020839002D090800000E40000000",
  "23477EC40300004477EC4A316401004477EC4A310401000XWWciWWvXwZqdiWWnWb30eWWeWWWWWWWWXWWXW0",
  "0aWWbWWWWWWWWemWWm80YaWmeWeWmXaaWWWW00//tl/qz/x/t/l/cz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : x64Isa.Hints :=
  let h := _decH #[
  "YL30340813050205A00602083008854D0D21185G1D0D0D000D0B180G1D0D21181118111811182008130406",
  "08040D0008200D080800081529021314050205363D06163D06163D0617062D0700020837002D0708000009",
  "N001000100000000024A5C02000124A5C02000044AB4E35C104010044AB4E35C104010625C4A1E2010025C",
  "4A3GB12030024A5C30B12030024A5C2B12020135C4AXG12GB302005XEGXFB5C4AXG105000535C4AXT120B3",
  "020035C4AXT11B3010034A5CXT11B3010035C4AXT11B3010B34AYTE5C103010034A5CYTE103010334A5CYT",
  "E133010824AYTE02000144AYTEZM9ZR404000054AYTEZM9ZR4ZP3165010054AYTEZM9ZR4ZP310501010407",
  "10230aWWvmWZadekmzmWbZWWWWeWWWYYXWmYWWWmWWWYWWZ+gWuWbgriWXXL0XWWXWWWWWWWWWXWWWmmmWmmWW",
  "eaYWeWWWWgWWeWWWWWeWmWWWWWee00mWWqWWWWWWWWqmeeeeXWWgWeaYXWaWYXWbeWaXeaWWaWgWWWWbaa00em",
  "YXWXWYWamWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00d//+z/+pt/l+/z/+Y/lldlb/di/lpvy/p/Z",
  "zzml/pylt//p/X////mttV000052067800"]
  { h with crossData := CrossOracleS10.cd_x64_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 456),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_parse_dimacs_body : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1096)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 360),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
