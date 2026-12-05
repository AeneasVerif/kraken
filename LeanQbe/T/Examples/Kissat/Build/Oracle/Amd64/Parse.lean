module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS06

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r14, Reg64.r15, Reg64.rax, Reg64.rcx,
  Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.gpr Reg64.r12), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.rdx),
  (.gpr Reg64.r8), (.gpr Reg64.r15), (.gpr Reg64.rbx), (.flag CondCode.z), (.gpr Reg64.r9),
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.flag CondCode.g), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : x64Isa.Hints :=
  let h := _decH #[
  "XQ30010213241504064317080407161913242402440414130320076504021619251302040303240207000A",
  "13031208351B05190934041232034513500000002581514CS7X2305A00100000084YK08151YJ713441107Y",
  "K08151YJ7YLAZ1B4C1374111040010232Q51V6cWcuypmYkYeWuXcqXnonafcXhgmgyXj10XWWWWWWWWWWWWWW",
  "aWWWWWWWWWWWWWW00mXXWWemqWeWaeXYWWWWWWmWWWWWYW80ZWYiaXqWYWWWiWWWWWWWWWYWWWYWWWW00Z///+",
  "/zz//k+d/l/tlzx/////+///v//x/F00004204500"]
  { h with crossData := CrossOracleS06.cd_x64_kissat_activate_literal }
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_parse_clause : x64Isa.Hints :=
  let h := _decH #[
  "ZU31101B1723037D0D1A04040E02230D0302090E120614140603160613061303240A0A240404032D050F0G",
  "122G3502051324040418143404041814340404181434040418130402081324040418030813080524233H0D",
  "0408062604081510260600080D0D1D0301000022330203351A14191B1G1607651305032D2503038303J001",
  "3001004904C71BB39F6403109904C71BBD7DIHJ565K2GF90213AMGNF4CBBD7DIHJ5K71902A3A1201BMGNF4",
  "CBBD7DIHJ5K7190SA13B11056YH971BB4CYIFYJ60610007YH9YIFYJ6904C71BB13711107904C71YH9YIFYJ",
  "6BB13781138904C71YH9YIFYJ6BBYN308a80018904C71YH9YIFYJ6BBYN308a80018904C71YH9YIFYJ6BBYN",
  "308a80018904C71YH9YIFYJ6BBYN308a800824C711B201104YH971BB4C2644123534C71b5B03400034C71b",
  "5B1034114000000394CbK1cBBcDGbM0bL0c99c74c5A09X200284CbK1cBBcDGbM0bL0c99c7408X200702023",
  "7230374336311D223022230K2327822621fQ6ZijviZZWaligrfukiWWWcWWcWXxWWYWeuWXYdYakaeyenmWWX",
  "nWiWWnYaammWcWaXywL0eWXWWWWWWWWWWeWWaWaWWWXWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWm",
  "mWWWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWWXWemaXeWW00aWWWWWWWXaWWWeWWWWWZWWZWWf",
  "mWWWWiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00Z//////tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+/",
  "/z//Xl/xu///////ymk/tyl//V0004620458900"]
  { h with crossData := CrossOracleS06.cd_x64_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 64),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_tumble_finish : x64Isa.Hints := _decH #[
  "X63E0214190503030E131D03020302363D06163D06163D061A062D0A0302083A032D0A0803030E40000000",
  "23477EC90300004477EC9A416401004477EC9A413401000XWWciWWvXwZqdiWWnWb30eWWeWWWWWWWWXWWXW0",
  "0aWWbWWWWWWWWemWWm80YaWmeWeWmXaaWWWW00//tl/qz/x/t/l/cz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : x64Isa.Hints :=
  let h := _decH #[
  "YE33390814050205A30602083308854D0D33185G1D0D0D030D0B180G1D0D3318230814060708060D031814",
  "0D080308152E021416050205373D07173D07173D071A072D0A0302083A032D0A0803030EJ00130010024C5",
  "102000124C5102000044CB9E451134010044CB9E45113401062514C19201002514C3BG02030024C5134B32",
  "030024C512B0202013514CXG0394G303005XEBXFG514CXG00500063514CXU0394G3030934CYJ9511330100",
  "34C51YJ9133010334C51YJ9133010624CYJ902000144CYJ9ZBEZG604000054CYJ9ZBEZG6ZE4175010054CY",
  "J9ZBEZG6ZE41350101040010230eWXpWWcekmzXxWWgcWWWmWWWaWeWWYWWWWYWWZ+gWuWbgriWXXL0YWWYWWW",
  "WWWWWWYWWXXaYXWWWXWWWWXeWWeWWWWWeWmWWWWWee00XWWXeWWWWWWWXfWmmmoWWqWmWmWeaWrWWaXeaWWaWg",
  "WWWWbaa00nWaYWYWaWfWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00d//zx/zdl+/z/x/yb+++kxy+v+/+",
  "lyltsX//pylt//p/X////mttV000052045800"]
  { h with crossData := CrossOracleS06.cd_x64_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 424),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_parse_dimacs_body : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1048)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
