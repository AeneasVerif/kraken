module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS08

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r14, Reg64.rax, Reg64.rcx, Reg64.r15,
  Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.gpr Reg64.r12), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.rdx),
  (.gpr Reg64.rbx), (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.flag CondCode.g), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64), (.vec RegMm.mm0)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : x64Isa.Hints := _decH #[
  "R30010213241504064317080407161913242402440414130320076520000000254A5181S7X2305A0010400",
  "10232Q51V6XnonafcXhgmgyXj10aWWWWWWWWWWWWWW00YWWWWWWmWWWWWYW80mWWWYWWWYWWWW00lx/////+//",
  "/v//x/F0000320400"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_parse_clause : x64Isa.Hints :=
  let h := _decH #[
  "YB311B101723037C0C1D04040E02290C0302090E120614140603160613061303240D0D240404092C050F0G",
  "122G35132404041813080524233H0C062614081506060210260600080C0C1C0306F0013001000000000000",
  "000049B4A71B03GF64031089B4A71B0D7DIHJ5K2GF80213AMGNF4AB0D7DIHJ5K719B2D9A1221BMGNF4AB0D",
  "7DIHJ5K719BSD19B1115671B04AYHGYIFYJ606800079B4A71YHGYIFYJ6B0137811189B4A71YHGYIFYJ6B0Y",
  "L308a800424A711B20110471B04AYHG26448232571B04AYHGZ34165O11234A71ZKB03400034A71ZKB10341",
  "1602023F6335303311D223022230K2326822520cWWWXmdiWWaeuWXnWiWWnYaammWcWaXywL0eWWYYWYWWWaX",
  "WWWWWWWWWWWWWYWXWmWWWW00gaWYXXWXeWaYWmWeWYWmWWWWWWXWemaXeWW00YWWWWmXaWWWWeWWmWWmWaWmWW",
  "WWYWWWWW00d/xZp/xzy/zl/tv+//l/xu///////ymk/tyl//V0004620478900"]
  { h with crossData := CrossOracleS08.cd_x64_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 80),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_tumble_finish : x64Isa.Hints := _decH #[
  "X73702141905030307131C030203020E05363C06163C06163C061D062C0D02083D032C0D08030307400000",
  "00234A77C903000044A77C9A4164010254A77C9A4PE1350101020230eWXpWWimzXwZsWWWnWb30YWWYmWWWW",
  "WWWWnWWXW00XWWXeWWWWWWWaemWWm80nWWaWaWeWoWaWWWW00d/zx/yk/z/x/t/tcz/+bF00001200"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : x64Isa.Hints :=
  let h := _decH #[
  "YJ333608140502091L6302083308854C0C21185G1C0C0C030C00180G1C0C21181118111811182408130C09",
  "080C0408240C08040418152102141905020E363C06163C06163C0617062C07020837032C0708030301O001",
  "300100000000024A5B02000124A5B02000044AB6E45B134010264AB6E4H9JL5B136010325B4A1D2010025B",
  "4A3G012030024A5B33012030024A5B2012020135B4AXD12G0302005XBGXC05B4AXD105000535B4AXQ12303",
  "020035B4AXQ1103010034A5BXQ1103010035B4AXQ1103010B34AYQD5B143010035B4AYQD143010135B4AYQ",
  "D143010335B4AYQD133010524AYQD02000144AYQDZJ1ZO904000054AYQDZJ1ZO9ZM4165010264AYQDZJ1ZO",
  "9ZM4ZRE1360101040710230eWXpWWimzXwZsWYnmWWWmWWWmmeaWmWWaWWWWmWW/omcWYrnWXXL0YWWYmWWWWW",
  "WWamWWeWmWaWWYXWmYWWWWYmWYWWWWWYWbWWWYee00XWWXeWWWWWWWYeaaaWgXYoYXWmeXWWmeXgWXWgXWWXWY",
  "mWWXaa00nWWaWaWeWoWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYWWWmWWW00l//zx/yk/z/x/t/vlttt/hzuhxy+",
  "ldy/u/liZ/y/Zz//y/ul//yttV000052047800"]
  { h with crossData := CrossOracleS08.cd_x64_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 472),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_defrag_vectors_impl", [i64], []), 184)]

@[expose] def hint_kissat_parse_dimacs_body : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1112)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_push_heap", [i64, i32], []), 40),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_defrag_vectors_impl", [i64], []), 184)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
