module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS04

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.rbp, Reg64.r13, Reg64.rsi, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.flag CondCode.nz), (.flag CondCode.nc),
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.r15), (.gpr Reg64.rbp),
  (.gpr Reg64.r13), (.slot 6 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 5 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : x64Isa.Hints :=
  let h := _decH #[
  "XG200011121314151617080908CA2BBB2BBB2BBB2A0B090CCA2A0C1A28141101080908AA02090C3A0C14AA",
  "01090C3A0C1AA014D01000094D70L7J6H5F4D3B2911A9010094D70L7J6H5F4D3B2911A9010614D01000114",
  "D01000034DZJ1ZG41A3010034DZJ1ZG41A3010614D01000024DaB41A2010024DaB41A20101020015XB6M6M",
  "6M6U6XgrgrgqmcWXgrhaXmWgrguWXecmbczwqWYpkzggjxrfftkrbczwqWXgr90YWaWWWWWmXWWWWWWmWmYWWW",
  "WWeWWWWWWWWWWWWWWWWWWWWeWW00XWYmWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWWWWbaWW00YWeWWXW",
  "WmYWWWeWWWWWWWimWWmWceWWWvWWWZaWWWimWWWWW00d//////y/ul////d+Z////Xl/ly/////m//////////",
  "/////////mt//V00004234000"]
  { h with crossData := CrossOracleS04.cd_x64_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : x64Isa.Hints :=
  let h := _decH #[
  "R2A1213151617101D1E1F14111A1A14111A1B080908X8A0B090CKA0C303X416GX24030000JX416GX24X0BX",
  "0HUISJQKOFI0X8LX6MMEKDG7E6C5A3821AJ0100JX416GX24X0HUISJQKOFI0X8BX8LX6MMEKDG7E6C5A3821A",
  "J010QP23651232512306123171233564351345Q22141221552210122111221212213M22141221552210122",
  "11122121221312216S22141221552210122111221212213722560bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgr",
  "gL0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWW00XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWW00XWWWWWWWWWWWW",
  "WWWWWWWWWWW00/y////////X///////////////uh//////V0008623408900"]
  { h with crossData := CrossOracleS04.cd_x64_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : x64Isa.Hints := _decH #[
  "N14010102020A0303030C0A01010201030104010B010A0A000000000YrgcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : x64Isa.Hints := _decH #[
  "XJ3203030404060A0A0A010C06051515131313131314141414141414141414141414141414120414141414",
  "14141411140114110A010230A0ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X////",
  "//////////////////z/V00011200"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : x64Isa.Hints := _decH #[
  "361Y0202000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : x64Isa.Hints := _decH #[
  "XJ4A0904030C030C030C030A0A05040A0A0A0A0C0A1A0305050606070101010C0705050605010503050405",
  "07050301010C0A0C0A103524B611A30101V2307000a40Y20XorgcgWqmX00Xf//+//x/rvR000122300"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : x64Isa.Hints := _decH #[
  "61A090A0A0C0A00000000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : x64Isa.Hints := _decH #[
  "81C0A04090A090A0A1001A00100000001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : x64Isa.Hints := _decH #[
  "YH5E0E1F040A0A030309030A0A06060404090700050504040D0A0A0A010C0D021212151515151514141414",
  "14141414141414141414141410041414141414141411140114110A240A140A1E140E1F0E131716000ofYan",
  "YnafaofanaofaofaofaofaoWWWWW900000emaeaXWWWWWaWWWWWWWWWWWWWWXomoY00Z//////////////////",
  "//////////l/v+/V0000623408900"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : x64Isa.Hints :=
  let h := _decH #[
  "b2661201050507070A0D0D0D0C0A050507050D05010501050A050C010A050C0902070C070C070C07010104",
  "02010102020C0717020D0D0E0E010F0F0F0C010D0D0E0D0F0D020D020D010D020C070C070205050D0D010E",
  "0E0E0C0105050D050E050205020501050409020D010900000C000509010901011E0E05050F0F0C090E0105",
  "0A0A0C000105641A1512111617101D1E1F14131A1A14131A1B080908X8A0B090CKA0C8001A001000000003",
  "76B6LA68KX6A70X751770102A6B6LA6YP78KZH4ZJ2ZKDZQ0X6A11A010176B6LA6YP78KZH4ZJ23015703013",
  "bP3aRGbN4030000JbP3aRGbN4bLBbLHbJIbHJbFKbDFb70bTLbRMbBEb9Db57b36b11aV2aT51AJ0100JbP3aR",
  "GbN4bLHbJIbHJbFKbDFb70bTBbTLbRMbBEb9Db57b36b11aV2aT51AJ010T0A30B35704605101722215aT221",
  "5N236512325123061231B1233564351345Q22141221552210122111221212213M221412215522101221112",
  "2121221312216S22141221552210122111221212213722561aC5XWWWW0bmbgrjgwreWbgrjgwrjgrhgsrgWW",
  "rgrgrgrWrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWWWWWWWaWWWWWWW",
  "WWWWWWWWWWWaaWWWWWW20XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWYYmmWWWW",
  "00XWWWWWWWWWWWWWWWWWWWWWWWWWWWuXrWWWXrgnomgrgcgWqmXWWbgqiq00l/y////////X//////////////",
  "/uh/////////muv/zixp//t/ul/+//x/rvwkl/z//V0008623408900"]
  { h with crossData := CrossOracleS04.cd_x64_kissat_init_state_impl }
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 56),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 40)]

@[expose] def hint_kissat_init_state : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184)]

@[expose] def hint_kissat_init_workspace : x64Isa.Hints := _decH #[
  "55C0A0C06042001600100000000102027000e009040X//500001200"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : x64Isa.Hints := _decH #[
  "V3B17101D1E1F131A1412151A1A1A140204051505150514041A1ACA2A142C882044651NMX4204200114601",
  "000K0407A021M23351237512385123460235A023960236CN2255122561225712258822593631730A32B442",
  "B22A062253222711227322271322540yZewgisbrgrgfYaegrgrgL0eWWWWWWWWWWWWWWWWWWW00aWWWmWWWWW",
  "WWWWWWWWWW00eWWWWmWWWWvpaWWWWW00Z/t//+////////////////V000A623408900"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_classify : x64Isa.Hints := _decH #[
  "I2A24090A0409381A0A110A0A2814040A0A0430000000014B141010224BE41A201000XcWfmWD0Y00eWYXX0",
  "0mWWWWm00//l/xzzV0000000"]
@[expose] def ext_kissat_classify : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_zero_tables_part1,
    hint_kissat_zero_tables_part2, hint_kissat_fixed_bytes, hint_kissat_init_ptrs,
    hint_kissat_init_header, hint_kissat_calc_max_vars, hint_kissat_calc_extend_cap,
    hint_kissat_calc_scratch_cap, hint_kissat_init_arenas, hint_kissat_init_state_impl,
    hint_kissat_init_state, hint_kissat_init_workspace, hint_kissat_init_fresh_variable,
    hint_kissat_classify]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 40)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
