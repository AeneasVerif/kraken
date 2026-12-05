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
  "XM200011121314151617080908CA2BBB2BBB2BBB2A0B090CCA2A0C1A28141101080908AA02090C3A0C14AA",
  "01090C3A0C14AA01091C3A0CE0000000014D01000094D70L7J6H5F4D3B2911A9010094D70L7J6H5F4D3B29",
  "11A9010614D01000114D01000034DZJ1ZG41A3010034DZJ1ZG41A3010614D01000024DaB41A2010024DaB4",
  "1A201031b041A101001b041A101001b041A10101020015XB6M6M6M6U6XmWbgrimcWXgrhaXmWgrguWXecmbc",
  "zwqWYpkzggjxrfftkrbczwqWXgr90mYaWWWWYWaWWWWWmXWWWWWWmWmYWWWWWeWWWWWWWWWWWWWWWWWWWWeWW0",
  "0eXYWWWWXWYmWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWWWWbaWW00mXWWWaWYWeWWXWWmYWWWeWWWWWW",
  "WimWWmWceWWWvWWWZaWWWimWWWWW00ddzv////y/ul////d+Z////Xl/ly/////m///////////////////mt/",
  "/V00004234000"]
  { h with crossData := CrossOracleS04.cd_x64_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : x64Isa.Hints := _decH #[
  "R2A1213151617101D1E1F14111A1A14111A1B080908X8A0B090CKA0C303X416GX24030000JX416GX24X0BX",
  "0HUISJQKOFI0X8LX6MMEKDG7E6C5A3821AJ0100JX416GX24X0HUISJQKOFI0X8BX8LX6MMEKDG7E6C5A3821A",
  "J010QP23651232512306123171233564351345Q22141221552210122111221212213M22141221552210122",
  "11122121221312216S22141221552210122111221212213722560bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgr",
  "gL0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWW00XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWW00XWWWWWWWWWWWW",
  "WWWWWWWWWWW00/y////////X///////////////uh//////V0008623408900"]
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : x64Isa.Hints := _decH #[
  "N14010102020A0303030C0A01010201030104010B010A0A000000000YrWcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : x64Isa.Hints := _decH #[
  "XJ3203030404050A0A0A010C06051515131313131314141414141414141414141414141414120414141414",
  "14141411140114110A010230A0ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X////",
  "//////////////////z/V00011200"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : x64Isa.Hints := _decH #[
  "361Y0202000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : x64Isa.Hints := _decH #[
  "XJ4A0904030C0C03030C030A0A05040A0A04040C0A1A0305050406040101010C0705050605010503050404",
  "07040301010C0A0C0A103524B611A30101V2307000a40Y20XYrWcgWqnX00Xf//+//x/qvR000122300"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : x64Isa.Hints := _decH #[
  "61A090A0A0C0A00000000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : x64Isa.Hints := _decH #[
  "81C0A040B0B090A0A1001A00100000001000ZxP0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : x64Isa.Hints := _decH #[
  "YH5A0E1F040A0A030309030A0A0606040709070005050404020A0A0A010C0D021212151515151514141414",
  "14141414141414141414141410041414141414141411140114110A240A140A1A140A1F0A13171601N230A0",
  "ofYanYnafaofanaofaofaofaofaoWWWWW900000emaeaXWWWWWaWWWWWWWWWWWWWWXomoW00Z/////////////",
  "///////////////l/v+/V0001623408900"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : x64Isa.Hints :=
  let h := _decH #[
  "b266120105050A070A0D0D0D0C0A050507050D05010501050A050C010A050C0902070C0C07070C07010104",
  "02010102020C071702010D010E010F0F0F0C010D0D0E0D0F0D020D020D0101020C070C07020505010D010E",
  "0E0E0C0105050D050E050205020501050409020D010900000C00050E010901011E0E05050F0F0C090E0105",
  "0A0A0C00010D641A1512111617101D1E1F14131A1A14131A1B080908X8A0B090CKA0C7001A0010376B6LA6",
  "8KX6A70X751770102A6B6LA6YP78KZH4ZJ2ZKDZQ0X6A11A010176B6LA6YP78KZH4ZJ2301D703013bP3aRGb",
  "N4030000JbP3aRGbN4bLBbLHbJIbHJbFKbDFb70bTLbRMbBEb9Db57b36b11aV2aT51AJ0100JbP3aRGbN4bLH",
  "bJIbHJbFKbDFb70bTBbTLbRMbBEb9Db57b36b11aV2aT51AJ010T0A30B35704605101722215aT2215N23651",
  "2325123061231B1233564351345Q22141221552210122111221212213M2214122155221012211122121221",
  "312216S22141221552210122111221212213722561aC5XWWWW0bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgrgr",
  "WrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWWWWWWWaWWWWWWWWWWWWWW",
  "WWWWaaWWWWWW20XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWYYmmWWWW00XWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWuXrWWWXreXomgrWcgWqnXWWbgWiq00d/y////////X///////////////uh////",
  "/////muv/zyxp//t/ul/+//x/qvwkl/z//V0008623408900"]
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
  "55C0A0C0604100160010102027000e009040//500001200"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : x64Isa.Hints :=
  let h := _decH #[
  "XU311213101D1E171F1A14151A1A1A140604051505150514041A1AC22A142C8814091201281A09040A0A24",
  "090700031A0A190C381D081101340419390A481A404X46564BNJ04200114B01000854BZ60X4656Z571A581",
  "1074BZ60X4656Z57Z73ZJD1A7811F0202AM2315123451235512326123660233CN225212253122541225582",
  "2563230122210K22510ZmWiWjnvdWayamXmYinZewgisbrgrgfYaegrgrgL0YWWWWWWWWWWWWWWeWWWWWWWWWW",
  "WWWWWWWWW00XWYYWWnXeWmWemaaWWWmWWWWWWWWWWWWWWW00cWaueZeWaWWWuWWWWWeWWWWWWWWWvpaWWWWW00",
  "l///z/xx/+zyl+//k/tt//+////////////////V0007623408900"]
  { h with crossData := CrossOracleS04.cd_x64_kissat_init_fresh_variable }
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_classify : x64Isa.Hints := _decH #[
  "I2A24090A0409381A0A110A0A2814040A0A0430000000014B141010224BE41A201000XcWfmWD0Y00eWYXX0",
  "0mWWWWW00//l/xzzV0000000"]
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
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
