module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rax, Reg64.rcx,
  Reg64.rdx, Reg64.r13, Reg64.rsi, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r15), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.rax), (.flag CondCode.nc),
  (.gpr Reg64.r14), (.gpr Reg64.rdi), (.flag CondCode.c), (.flag CondCode.nz), (.vec RegMm.mm0),
  (.gpr Reg64.rbp), (.gpr Reg64.r13), (.slot 7 .w64), (.slot 3 .w64), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : x64Isa.Hints :=
  let h := _decH #[
  "XF20001112131415161708090AC82BBB2BBB2BBB28090CC8280C182D1412020809011E68090C380C141E68",
  "0C0C380C18A014F01000094F70L7J6H5F4D3B2911890103A4F70L7J6H5F4D3B291OA18A010314F01000114",
  "F01000034FZI2ZF4183010354FZI2ZF4ZL1ZNE185010314F01000024Fa74182010034Fa74a9E1830101020",
  "015XB6M6M6M6T6rgrgrgeZWXguoWuWgsaWWqZeYpkzgWYpkzggjxrfftkrbczwqWXgr90XWYmWWWeWqWWWYeWe",
  "XWWWWWbWWWWWWWWWWWWWWWWWWWYeWW00mXeWWWaWgWWWXWWaWmWWWWYmWWWWWWWWWWWWWWWWWWXWWW00XWWWeW",
  "WeWWYWWWWWWWWceWWWWceWWWvWWWZaWWWimWWWWW00Z//////+lyd///p/X///yt/t+l////ul////////////",
  "//////yt//V000052345000"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : x64Isa.Hints :=
  let h := _decH #[
  "Q2812131516171A101F1G141118181411181B080908X88090CK80C303X416HX24030000JX416HX24X0BX0I",
  "UJSKQLOGIAX8MX6NMFK0G7E6C5A38218J0103KX416HX24X0BX0IUJSKQLOGIAX8MX6NMFK0G7E6C5A382XBO1",
  "8K010SP23761232612307123181233622346623510226704366351L22141221552210122111221212213M2",
  "2141221552210122111221212213T22141221552210122111221212213722670YuYrgsrjgqWbgrjgwrjgrh",
  "gsrgWWrgrgrgL0XWWWWWWWWgWWWWWWWWWWWWWWWXaWWWWWW00mWWWWWWWbWWWWWWWWWWWWWWWWmWWWWWW0000l",
  "+l///////m///////////////+h//////V0009623450900"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : x64Isa.Hints := _decH #[
  "N1401010202080303030C0801010201030104010B010808000000000YrgcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : x64Isa.Hints := _decH #[
  "XJ320303040406080808010C06051515131313131314141414141414141414141414141414120414141414",
  "141414111401141108010230A0ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X////",
  "//////////////////z/V00011200"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : x64Isa.Hints := _decH #[
  "361Y0202000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : x64Isa.Hints := _decH #[
  "XK480904030C030C030C0308080504080808080C08180305050606070101010C0705050605010503050405",
  "0705030C01010C080C08103524B611830101V23081G300a40Y20XorgcgWqmX00Xf//+//x/rvR000122300"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : x64Isa.Hints := _decH #[
  "6180908080C0800000000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : x64Isa.Hints := _decH #[
  "81C080409080908081001800100000001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : x64Isa.Hints := _decH #[
  "U5F0F1G0408080707090708080A0A04040900280814081F140F1G0F17101A010202127343aoenafmWW9000",
  "00YaXYWoY00//////v+/V0000623450900"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) :=
  [(("kissat_init_ptrs", [i64, i64, i64], []), 24)]

@[expose] def hint_kissat_init_state_impl : x64Isa.Hints :=
  let h := _decH #[
  "YN6711020B0B0505080A0A0A0C080B0B050B0A0B020B040408040C080F020C1102020B0B080505050C0802",
  "020B02050201020102080204090105080902020C020B090809080810000B0B03030C0900080B0F0F0C0208",
  "0B6440018001000000003966A7X9A8LY14Y31Y45YA2X6F1890101666A7X9A8LY14Y31328B603020630B057",
  "028X420461YP5XWWWW0gmWWWWWWWWWWWWWWWWWWG0YWWWWWWWWWWWWWWWW20XWWWWWWWWWWmmWWWW00iWwmWWW",
  "wreveebgqiq00///uii/+sjv//x/+kl/z//V000152345000"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_init_state_impl }
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 24),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 88),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 40),
   (("kissat_zero_tables_part2", [i64], []), 120)]

@[expose] def hint_kissat_init_state : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184)]

@[expose] def hint_kissat_init_workspace : x64Isa.Hints := _decH #[
  "55C080C06042001600100000000102028000e009040X//500001200"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : x64Isa.Hints := _decH #[
  "V31121B13101F1A1G181415181818140704051505150514041818C228142C8D2044657NLX4704200114601",
  "000D0403A021M2306123361234612317123570232CN226112262122631226482265R22600yZewgisbrgrgf",
  "YaegrgrgL0eWWWWWWWWWWWWWWWWWWW00aWWWmWWWWWWWWWWWWWWW00eWWWWmWWWWvpaWWWWW00Z/t//+//////",
  "//////////V0006623450900"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_classify : x64Isa.Hints := _decH #[
  "I2824090804093D18081108082D140408080430000000014B141010224BE418201000XcWfmWD0Y00eWYXX0",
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
