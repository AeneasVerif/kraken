module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rax, Reg64.rcx,
  Reg64.rdx, Reg64.r13, Reg64.rsi, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r15), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.flag CondCode.nz), (.flag CondCode.nc),
  (.gpr Reg64.r14), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.vec RegMm.mm0),
  (.gpr Reg64.rbp), (.gpr Reg64.r13), (.slot 7 .w64), (.slot 3 .w64), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : x64Isa.Hints :=
  let h := _decH #[
  "XF20001112131415161708090ACB2CBC2CBC2CBC2B090DCB2B0D1B281412020809011E6B090D3B0D141E6B",
  "0D0D3B0D1BA014F01000094F70L7J6H5F4D3B2911B90102A4F70L7J6H5F4D3B291OA1BA010314F01000114",
  "F01000034FZI2ZF41B3010254FZI2ZF4ZL1ZNE1B5010314F01000024Fa741B2010034Fa74a9E1B30101020",
  "015X96M6M6M6T6XgrgrgqmcWYrnaXmWrieWbWwWqxtgmWqxtgopkzggjxrfftkrWXgr90YWbWWWWmXeWWWoWYW",
  "eWWWWXeWWWWWWWWWWWWWWWWWWYeWW00XWYmWWWeWqWWWfWXWaWWWWWqWWWWWWWWWWWWWWWWWWXaWW00YWWWmWW",
  "mWWaWWWWWWWXoWWWWXoWWWceWWWvWWWZaWWWWW00d//////y/ul///d+Z///b/z/p////+Z///////////////",
  "///yt//V000052345000"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : x64Isa.Hints :=
  let h := _decH #[
  "Q2B12131516171A101F1G14111B1B14111B1C08090BX8B090DKB0D303X416HX24030000JX416HX24X0CX0I",
  "UJSKQLOGIAX8MX6NMFK0G7E6C5A3821BJ0102KX416HX24X0CX0IUJSKQLOGIAX8MX6NMFK0G7E6C5A382XBO1",
  "BK010RP237612326123071231812336643513461226702366L22141221552210122111221212213M221412",
  "21552210122111221212213T22141221552210122111221212213722670sWrgrrhgrWXgrhgsrhgrgwrrgmW",
  "rgrgrgL0eWWWWWWWYmWWWWWWWWWWWWWWXaWWWWWW00aWWWWWWWXeWWWWWWWWWWWWWWWoWWWWWW0000Z/p/////",
  "//yd//////////////+h//////V0009623450900"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : x64Isa.Hints := _decH #[
  "N14010102020B0303030D0B01010201030104010C010B0B000000000YrgcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : x64Isa.Hints := _decH #[
  "XJ3203030404060B0B0B010D06051515131313131314141414141414141414141414141414120414141414",
  "14141411140114110B010230A0ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X////",
  "//////////////////z/V00011200"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : x64Isa.Hints := _decH #[
  "361Y0202000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : x64Isa.Hints := _decH #[
  "XK4B0904030D030D030D030B0B05040B0B0B0B0D0B1B0305050606070101010D0705050605010503050405",
  "0705030D01010D0B0D0B103524C611B30101V23081G300a40Y20XorgcgWqmX00Xf//+//x/rvR000122300"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : x64Isa.Hints := _decH #[
  "61B090B0B0D0B00000000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : x64Isa.Hints := _decH #[
  "81D0B04090B090B0B1001B00100000001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : x64Isa.Hints := _decH #[
  "U5F0F1G040B0B070709070B0B0A0A040409002B0B140B1F140F1G0F17101A010202127343aoenafmWW9000",
  "00YaXYWoY00//////v+/V0000623450900"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) :=
  [(("kissat_init_ptrs", [i64, i64, i64], []), 24)]

@[expose] def hint_kissat_init_state_impl : x64Isa.Hints :=
  let h := _decH #[
  "YL6711020C0C05050B0A0A0A0D0B0C0C050C0A0C020C04040B040D0B0F020D1102020C0C0B0505050D0B02",
  "020C020502010201020B02040901000B0905050D0502090B090B0B1C0C020203030D090C0B020F0F0D0974",
  "4001B001000000003966Y40A7X9A8LY14Y31YA5X6F1B90101666A7X9A8LY14Y3135B2603020630B057028X",
  "420461YP5XWWWW0bfWWWWWWWWWWWWWWWWWWWG0fWYWWWWWWWWWWWWWWWW20amXWWWWWWWWWWmmWWWW00iWwmWW",
  "Wwreveebgqiq00l///oii/+sjv//x/+kl/z//V000152345000"]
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
  "45D0B0D142001B001000000001020280X00009040X//500001200"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : x64Isa.Hints := _decH #[
  "X53112101C131F1A1G1B14151B1B1B140704051505150514041B1BAB1C0D040C2C322B142D882044657NLX",
  "4704200114601000D0403A021M2306123361234612317123570232CN2261122621226312264J2275R22601",
  "YA51XucnqqvieiYrgrgfYaegrgrgL0mWWWWWWWWWWWWWWWWWWWWW00eWWXWWWWWWWWWWWWWWWWWW00mWWWWamW",
  "WWWWenWWWWWW00d/l//z///+l/////////////V0006623450900"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_classify : x64Isa.Hints := _decH #[
  "I2B24090B0409381B0B110B0B2814040B0B0430000000014C141010224CE41B201000XcWfmWD0Y00eWYXX0",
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
   (("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 40)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
