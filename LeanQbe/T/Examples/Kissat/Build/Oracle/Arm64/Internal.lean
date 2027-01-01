module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 3 .w64), (.slot 5 .w64), (.slot 4 .w64),
  (.slot 0 .w64), (.slot 1 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : armIsa.Hints :=
  let h := _decH #[
  "XN20001112131415161708090A6B1B2C0D0E0F0G6G2G6G2G6G2D090H6B1B3D2D0H1B1D081C1F0F08090E2D",
  "7B090H3B0H1C2D7B0I0I3B0I1JA014J01000094J70L7J6H5F4D3B2911D90102A4J70L7J6H5F4D3B291OA1D",
  "A010314J01000114J01000034JZ3FZ0C1B3010244JZ3FZ0CZ6E1B4010314J01000024JZQC1B2010024JZQC",
  "1B20100PN696263606161616B656B656B656F6264656O626F6A686F6A6grgrgraXmWrgqoWuWgrgeWbWgWqw",
  "pgmWqrgoorgggreWrcrWXgr90mXeWWWWeWqWWWWoWYWeWWWWXeWWWWWWWWWWWWWWWYeWW00eWqWWWWaWgWWWWf",
  "WXWaWWWWWqWWWWWWWWWWWWWWWXaWW00mWWWWmWeWWWWeWWWWWWWpWWWWWWWWWWWWWWWXcWWWWW00X///////d+",
  "Z////p/X////b/z/p////+Z///////////////yt//V0000000"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : armIsa.Hints :=
  let h := _decH #[
  "X72D1A1K1L1M101N1O1P1Q1R1S1B1C1T1U1E1J08090F7B0C0E0F1G010203040506070DHJ090HKJ0H303X4U",
  "6DX2T030000KX4U6D6VX2TX0X0UX1SSQROQINX8X2X6X3MPKOG0EMCLAK8A2Y0Z/////V71JK0102NX4U6VX2T",
  "X0CX0X0UBUX1SSQROQINX8X2X6EX6X3MPKOG0EMCLAK8AXBDXBX41JN0109X8A30031133234335422325K226",
  "1122709228412225X5222212223P8240231214255GXA6C6161616261616161616161616X26XB6bmbgrjgwr",
  "eWgrgrgrgWWWeWrgmWrgrgrgL0YWWWWWWWWqWWWWWWWWWWWWWWXaWWWWWW00XWWWWWWWWgWWWWWWWWWWWWWWWo",
  "WWWWWW0000/y////////X//////////////+h//////V0006B9ABCDEFGHIJ00"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : armIsa.Hints := _decH #[
  "M1B0C0C0E0E0D0F0F0F0I0D0C0C0E0C0F0C0B0C0J0J1J00D16060606061606361616161616YWWW000000Yr",
  "gcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : armIsa.Hints := _decH #[
  "XH310F0F0E0E0G0C0C0C1I0G0D1D1D1F1F1F1F1F1E1E1E1E1E1E1E1E1E1E1E1E1E1E1E1E110E1E1E1E1E1E",
  "1E1E1E2E1B1E0C00XC16060606061606362626262626262626262626262626262626262626262626362626",
  "26262626262636262606garaofaoaofaofaofaofaoem000000maWWWWWmWWWWWWWWWWWWWWcA0X//////////",
  "////////////z/V0000000"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : armIsa.Hints := _decH #[
  "36BY0D0D00246a06XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0d////////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : armIsa.Hints := _decH #[
  "XJ4J090C0F0H0F0I0F0I0F0J0J0G0C0J0J0J0J0I0J1J0F0G0G01010C0202020I0C0G0G010G020G0F0G0F0G",
  "1G0F0I0B0B0I0J0I0J1035D4E6B1J3010102010L064686061616461606060606160636161616161626YWWW",
  "WWWWW00a40Y20XorgcgWymX00Xf//+//x/rvR0YWW000000"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : armIsa.Hints := _decH #[
  "61D090D0D0I0D0013600000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : armIsa.Hints := _decH #[
  "81I0J0B090J090J0J1001J001010202018600001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : armIsa.Hints := _decH #[
  "R5U0U1N0T0J0J0L0L090L0J0J0M0M0T0T090T1J1J2J1U2U2U1L1T1M01040C40908B626066636263636aogr",
  "bgmWW900000YaXYWoY00//////v+/V0aa00069ABCDE00"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) :=
  [(("kissat_init_ptrs", [i64, i64, i64], []), 0)]

@[expose] def hint_kissat_init_state_impl : armIsa.Hints :=
  let h := _decH #[
  "YH6L1B0D0F0F0G0G0J0101010I0J0F0F0G0F010F0D0F0C0C1C0I0J0U0D0I1D0B0B0F0F0J0G0G0G0I0J0B0B",
  "0F0B0G0B0D0B0D0B1B0T090D010J090G0G0I0G0B090J090J0J2F1B02020I090F0J0B0U0U0I097T4001J001",
  "00000000396KY41ALX9M8X2Y1TY3DYAGX6U1J9010166KALX9M8X2Y1TY3D3GJB60302063010C4093X420B0X",
  "7760606060616063616161616162616460606060616063616161616160666863616060645XWWWW02606F6b",
  "fWWWYmWWWeWWWWWaWWWWG0fWYWWWWWWWWWWWWWWWW20amXWWWWWWWWWWmmWWWW00iWwmWWWwreveebgqiq00l/",
  "//oii/+sjv//x/+kl/z//V000159ABCD00"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_init_state_impl }
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 64),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0),
   (("kissat_zero_tables_part2", [i64], []), 144)]

@[expose] def hint_kissat_init_state : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 208)]

@[expose] def hint_kissat_init_workspace : armIsa.Hints := _decH #[
  "45I0B0H1C2001J001000000001020933262606X00009040X//500001900"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 208),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : armIsa.Hints := _decH #[
  "XA3D1C1T1E1F1G1M1U1N111213141J1O0L0B05150515051B0B1J0B0JAD1J0I0B0J2J3D2J1J1D0I7J081J0J",
  "2044K5LNNX4L04200114K010001040A20906X36363646P51XD6eYnqqfieiYrgrgXYaegrgrgL0mWWWWWWWWW",
  "WWWWWWWWWWWW00eWWXWWWWWWWWWWWWWWWWWW00mWWWWamWWWWWenWWWWWW00d/l//z///+l/////////////V0",
  "00079ABCDEF00"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_classify : armIsa.Hints := _decH #[
  "P2D1B0B090D0B091D0D080D0D0D1C0D0D0B0B080J0B0B0D0D0B30000000014J1B1010224JEB1D201008469",
  "636561636160650Y00eWYXX00uWmWWm00//l/xzzV0000000"]
@[expose] def ext_kissat_classify : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_zero_tables_part1,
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
   (("kissat_push_heap", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
