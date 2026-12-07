module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS04

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X16)), (XRegOrSp.reg (XReg.X5))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 1 .w64), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : armIsa.Hints :=
  let h := _decH #[
  "Y12000111213141516170809084A0A0A0A0A1B0C0D0E0B0F6F2F6F2F6F2D0A090G4A0A0A5D2D0G1A1D081E",
  "1C0C0809081D0D7D0A090G3D0G1C1D0D7D0A090H3D0H1IA014I01000094I70L7J6H5F4D3B2911D9010094I",
  "70L7J6H5F4D3B2911D9010614I01000114I01000034IZ4CZ1E1D3010034IZ4CZ1E1A3010614I01000024IZ",
  "SC1D2010024IZSC1A20100PX36263606161616B656B656B65606F67656T6F606A686F606A6XgrgrgqmcWXg",
  "reaXmWgrgWWXeYmbcyYqWYorgggrffgrWWmYqWXgr90YWaWWWWWmXWWWWWWmWmYWWWWWeWWWWWWWWWWWWWWWWW",
  "eWW00XWYmWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWbaWW00YWeWWXWWmYWWWeWWWWWWWiuWWmWWWWWWW",
  "WWWWWauWWWWW00d//////y/ul////d+Z////Xl/ly/////m////////////////mt//V0000000"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : armIsa.Hints :=
  let h := _decH #[
  "X92J16171K1L1M1N1O1P1Q1R1D1A1S1T1U1C1I0809086D0A0C0E0B0102010304000F050DII0D090GKI0G30",
  "3X4U6JX2T030000MX4U6JX2TX0SUEUVSCSX0QROQINX8AX8X1X6DX6X2MPKOGMELCKA7861IM0100LX4U6JX2T",
  "X0SUAUVSDSX0QROQINX8X1X6CX6X2MPKOGMELCKA7861IL0105X88330321312303P2242122537226012261F",
  "XP61616162616161616161616X4606XB6XiXgrhgsrgWXgrgrgriWWWWWrgWWrgrgrgL0mWWWWWWWaWWWWWWWW",
  "WWWWWWWWaWWWWWW00eWWWWWWWYmWWWWWWWWWWWWWWYoWWWWWW00eWWWWWWWWWWWWWWWWWWWWWW00d/d///////",
  "ul//////////////uh//////V0004B789ABCDEFGH00"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : armIsa.Hints := _decH #[
  "N1A0C0C0E0E0D0B0B0B0H0D0C0C0E0C0B0C0A0C0I0I0D0I00D16060606061606361616161616000000Yrgc",
  "A0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : armIsa.Hints := _decH #[
  "XJ320B0B0E0E010C0C0C0A0H010D1D1D1B1B1B1B1B1E1E1E1E1E1E1E1E1E1E1E1E1E1E1E1E120E1E1E1E1E",
  "1E1E1E1A1D0A1D1A0C00XC1606060606160636262626262626262626262626262626262626262626262636",
  "262626262626262636262606ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X//////",
  "////////////////z/V0000000"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : armIsa.Hints := _decH #[
  "36AY0D0D00246a06XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0d////////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : armIsa.Hints := _decH #[
  "XJ4I090C0B0G0B0H0B0H0B0I0I010C0I0I0I0I0H0I1I0B010102020C0303030H0C0101020103010B010B01",
  "0C010B0A0A0H0I0H0I1035D4E6A1I30101020I0M0646860616164616060606061606361616161616061600",
  "a40Y20XorgcgWymX00Xf//+//x/rvR0YWW000000"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : armIsa.Hints := _decH #[
  "61D090D0D0H0D0013600000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : armIsa.Hints := _decH #[
  "81H0I0A090I090I0I1001I001010203018600001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : armIsa.Hints := _decH #[
  "YH5F0F150C0E0E0B0B090B0E0E01010C0C09040002020E0E030C0C0C0A0H030D1D1D12121212121E1E1E1E",
  "1E1E1E1E1E1E1E1E1E1E1E1E100E1E1E1E1E1E1E1E1A1D0A1D1A0C2D0C1D0C1F1D0F150F1B141100XKB626",
  "06360606060616063626262626262626262626262626262626262626262626263626262626262626263626",
  "26065636263636ofYanYnafaofanaofaofaofaofaoWWWWW900000emaeaXWWWWWaWWWWWWWWWWWWWWXomoY00",
  "Z////////////////////////////l/v+/V0aa000000"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : armIsa.Hints :=
  let h := _decH #[
  "bG6K1B0A010102020D0303030H0D0101020103010A010A010D010H0A0D010H090B020G0L0H0L0H0L0A0A0C",
  "0B0A0A0B0B0H0L1L0B020203030A0404040H0A0202030204020B020B020A020B0G0L0H0L0B010102020A03",
  "03030H0A0101020103010B010B010A010M090B030A0901010H0102090A090A0A1404020200000H09040A02",
  "0D0D0H010A026M1J16171K1L1M1N1O1P1Q1R1D1A1S1T1U1C1I0809086D0A0C0E0B0102010304000F050DII",
  "0D090GKI0G8001I00100000000376I6X1AK8JX6D7MX711L70102A6I6X1AKYPL8JZHMZJBZK3ZQ1X6D1AA010",
  "176I6X1AKYPL8JZHMZJB31A2703013bPUaRJbNT030000MbPUaRJbNTbLSbJEbJVbHCbHX0bFRbDQb7NbTAbTX",
  "1bRDbRX2bBPb9Ob5Mb3Lb1KaV7aT61IM0100LbPUaRJbNTbLSbJAbJVbHDbHX0bFRbDQb7NbTX1bRCbRX2bBPb",
  "9Ob5Mb3Lb1KaV7aT61IL01090C3320AI0910J000202J0203012203aT2203X68330321312303P2242122537",
  "226012261YA760606060616063616161616162616668606161646160606060616063616161616160656060",
  "6060616063616161616160666863616060645XWWWW02606B6XS61616162616161616161616X4606XB6XiXg",
  "rhgsrgWXgrgrgriWWWWWrgWWrgrgrgrWrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0mWWWWWWWaWWWWWWWWWWWWW",
  "WWWaWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWaaWWWWWW20eWWWWWWWYmWWWWWWWWWWWWWWYoWWWWWWWWWWWYWWWW",
  "WWWWWWWWWWWWWWYYmmWWWW00eWWWWWWWWWWWWWWWWWWWWWWWWWWuXrWWWXrgnomgrgcgWymXWWbgqiq00Z//d/",
  "//////ul//////////////uh/////////muv/zixp//t/ul/+//x/rvwkl/z//V0YWWWWWWWWW004B789ABCDE",
  "FGH00"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_init_state_impl }
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 0),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0)]

@[expose] def hint_kissat_init_state : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 128)]

@[expose] def hint_kissat_init_workspace : armIsa.Hints := _decH #[
  "55H0B0G0K0C2001K00100000000102072326260600e009040X//500001700"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 128),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : armIsa.Hints := _decH #[
  "X43E11121314101B1I1D1F1516171I1A0D0A0S1S0S1S0S1A0A1I0A0ICI2I1I1A0H7I081I0I2044K5CNX3X4",
  "D04200114K01000C04013070Q23302234302352X722053631130332K442K22306220322211122232221132",
  "2045X36363646XS6aXewgasbrgrgXYaegrgrgL0eWWWWWWWWWWWWWWWWWWW00aWWWmWWWWWWWWWWWWWWW00eWW",
  "WWmWWWWvpaWWWWW00Z/t//+////////////////V00061700"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_classify : armIsa.Hints := _decH #[
  "P2D1A0A090D0A091D0D080D0D0D1C0D0D0A0A080I0A0A0D0D0A30000000014I1A1010224IEA1D201008469",
  "636561636160650Y00eWYXX00mWWWWm00//l/xzzV0000000"]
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
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
