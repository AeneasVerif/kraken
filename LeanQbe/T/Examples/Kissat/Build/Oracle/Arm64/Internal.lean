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
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X5))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : armIsa.Hints :=
  let h := _decH #[
  "Y72000111213141516170809084A0A0A3B0C0D0E0B0FBF2FBF2FBF2D0A090G4A0A0A5D2D0G1A1D081C1404",
  "0809081D0D7D0A090G3D0G141D0D7D0A090H3D0H1A1I0I7D0I091H3D0HE0000000014I01000094I70L7J6H",
  "5F4D3B2911D9010094I70L7J6H5F4D3B2911D9010614I01000114I01000034IZJ4ZGC1D3010034IZJ4ZGC1",
  "A3010614I01000024IaB41D2010024IaB41A201031b0A1D101001b0A1D101001b0A1D10100SX3666061616",
  "16G656G656G65606F67656T6F606A686F606A686F606B6XmWbgrWmcWXgreaXmWgrgWWXeYmbcyYqWYpkzggj",
  "xrfftkrWWyYqWXgr90mYaWWWWYWaWWWWWmXWWWWWWmWmYWWWWWeWWWWWWWWWWWWWWWWWWWWeWW00eXYWWWWXWY",
  "mWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWWWWbaWW00mXWWWaWYWeWWXWWmYWWWeWWWWWWWimWWmWceWW",
  "WvWWWZaWWWimWWWWW00ddzv////y/ul////d+Z////Xl/ly/////m///////////////////mt//V0000000"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : armIsa.Hints := _decH #[
  "R2J141C1E1B111213151617101F1K1D1A1L1M080908X8I0N090GKI0G303X4A6JX2D030000IX4A6JX2DX0KU",
  "FS0Q7O6I2X8MX6LM5K3G1EBCEAC841II0100IX4A6JX2DX0KUFS0Q7O6I2X8MX6LM5K3G1EBCEAC841II01003",
  "ZN606XB6bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgrgL0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWW00XWWWWWW",
  "WWgWWWWWWWWWWWWWWWYoWWWWWW00XWWWWWWWWWWWWWWWWWWWWWWW00/y////////X///////////////uh////",
  "//V00004012300"]
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : armIsa.Hints := _decH #[
  "N1A04040C0C0D0E0E0E0H0D04040C040E040A040I040D0400D16060606061606361616161616000000YrWc",
  "A0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : armIsa.Hints := _decH #[
  "XJ310E0E0C0C0B0404040A0H0B0D1D1D1E1E1E1E1E1C1C1C1C1C1C1C1C1C1C1C1C1C1C1C1C110C1C1C1C1C",
  "1C1C1C1A1D0A1D1A0400XC1606060606160636262626262626262626262626262626262626262626262636",
  "262626262626262636262606ganaofaoaofaofaofaofaoeW000000maWWWWWmWWWWWWWWWWWWWWcA0X//////",
  "////////////////z/V0000000"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : armIsa.Hints := _decH #[
  "36AY0D0D00246a06XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0d////////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : armIsa.Hints := _decH #[
  "XJ4I09040E0G0H0E0E0H0E0I0I0B040I0I04040H0I1I0E0B0B0101040202020H040B0B010B020B0E0B0E0B",
  "040B0E0A0A0H0I0H0I1035D4C6A1I3010102045M0646860616164616060606061606361616161616061600",
  "a40Y20XYrWcgWynX00Xf//+//x/qvR0YWW000000"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : armIsa.Hints := _decH #[
  "61D090D0D0H0D0013600000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : armIsa.Hints := _decH #[
  "81H090D0I0I090I0I1001I00100186000010G0Zw10000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : armIsa.Hints := _decH #[
  "YH560617040C0C0E0E090E0C0C0B0B040409030501010C0C020404040A0H020D1D1D11111111111C1C1C1C",
  "1C1C1C1C1C1C1C1C1C1C1C1C150C1C1C1C1C1C1C1C1A1D0A1D1A042D041D04141D0417041E131B00XKB626",
  "06360606060616063626262626262626262626262626262626262626262626263626262626262626263626",
  "26065636263636ofYanYnafaofanaofaofaofaofaoWWWWW900000emaeaXWWWWWaWWWWWWWWWWWWWWXomoW00",
  "Z////////////////////////////l/v+/V0aa000000"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : armIsa.Hints :=
  let h := _decH #[
  "b26K1A0D0E0E0B0B0I0101010H0I0E0E0B0E010E0D0E0D0E0I0E0H0D0I0E0H090A0B0G0H0B0B0H0B0D0D04",
  "0A0D0D0A0A0H0L1L0A0B0B01010D0202020H0D0B0B010B020B0A0B0A0B0D0B0A0G0L0H0L0A0E0E0B0B0D01",
  "01010H0D0E0E0B0E010E0A0E0A0E0D0E04090A010D090E0E0H0E090B0D090D0D12020B0B03030H09020D0B",
  "0I0I0H0E0D0B641J1E1B111213151617101F1N1D1K141C1L1M080908X8I0A090GKI0G7001I0010366MAK8O",
  "X6I7JX7E1L6010296MAKYPL8OZH4ZJAZK1ZQEX6I1D9010166MAKYPL8OZH4ZJA3EDB603013bPCaRJbN40300",
  "00IbPCaRJbN4bLKbJDbHNbFFbD0b75bTMbRLbB7b96b53b32b11aVBaTE1II0100IbPCaRJbN4bLKbJDbHNbFF",
  "bD0b75bTMbRLbB7b96b53b32b11aVBaTE1II010106304036027XU760606060616063616161616162616668",
  "6061616461606060606160636161616161606560606060616063616161616160666863616060645XWWWW02",
  "606B6ZQ606XB6bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgrgrWrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0YWWWW",
  "WWWWmWWWWWWWWWWWWWWWWaWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWaaWWWWWW20XWWWWWWWWgWWWWWWWWWWWWWW",
  "WYoWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWYYmmWWWW00XWWWWWWWWWWWWWWWWWWWWWWWWWWWuXrWeWXreXomgrW",
  "cgWynXWWbgWiq00d/y////////X///////////////uh/////////muv/zaxp//t/ul/+//x/qvwkl/z//V0YW",
  "WWWWWWWW0014012300"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_init_state_impl }
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 0),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0)]

@[expose] def hint_kissat_init_state : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 48)]

@[expose] def hint_kissat_init_workspace : armIsa.Hints := _decH #[
  "55H0E0G0K041001K0010102007326260600e009040//500001000"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 48),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : armIsa.Hints :=
  let h := _decH #[
  "Y53C1B111213161E1D1A17101F141A1N0D040N1N0N1N0N14041A040ACA2A1A140H7A0814091E0C1A081A09",
  "040A34090B02011A0A0C090G240813081C0C34040E092E0P585D0D404X4D554INQ04200114I01000854IZ6",
  "2X4D55Z5B1A5811074IZ62X4D55Z5BZJ3Z711A7811F02089Q235722349023660237AT22768227738319328",
  "30533B22250142B329162274222821226422282322757X36363646Y86V6XA6mWkWjuudWaiWmXuYanXewgas",
  "brgrgXYaegrgrgL0YWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWW00XWYYWWnXeWmWemaaWWWmWWWWWWWWWWWWW",
  "WW00cWaueZeWaWWWuWWWWWeWWWWWWWWWvpaWWWWW00l///z/xx/+zyl+//k/tt//+////////////////V0008",
  "000"]
  { h with crossData := CrossOracleS04.cd_arm_kissat_init_fresh_variable }
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_classify : armIsa.Hints := _decH #[
  "P2D1A0A090D0A091D0D080D0D0D140D0D0A0A080I0A0A0D0D0A30000000014I1A1010224IEA1D201008469",
  "636561636160650Y00eWYXX00mWWWWW00//l/xzzV0000000"]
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
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
