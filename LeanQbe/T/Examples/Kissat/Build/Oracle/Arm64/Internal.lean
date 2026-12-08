module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)),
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
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 5 .w64), (.slot 1 .w64), (.slot 0 .w64),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_zero_tables_part1 : armIsa.Hints :=
  let h := _decH #[
  "XN20001112131415161708090A6B1B2C080D0E0F6F2F6F2F6F28090G6B1B38280G1B180H1C1E0E08090D28",
  "7B090G3B0G1C287B0I0I3B0I1JA014J01000094J70L7J6H5F4D3B2911890103A4J70L7J6H5F4D3B291OA18",
  "A010314J01000114J01000034JZ3EZ0C1B3010344JZ3EZ0CZ6D1B4010314J01000024JZQC1B2010024JZQC",
  "1B20100PP696263606161616B656B656B656F6264656Q626F6A686F6A6bgrgrgoWuWgrgfWiWbgraWWqXeYp",
  "gjgWYorgggrffgrWYqwqWXgr90eWqWWWWaWgWWWWYeWeXWWWWWbWWWWWWWWWWWWWWWWYeWW00aWgWWWWYWbWWW",
  "WXWWaWmWWWWYmWWWWWWWWWWWWWWWXWWW00eWWWWeWaWWWWaWWWWWWWciWWWWWWWWWWWWWWWauWWWWW00//////",
  "/p/X////v/m////yt/t+l////ul///////////////yt//V0000000"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_zero_tables_part1 }
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : armIsa.Hints :=
  let h := _decH #[
  "X7281A1K1L1M101N1O1P1Q1R1S1B1C1T1U1D1E0J090J7B0C0D0E1F0102030405060708HJ090GKJ0G303X4U",
  "68X2T030000KX4U686VX2TX0X0UX1SSQROQINX8X2X6X3MPKOG0EMCLAK8A2Y0Z/////V71JK0103OX4U6VX2T",
  "X0CX0X0UBUX1SSQROQINX8EX8X2X6DX6X3MPKOG0EMCLAK8AXB8XBX41JO0109XBA3003113223333541C3003",
  "11322333345354K2242122439224012241X5224412245P8220231202213GXC6C6161616261616161616161",
  "616X26XB6sWrgrrhgrWXgrgrgreWWXWYrgWWrgrgrgL0eWWWWWWWYmWWWWWWWWWWWWWWXaWWWWWW00aWWWWWWW",
  "XeWWWWWWWWWWWWWWWmWWWWWW0000Z/p///////yd//////////////+h//////V0006B6789ABCDEFG00"]
  { h with crossData := CrossOracleS03.cd_arm_kissat_zero_tables_part2 }
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : armIsa.Hints := _decH #[
  "M1B0C0C0D0D080E0E0E0I080C0C0D0C0E0C0B0C0J0J1J00D16060606061606361616161616YWWW000000Yr",
  "gcA0l/+/V0000000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : armIsa.Hints := _decH #[
  "XH310E0E0D0D0F0C0C0C1I0F0818181E1E1E1E1E1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D110D1D1D1D1D1D",
  "1D1D1D2D1B1D0C00XC16060606061606362626262626262626262626262626262626262626262626362626",
  "26262626262636262606garaofaoaofaofaofaofaoem000000maWWWWWmWWWWWWWWWWWWWWcA0X//////////",
  "////////////z/V0000000"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : armIsa.Hints := _decH #[
  "36BY080800246a06XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0d////////////////////////////////////V0000000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : armIsa.Hints := _decH #[
  "XJ4J090C0E0G0E0I0E0I0E0J0J0F0C0J0J0J0J0I0J1J0E0F0F01010C0202020I0C0F0F010F020F0E0F0E0F",
  "1F0E0I0B0B0I0J0I0J103584D6B1J3010102025L064686061616461606060606160636161616161626YWWW",
  "WWWWW00a40Y20XorgcgWymX00Xf//+//x/rvR0YWW000000"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : armIsa.Hints := _decH #[
  "6180908080I080013600000000YR0000000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : armIsa.Hints := _decH #[
  "81I0J0B090J090J0J1001J001010204518600001000ZwT0000000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : armIsa.Hints := _decH #[
  "R5U0U1N0T0J0J0L0L090L0J0J0M0M0T0T090T1J1J2J1U2U2U1L1T1M01040910658B626066636263636aogr",
  "bgmWW900000YaXYWoY00//////v+/V0aa00066789AB00"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) :=
  [(("kissat_init_ptrs", [i64, i64, i64], []), 0)]

@[expose] def hint_kissat_init_state_impl : armIsa.Hints :=
  let h := _decH #[
  "YJ6L1B080E0E0F0F0J0101010I0J0E0E0F0E010E080E0C0C1C0I0J0U080I180B0B0E0E0J0F0F0F0I0J0B0B",
  "0E0B0F0B080B080B1B0T09080F0J090B0B0I0B0E090J090J0J211E02020I09010J0E0U0U0I0B0J0E6T4001",
  "J00100000000396KALX9M8X1Y1TY38Y4FYABX6U1J9010166KALX9M8X1Y1TY383BJE6030206302091060X42",
  "085X7760606060616063616161616162616460606060616063616161616160666863616060645XWWWW0260",
  "6B6gmWWYmWWWeWWWWWaWWWWG0YWWWWWWWWWWWWWWWW20XWWWWWWWWWWmmWWWW00iWwmWWWwreveebgqiq00///",
  "uii/+sjv//x/+kl/z//V000156789A00"]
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
  "55I0E0G0K0C2001K00100000000102060326260600e009040X//500001600"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 208),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_init_fresh_variable : armIsa.Hints := _decH #[
  "X4381C1D1E1F111M1T1U121314151J160L0B07170717071B0B1J0B0JC82J1J180I7J0H1J0J2044K5LNUX4L",
  "04200114K010001040740655X36363646XS6aXewgasbrgrgXYaegrgrgL0eWWWWWWWWWWWWWWWWWWW00aWWWm",
  "WWWWWWWWWWWWWWW00eWWWWmWWWWvpaWWWWW00Z/t//+////////////////V000056789A00"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_classify : armIsa.Hints := _decH #[
  "P281B0B09080B0918080H0808081C08080B0B0H0J0B0B08080B30000000014J1B1010224JEB18201008469",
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
