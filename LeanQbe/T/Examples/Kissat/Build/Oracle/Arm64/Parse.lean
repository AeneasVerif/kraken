module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS08

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : armIsa.Hints := _decH #[
  "U30010213241504041303141306070318191427270247071714042003530520000000254A5181S3X2405A0",
  "01040010234J6651S626nonafcXhgmgaXj10aWWWWWWWWWWWWWW00YWWWWWWmWWWWWYW80mWWWYWWWYWWXW00l",
  "x/////+///v//x/F0000320400"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_parse_clause : armIsa.Hints :=
  let h := _decH #[
  "YD311B1C1D13040E7F0F140707090G280F030G0907080G080H0I13080H18081I0H1I0I290404290909230F",
  "050J00030G20354000000406130K0550230L0F341J0K1504040G4404000K0F0F1F0304F001300100000000",
  "0000000049B4A71BC37J94031079B4A71BCDDHE5M20J702139M0NJ4ABCDDHE5M719B24791231AM0NJ4ABCD",
  "DHE5M719BS417Am1115671BC4AYH7YIJYJ906800079B4A71YH7YIJYJ9BC137811189B4A71YH7YIJYJ9BCYL",
  "308a800424A711J20110471BC4AYH724J48232571BC4AYH7Z3J145O11234A71ZKJ03400034A71ZKJ103411",
  "104051023DXA666167676762606H6M6Q616L6dWWWXuZkWWaWyWXmWcWWnYaaWWWcWaXygL0eWWYYWYWWWaXWW",
  "WWWWWWWWWWWYWXWmWWWW00gaWYXXWXeWaYWmWeWYWmWWWWWWXWemaXeWW00ZWWWWuXcWWWWiWWmWYvWaWmWWWW",
  "YWWWWW00d/xZp/xzy/zl/tv+//l/xu///////yWk/tyl//V0000920467895A00"]
  { h with crossData := CrossOracleS08.cd_arm_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 80),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_tumble_finish : armIsa.Hints := _decH #[
  "XB240N021H1I0504040N141F040G040G0O052408071F08181F08181F0818091F080G0K3704081F070K0404",
  "0N4000000023437NCI0300004437NCIAH19401027437NCIAHPO2Y0Z/////VP2Y0X/////VQ19701009E6C63",
  "65616L6F606C6aWWnmWamqbXYWWWnWb10XWWXeWWWWWWWnWWXW00mWWqWWWWWWaemWWm80eWWWWWWWWWWWaWWY",
  "W00Z/+z/+dlz/lx/tcz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : armIsa.Hints :=
  let h := _decH #[
  "Z03323080K17050G0923740G0K340K73054F0F2104065B1F0F0F030F0004060B1F0F210306110306110306",
  "110406230K140F07060F030K14030F0K03031K15130N021H1I050G0O2309041F09191F09191F0919071F09",
  "0G0K3403091F040K03030NO001300100000000024A5J02000124A5J02000044AB8E75J144010264AB8E7H9",
  "5J2Y0l///////////VP146010325J4A182010025J4A30B12030024A5J37012030024A5J2012020135J4AXF",
  "120B302005XD0XEB5J4AXF105000535J4AXS12703020035J4AXS1103010034A5JXS1103010035J4AXS1103",
  "010B34AYS85J133010035J4AYS8133010135J4AYS8133010335J4AYS8133010524AYS802000144AYS8ZLNZ",
  "QI04000054AYS8ZLNZQIZOH175010284AYS8ZLNZQIZOHZTO2Y0Z/////VP2Y0X/////VQ178010104061023K",
  "I626F6A6S6X76765656K6567616N62616L6F606C6YWWeuWYegYmnWXeeWWWWWWWeWWWWWWWWWWWWWWWdveZWX",
  "grfWXWL0mWWqWWWWWWYeWWaWeWYWWXWmeXWWWWXWWXWWWWWXWYmWWWYee00eWWgWWWWWWXaYYYWbWnfXWmeaWm",
  "WeaWrWWmbWmWWmXeWWWXaa00aWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWXWWWWXWWW00Z///k//Zt+",
  "/tz/ytxxx/r+ybz+dZn+dyltsX/+dn+//+lyd///yttV000052046700"]
  { h with crossData := CrossOracleS08.cd_arm_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 352),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_defrag_vectors_impl", [i64], []), 112)]

@[expose] def hint_kissat_parse_dimacs_body : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 976)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 48),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_defrag_vectors_impl", [i64], []), 112)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
