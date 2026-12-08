module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS09

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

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
  "YH311B1C1D13040E7F0F190707040G280F030G08070H0G0H0I04130H0I1H0H1H041H0H280909280808230F",
  "050J00030G20354707070406000K100K055J200L0F070K34070K1504040G4404000K0F0F1F0304D0013001",
  "000000000000000049B4A71BC33J94031079B4A71BCDDHE5M20J702139M0NJ4ABCDDHE5M719B29791231AM",
  "0NJ4ABCDDHE5M719BS917Am111564A71YH3BCYIJYJ90640007YH3YIJYJ99B4A71BC107111624A711J20110",
  "44A71YH3BC2474423534A71ZNJ03400034A71ZNJ103411104051023FXA666167676762606H6I666L68606L",
  "6kWWWdWWxmWYWWyWXmWcWWnYaaWWWcWaXygL0mWWaaWaWWWXWeWWWWWWWWWWWWWYWXWmWWWW00qeWaYYWYgWXW",
  "mamWeWYWmWWWWWWXWemaXeWW00cWWWZWWfmWWWYiWWmWYvWinoWWWWYWWWWW00l/sdd/txv/vZ/z+lo//l/xu/",
  "//////yWk/tyl//V0000920467895A00"]
  { h with crossData := CrossOracleS09.cd_arm_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 80),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_tumble_finish : armIsa.Hints := _decH #[
  "XB240N021H1I0504040N141F040G040G0O052408071F08181F08181F0818091F080G0K3704081F070K0404",
  "0N4000000023437NCI0300004437NCIAH19401027437NCIAHPO2Y0Z/////VP2Y0X/////VQ19701009E6C63",
  "65616L6F606C6aWWnmWamqbXYWWWnWb10XWWXeWWWWWWWnWWXW00mWWqWWWWWWaemWWm80eWeWWWWWWWWWaWWY",
  "W00Z/+z/+dlz/lx/tcz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : armIsa.Hints :=
  let h := _decH #[
  "Z23323080K17050G0923740G0K340K73054F0F2104065B1F0F0F030F0004060B1F0F210306110306110306",
  "110406230K140F07060F030K14030F0K0K030K030K15130N021H1I050G0O2309041F09191F09191F091907",
  "1F090G0K3403091F040K03030NN001300100000000024A5J02000124A5J02000044AB8E75J144010264AB8",
  "E7H95J2Y0l///////////VP146010325J4A182010025J4A30B12030024A5J37012030024A5J2012020135J",
  "4AXF120B302005XD0XEB5J4AXF105000535J4AXS12703020035J4AXS1103010034A5JXS1103010035J4AXS",
  "1103010B34AYS85J133010034A5JYS8133010434A5JYS8133010924AYS802000144AYS8ZMNZRI04000054A",
  "YS8ZMNZRIZPH175010284AYS8ZMNZRIZPHZUO2Y0Z/////VP2Y0X/////VQ178010104061023KI626F6A6S6X",
  "76765656K676C646M62616L6F606C6XWWaiWXabXeemWqaWWWWWWWWWeWWWWWWWWWWWWWWWdveZWXgrfWXWL0e",
  "WWgWWWWWWXaWWYYYZWYYWWXWmeXWWWWXWWXWWWWWXWYmWWWYee00aWWbWWWWWWWoXXXXXWaWXfXWmeaWmWeaWr",
  "WWmbWmWWmXeWWWXaa00YWYWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWXWWWWXWWW00X///tl/nx/lx+",
  "/+hzzyyzytyybz+dZn+dyltsX/+dn+//+lyd///yttV000052046700"]
  { h with crossData := CrossOracleS09.cd_arm_kissat_parse_dimacs_body_impl }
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
