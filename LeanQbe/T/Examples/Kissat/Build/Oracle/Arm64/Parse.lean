module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS10

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : armIsa.Hints := _decH #[
  "U30010213241504041303141306070318191427270240001014042403530520000000254A5181S3X2405A0",
  "0504001023F2304R2240Q2301122104J6651S626nonafcXhgmgaXj10aWWWWWWWWWWWWWW00YWWWWWWmWWWWW",
  "YW80mWWWYWWWYWWWW00lx/////+///v//x/F000122000"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_parse_clause : armIsa.Hints :=
  let h := _decH #[
  "aC311B1C1D13040E7F0F1809090G0H200F000H070G090H000903190004100010031000270808270707290F",
  "050I0J030H2J350H05430303040613330303040613330303040613330303040610030H0K4303030406000K",
  "100K0559200L0F030K34030K1544040B0K0F0F1F03010B0B130H13140H0324051814101J1C170943151305",
  "03130F250303430323032303K001300100000000049B4A71BC3JI94031079B4A71BCDDHE5M2JI702139MJN",
  "I4ABCDDHE5M719B28091231AMJNI4ABCDDHE5M719BS810Am11156YHJ71BC4AYIIYJ90610007YHJYIIYJ99B",
  "4A71BC107111079B4A71YHJYIIYJ9BC107811389B4A71YHJYIIYJ9BCYN008a800189B4A71YHJYIIYJ9BCYN",
  "008a800189B4A71YHJYIIYJ9BCYN008a800189B4A71YHJYIIYJ9BCYN008a800824A711J201104YHJ71BC4A",
  "2434123534A71b5J03400034A71b5J1B34114000000394AbK1cBJcDCbMBbLBc90c74c5809X200284AbK1cB",
  "JcDCbMBbLBc90c7408X200104051023OXA666167676762606H6S6D6D6D606G666L68606F6XS6B6A6A6iifi",
  "ZXWahigreugaWWWdWWdWWxmWYWWyWXWdYWkaWyeXuWWXmWcWWnYaaWWWcWaXygL0eWXWWWWWWWWWWeWWaWaWWW",
  "XWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWmmWWWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYW",
  "mWWWWWWXWemaXeWW00aWWWWWWWXaWWWeWWWWWZWWZWWfmWWWYiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00",
  "d//////tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+//z//Xl/xu///////yWk/tyl//V00009206789A5B00"]
  { h with crossData := CrossOracleS10.cd_arm_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 48),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_tumble_finish : armIsa.Hints := _decH #[
  "XA2408021G1N05040408141F040H040H100409001F09191F09191F0919071F09040H0K30042F000K040408",
  "40000000234378CN03000054378CNAG2Y0X/////VO175010064378CNAG2Y0X/////VO2Y0X/////VP176010",
  "08E6C65616L656A6D6mWZcWWfXegYWWWnWb10aWWaWWWWWWWXWWXW00YWWYmWWWWWWemWWm80XWWeWWWWWWaWW",
  "WW00l/xt/wk/x+/t/cz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : armIsa.Hints :=
  let h := _decH #[
  "Z43323000K17050H05130373040H0K330K73054F0F2103065C1F0F0F030F0B04060C1F0F21090611000611",
  "0006110306230K14000706000F030K14030F0K0K030K151309021G1N050H05140307041F07171F07171F07",
  "17001F07030H0K34032F040K030309N001300100000000024A5J02000124A5J02000044AB0E75J13401004",
  "4AB0E75J144010625J4A182010025J4A3CB12030024A5J30B12030024A5J2B12020135J4AXG12CB302005X",
  "ECXFB5J4AXG105000535J4AXT120B3020035J4AXT11B3010034A5JXT11B3010035J4AXT11B3010B34AYT85",
  "J133010034A5JYT8133010334A5JYT8133010824AYT802000144AYT8ZM9ZRN04000064AYT8ZM9ZRNZPG2Y0",
  "X/////VO106010074AYT8ZM9ZRNZPG2Y0X/////VO2Y0X/////VP107010104071023IN6F606A6S6X7676565",
  "6K676C6R616L656A6D6YWWiuWXabXeeWWbXWWWWWWWWYWWWWWWWWWWWWWWWX+gWuWbgrWWXWL0mWWmWWWWWWWX",
  "WWWmmmWmmWWeaYWeWWWWgWWeWWWWWeWmWWWWWee00eWWgWWWWWWWqmeeeeXWWgWeaYXWaWYXWbeWaXeaWWaWgW",
  "WWWbaa00aWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00Z///k//fx/lx+/+Y/lldlb/di/",
  "lnuyln/Zzzml/nylt//p/X////mttV000052067800"]
  { h with crossData := CrossOracleS10.cd_arm_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 288),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_parse_dimacs_body : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 912)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
