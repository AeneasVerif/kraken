module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS06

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
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X9)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : armIsa.Hints :=
  let h := _decH #[
  "XV300102132415040413031413060703181914272702400010140424035305040A17101305130A0403330A",
  "080B0C1000040A0D23051E0519093707030A230255500000002581514FS3X2405A00100000084YKB8151YJ",
  "810441107YKB8151YJ8Z1EYLC4F107411504001023F2304R2240Q2301122106J6651S626X46V6dWcyiZmYc",
  "WeWyXYqWnonafcXhgmgaXj10XWWWWWWWWWWWWWWaWWWWWWWWWWWWWW00mXXWWemqWeWaeXYWWWWWWmWWWWWYW8",
  "0ZWYiaXqWYWWWiWWWWWWWWWYWWWYWWWW00Z///+/zz//k+d/l/tlzx/////+///v//x/F000122000"]
  { h with crossData := CrossOracleS06.cd_arm_kissat_activate_literal }
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_parse_clause : armIsa.Hints :=
  let h := _decH #[
  "aC311G1H1I13040J7K0K1809090C0A200K000A070B090A0C0303190C041C0C10031000270808270707290K",
  "050L0M030A2M350A05430303040613330303040613330303040613330303040610030A0D4303030406000D",
  "100D0559200N0K030D34030D1544040G0D0K0K1K03010G0G130A13140A0324051814101H1M170943151305",
  "03130K250303430323032303J00130010049G4F71BH37L94031079G4F71BHDIHJ5O2ML702139MMNL4FBHDI",
  "HJ5O719G28091231AMMNL4FBHDIHJ5O719GS810Am11156YH771BH4FYILYJ90610007YH7YILYJ99G4F71BH1",
  "07111079G4F71YH7YILYJ9BH107811389G4F71YH7YILYJ9BHYN008a800189G4F71YH7YILYJ9BHYN008a800",
  "189G4F71YH7YILYJ9BHYN008a800189G4F71YH7YILYJ9BHYN008a800824F711H201104YH771BH4F2434123",
  "534F71b5H03400034F71b5H1G34114000000394FbK1cBHcDMbMGbLGc90c74c5809X200284FbK1cBHcDMbMG",
  "bLGc90c7408X200104051023OXA666167676762606H6S6D6D6D606G666L68606F6XS6B6A6A6iifiZXWahig",
  "reugaWWWdWWdWWxmWYWWyWXWdYWkaWyeXuWWXmWcWWnYaaWWWcWaXygL0eWXWWWWWWWWWWeWWaWaWWWXWeWWeW",
  "eWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWmmWWWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWW",
  "XWemaXeWW00aWWWWWWWXaWWWeWWWWWZWWZWWfmWWWYiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00Z//////",
  "tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+//z//Xl/xu///////yWk/tyl//V00009206789A5B00"]
  { h with crossData := CrossOracleS06.cd_arm_kissat_parse_clause }
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 48),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_tumble_finish : armIsa.Hints := _decH #[
  "X9240B0217190504040B141K040A040A1000083K08183K08183K081C082K0C040A0D30042K000D04040B40",
  "00000023437BC90300005437BC9A72Y0X/////VE18501006437BC9A72Y0X/////VE2Y0X/////VP14601007",
  "E6C656S666A6D6XWWciWWvXwZqdWWWnWb10eWWeWWWWWWWWXWWXW00aWWbWWWWWWWWemWWm80YaWmeWeWmXaaW",
  "WWW00//tl/qz/x/t/l/cz/+bF0000000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : armIsa.Hints :=
  let h := _decH #[
  "YP3323000D17050A05130373040A0D330D73054K0K3307065H1K0K0K030K0M04060H1K0K330706230D1407",
  "0906070K031D04030K0D030D15130B021719050A051404083K08183K08183K081C082K0C030A0D34032K04",
  "0D03030BJ00130010024F5102000124F5102000044FB0E751134010044FB0E75114401062514F102010025",
  "14F3HMG2030024F5134M32030024F512MG202013514FXGG304M303005XEHXFM514FXGG0500063514FXUG30",
  "4M3030934FYJ051133010034F51YJ0133010334F51YJ0133010624FYJ002000144FYJ0ZBBZG904000064FY",
  "J0ZBBZG9ZE72Y0X/////VE186010074FYJ0ZBBZG9ZE72Y0X/////VE2Y0X/////VP137010104001023EN6F6",
  "06A6S6X96O67676R6S666A6D6eWXpWWcekmzXuWWgYWWWWWWWaWWWWWWWWWWWWX+gWuWbgrWWXWL0YWWYWWWWW",
  "WWWWYWWXXaYXWWWXWWWWXeWWeWWWWWeWmWWWWWee00XWWXeWWWWWWWXfWmmmoWWqWmWmWeaWrWWaXeaWWaWgWW",
  "WWbaa00nWaYWYWaWfWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00d//zx/zdl+/z/x/yb+++kxy+v+/+dy",
  "ltsX//nylt//p/X////mttV000052067800"]
  { h with crossData := CrossOracleS06.cd_arm_kissat_parse_dimacs_body_impl }
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 288),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_parse_dimacs_body : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 896)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mark_added_literal", [i64, i32], []), 0),
   (("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
