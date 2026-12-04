module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27))]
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
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X26)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : armIsa.Hints := _decH #[
  "XU3001021324150413031413060703181914272702400010140424035305040A17101305130A0403330A08",
  "0B0C1000040A0D23051E0519093707030A230255500000002581514FR3X1405A00100000084YJB8151YI81",
  "0441107YJB8151YI8Z0EYKC4F107411304001023Y42301122102O51V6XuXtZWyWnmYWdWerWaiqfYfmgwqYn",
  "Xj10eWWWWWWWWWWWWWXWWWWWWWWWWWWWW00aWeeWYabWYWXYWemWWWWWaWWWWWYW80uWpXWjWWmWWZWWWWWWWW",
  "WWmWWWmWWW00////t/ll/xtn/x/zx/k//////t//+l/x/F0001220"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_parse_clause : armIsa.Hints := _decH #[
  "aE311G1H1I13040J7K0K1809090C0A200K000A070B090A0C0303190C041C0C10031000270808270707290K",
  "050L0M030A2M350A05430303040613330303040613330303040613330303040610030A0D4303030406000D",
  "100D0559200N0K030D34030D1544040G0D0K0K1K03040303100A10170A0027051O19181C1B170E40151005",
  "00100K2500004000100020032303J00130010049G4F71BH37L94031079G4F71BHDIHJ5P2ML702139MMNL4F",
  "BHDIHJ5P719G28091231AMMNL4FBHDIHJ5P719GS810Am11156YH771BH4FYILYJ90610007YH7YILYJ99G4F7",
  "1BH107111079G4F71YH7YILYJ9BH107811389G4F71YH7YILYJ9BHYN008a800189G4F71YH7YILYJ9BHYN008",
  "a800189G4F71YH7YILYJ9BHYN008a800189G4F71YH7YILYJ9BHYN008a800824F711H201104YH771BH4F243",
  "4123534F71b5H03400034F71b5H1G34114000000394FbK4cBCcDBbM3cF7c98c79c5O09200284FbK4cBCcDB",
  "bM3cF7c98c79082001040410231fQ6ZZYbiZXWahigreugaWWWdWWdWWxmWYWWyWXWdYWkaWyeXuWWXmWcWWnY",
  "aaWWWcWaXygL0eXXWWWWWWWWWmeWWaWaWWWXWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWmmWWWYXW",
  "mWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWWXWemaXeWW00XWWWWWWWWXaWWWeWXWWWZWWZWWfmWWWYi",
  "WmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00///////tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+//z//Xl",
  "/xu///////yWk/tyl//V0000920567894A"]
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 48),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192)]

@[expose] def hint_kissat_tumble_finish : armIsa.Hints := _decH #[
  "X9240B0217190504040B141K040A040A1000083K08183K08183K081C082K0C040A0D30042K000D04040B40",
  "00000023437BC90300005437BC9A72Y0X/////VE18501006437BC9A72Y0X/////VE2Y0X/////VO14601000",
  "XWWciWWvXwZqdWWWnWb10eWWeWWWWWWWWXWWXW00aWWbWWWWWWWWemWWm80YaWmeWeWmXaaWWWW00//tl/qz/x",
  "/t/l/cz/+bF00000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : armIsa.Hints := _decH #[
  "YQ3323000D17050A05130373040A0D330D83054K0K3307065M1K0K0K030K0M04060H031K0K330706230D14",
  "070906070K031D04030K0D030D15130B021719050A051404083K08183K08183K081C082K0C030A0D34032K",
  "040D03030BJ00130010024F5102000124F5102000044FB0E751134010044FB0E75114401062514F1020100",
  "2514F3HMG2030024F5134H32030024F512HG202013514FXHG304M303005XFHXGM514FXHG0500063514FXVG",
  "304M3030934FYL051133010034F51YL0133010334F51YL0133010624FYL002000144FYL0ZDBZI904000064",
  "FYL0ZDBZI9ZG72Y0X/////VE186010074FYL0ZDBZI9ZG72Y0X/////VE2Y0X/////VO137010304001023ZG2",
  "303122100YWWiuWXoZqdekWWYmmWWWWWWXWWWWWWWWWWWWWZ+gWuWbgrWWXWL0mWWmWWWWWWWWWmWWefWmeWWW",
  "eWWWWYmWWmWWWWWeWmWWWWWee00eWWgWWWWWWWWgeaaaamWbWaWaWYWeXgWWeYmeWWaWgWWWWbaa00aeXWmWmX",
  "WYeWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00X///k//fx/t/l+//Xlttps/dslt/n/Z/liZ//Zu/l//p",
  "/X////mttV0001520567"]
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 272),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_parse_dimacs_body : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 928)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
