module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X0))), (.slot 0 .w64),
  (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.lt)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : armIsa.Hints :=
  let h := _decH #[
  "ZK20111213041513064714070707081919093303090606130626271407070708191909330309061A13241B",
  "03030C29141909080903080D070E0F052G0F06240G062F0B030H0I1J0K0J0C0D29042L05090C67070C2M0E",
  "062505062N0D0907053B5O0J05090C4304040P140P080B3314030303080P06H00130010036081A20300015",
  "4P6081A2F505000054P6081A2F52395020174P6081A2K9F5J307000454P6081A2F52395020274P6081A2XF",
  "9F5XE307000356081A24PY7A135010356081A2Y7A4P05000256081A2Y7A4P050002A6081A2Y7A4PZ5GZ0EY",
  "V7YR9Z250AX000796081A2Y7A4PZIHZBGZ5GZH31O9a0110D6081A2Y7A4PZIHZBGZ5GZH3ZJIZFFZMKa0L4J5",
  "9ODa0482Fa7O6081A2Y7A4PZIHZBGZ5GZH3ZJIZFFZMKa4Ja0L3975Fe132536081A21P3010136081A203000",
  "346081A2bPP040000BQ6H6O6H6T6E6XE6D6U6XH656sWWeWWWkWWzmXmiZXmZZWaWuWcXmWWYbmWcqWvamWsWa",
  "WZaoWYubYL0aWYWeXXXWWWWWWWWaXWWWWWWWWXYWmWWWWmWeWWmWWWYWmWoWWWWeWWW00YYXWaemmmWWXWWaWY",
  "WmeXWegWaWnWeWbWmeaaeWeWWYXWemfWWWeaWme00eYWWWWWWcWWimWmaXWmXXWWWWWYWmWWYWmWWWWeWWeWWW",
  "WXWWXWWWW00Xvxz/tk++///y//sdx+/ly/lZ/mwz/l/n+/lmtl/l//xz/k/b///lt+/lV00004012300"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_random_decision_level : armIsa.Hints :=
  let h := _decH #[
  "YT3G081P041P041P19091707070908190D1303190909031906190913030309030307070B0909290D070B0P",
  "0P0B0707090P091D09130D070B0P0P0B0707030P031P1719090P0P031P1P0P15120D07070714130303030P",
  "23140303030809066001P0010327G4002000337G40XNQ193010237G40Y7R13301025Z55Z727G40ZB719501",
  "016Z55Z727G40ZB7ZE906000602004B2305F2250V4054305J2316J2261KXI6062625A662625l/////////+",
  "+D16B62625l/////////++D16B6262636A5G86B656YuWaYmamamWWWWWWWWWXaefYWfeeH0mWeWWWWWWWWWWW",
  "WWWWWWWWWWWWmWWW00eeaWWeWWWWWWWXaWWXaWWWXWWeeWXY40XWgWXmWeWeWjWWWjWWaeiWZWWZWWW00X/dlt",
  "//il/////WutlWutp//yl/ll/zxN000220100"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_next_random_decision_level }
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_next_random_decision : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64)]

@[expose] def hint_kissat_decide_core : armIsa.Hints :=
  let h := _decH #[
  "Y42828191712151308130303080E0803181E0417040318131S0P0P030P1309170647190203170B07050B17",
  "25040J151E1F1K1O0M4714170407170824070728390929032P0P9001P001001401P10102640H5F28PB9D71",
  "360101540H5F28PB91350102440H5F28P13401020000003A40XFPYHFYJKXU3XT2YFEXS9YD5YBJ0Ab200294",
  "0XFPYHFYJKXU3XT2YFEXS9YD509b2001540XFPYHFYJKXU305200302004aC83043273383154824027228325",
  "16O6V6XR6B6F6B6iiaocXmmYbsbgmwWea+amYWeeWYYre00aWmmWWWWWWWWWWWWmYYWWmWW40mWYWeeWWWYWnW",
  "WWmWWeXXWWeWY20aWWWWWWWWWoWWWeWWWWWXWWWWWeWWW00X/////+/xx/ll///x+z//+dm/jzzm/l/xR00041",
  "000"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_decide_core }
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_decide : armIsa.Hints :=
  let h := _decH #[
  "Z02828191712151308130303080E0803181E0417040318131S0P0P030P1309170647190203170B07050B17",
  "25040J151E1F1K1O0M4714170407170824070728390929032P0P18090P0307040708030403090413030303",
  "09090909090019030D0309C001P001001401P101001401P10102640H5F28PB9D71360101540H5F28PB9135",
  "0102440H5F28P1340105A40XFPYHFYJKXU3XT2YFEXS9YD5YBJ0Ab2002940XFPYHFYJKXU3XT2YFEXS9YD509",
  "b2001540XFPYHFYJKXU30520021ZTP13101003ZTP40ZS90300022ZTP4002000502004aC830432733831548",
  "240272283251X3230402240IO6V6XR6B6F6B69606M6361616161616360636eWWWWWWiiaocXmmYbsbgmwWea",
  "+amYWeeWYYre00YWWWWWXWWWWWWWWWWWaWmmWWWWWWWWWWWWmYYWWmWW40XWWWWYWmfWmWWWWWmWYWeeWWWYWn",
  "WWWmWWeXXWWeWY20eWWWYXWWaWWWaWWWWWWWWWoWWWeWWWWWXWWWWWeWWW00ly////x+/j+/////+/xx/ll///",
  "x+z//+dm/jzzm/l/xR00041000"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
