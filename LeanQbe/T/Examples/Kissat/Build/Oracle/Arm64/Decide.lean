module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.lt)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : armIsa.Hints :=
  let h := _decH #[
  "Y62011121304151306471417070819190933030609061306471417070819190933030609061A13040B0303",
  "0C391419090813040B03030C0403140B03080B391403061909080306B00130010000000003A26081030001",
  "54D6081A2F505000054D6081A2F52395020174D6081A2K9F5J307000454D6081A2F52395020174D6081A2X",
  "F9F5XE30700045A26081Y7A4D13501035A26081Y7A4D0500053A260811330101020018Q6K6I6K6S6XC6563",
  "6YWhWWXWWWWXYuWWqWZaoXYuaWZaoXYubYL0eWeWWWWaWfWWeWXaWnWWWWeWWnWWWWeWWW00amamXegYaameaW",
  "moWemWWeaWmemWWeaWme00YWfWWXWWWWXYeWWWWXWWXYWWWXWWXYWWW00lo/o/zlhxmo/lt+Yh/Y///lt+/Y//",
  "/lt+/lV000052034500"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision_level : armIsa.Hints := _decH #[
  "YU3D08130413041315051707070508150E1909150505091506150519090905090907070B0505250E070B03",
  "030F0F05030B051E05190E070B03030F0F09030B0F131715050303091313031G1F07070E07141303030303",
  "2914050619090805066001300100000000327D4202000337D42XNH153010237D42Y7I1F301027ZB7Z5GZ7F",
  "7D422Y0XeXhxlxxslWgFJ2Y0bmqlqbrcfg/vDK157010602021B2306F2260V4061306J2317J2271LXI60626",
  "25A66261616C6261616C62626369696965636mYuWaYmamamWWWWWWWWWXaefYWfeeH0YWYWWWWWWWWWWWWWWW",
  "WWWWWWWWWmWWW00XaXaWWeWWWWWWWXaWWXaWWWXWWeeWXY40mYgeWeWeWeWYqWWYqWaeiWZWWZWWW00/ytyt//",
  "j//////lytllytp//yl/ll/zxN000222000"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_next_random_decision : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128)]

@[expose] def hint_kissat_decide_core : armIsa.Hints := _decH #[
  "X4282815171F1G1908190909080L0809181L0417040918191303050M03190715061F350G17600130010000",
  "000001421310102642HGFF83B5D71960101542HGFF83B51950102442HGFF831940101020214O6V65656nwa",
  "mYWeeWYYre00mYYWWmWW40mWWeXXWWeWY20eaWWmWWWWeWWW00l//+dt/jzzm/l/xR00001200"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_decide : armIsa.Hints :=
  let h := _decH #[
  "XV282815171F1G1908190909080L0809181L0417040918191303050M03190715061F350G17090D03050405",
  "0803040309041303030309090909090219030E0309B0013001000000000000000014201000014213101026",
  "42HGFF83B5D71960101542HGFF83B51950102442HGFF8319401021Y0D13101003Y0D42XV90300022Y0D420",
  "2000102021GO6V656568606M6361616161616360636mWWWWWnwamYWeeWYYre00aWWWWWYWWWWWWWWWmYYWWm",
  "WW40YWWWWaXWoWWWWmWWeXXWWeWY20mWWWcYWWeWWeaWWmWWWWeWWW00X/v////tz+x///+dt/jzzm/l/xR000",
  "022000"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 32),
   (("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
