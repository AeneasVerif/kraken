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
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_next_decision_variable : armIsa.Hints :=
  let h := _decH #[
  "YA20111213041513064714070707081919093303090606130647140707070819190933030906061A13040B",
  "03030C39140909090813040B03030C0403140B03080B39140306090909080306B00130010000000003A260",
  "8103000154D6081A2F505000054D6081A2F52395020174D6081A2K9F5J307000454D6081A2F52395020174",
  "D6081A2XF9F5XE30700045A26081Y7A4D13501035A26081Y7A4D0500053A260811330101020018Q6H6L6H6",
  "V6XC65636hWWXWWWWWYuWWqWZaoWYuaWZaoWYubYL0eWeWWWWaWfWWeWXaWoWWWWeWWoWWWWeWWW00amamXegY",
  "aameaWmoWfWWWeaWmfWWWeaWme00YWXWWWWWWWXWeWWWWXWWXWWWWXWWXWWWW00lo/o/zlhxmo/lt+Yh/b///l",
  "t+/b///lt+/lV000052340500"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_next_decision_variable }
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision_level : armIsa.Hints := _decH #[
  "YV3108130413041315051707070508150E1909150505091506150519090905090907070B0505250E070B03",
  "030F0F05030B051E05190E070B03030F0F09030B0F131715050303091313031G1F07070E07141909090903",
  "29140506090909080506600130010000000032714202000337142XNH153010237142Y7I1F301025ZB7Z5GZ",
  "7F7142155010602021B2306F2260V4061306J2317J2271LXI6062625A66261616C6261616C626263696969",
  "65636YuWaYmamamWWWWWWWWWXaefYWfeeH0YWYWWWWWWWWWWWWWWWWWWWWWWWWmWWW00XaXaWWeWWWWWWWXaWW",
  "XaWWWXWWeeWXY40mWgeWeWeWeWYmWWYmWaeiWZWWZWWW00/ytyt//j//////lytllytp//yl/ll/zxN0002223",
  "00"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_next_random_decision : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64)]

@[expose] def hint_kissat_decide_core : armIsa.Hints := _decH #[
  "Y4282815171F1G1908190909080J0809181J0417040918191303050K031905170657250F09170B070G0B17",
  "2G040L1G1J1M1N1O0P4714170407170824070728350525092303A00130010000000001421310102642HGFF",
  "83B5D71960101542HGFF83B51950102442HGFF8319401020000003A42XF3YJMYLNY09XVFYHJXU5YFGYDL0A",
  "b2002942XF3YJMYLNY09XVFYHJXU5YFG09b2001542XF3YJMYLNY0905200302021aE8301328339316482102",
  "822932616O6V6XT6B6F6B6XnmoeucYWesurgZeXWv+amYWeeWYYre00mYYWWWWWWWWWWWWWmYYWWmWW40YWWeX",
  "XWWWWeYaWWWmWWeXXWWeWY20mWWWWWWWWYeWWXWWWeaWWmWWWWeWWW00l/////x/llzz////lxt//+dt/jzzm/",
  "l/xR00041200"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_decide : armIsa.Hints :=
  let h := _decH #[
  "YV282815171F1G1908190909080J0809181J0417040918191303050K031905170657250F09170B070G0B17",
  "2G040L1G1J1M1N1O0P47141704071708240707283505250923030503090704070809040905041909090905",
  "050505050215090E0905E001300100000000000000001420100001421310102642HGFF83B5D71960101542",
  "HGFF83B51950102442HGFF831940105A42XF3YJMYLNY09XVFYHJXU5YFGYDL0Ab2002942XF3YJMYLNY09XVF",
  "YHJXU5YFG09b2001542XF3YJMYLNY090520011ZT319101003ZT342ZS50300022ZT34202000502021aE8301",
  "32833931648210282293261X1230102210IO6V6XT6B6F6B67606M6361616161616360636eWWWWWXnmoeucY",
  "WesurgZeXWv+amYWeeWYYre00YWWWWWXWWWWWWWWWWWmYYWWWWWWWWWWWWWmYYWWmWW40XWWWWYWmfWWWWWWYW",
  "WeXXWWWWeYaWWWmWWeXXWWeWY20eWWWYXWWaWWWmWWWWWWWWYeWWXWWWeaWWmWWWWeWWW00/y////x+/j/////",
  "/x/llzz////lxt//+dt/jzzm/l/xR00041200"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_decide }
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_pop_heap", [i64], [i64]), 32),
   (("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
