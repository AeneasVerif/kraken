module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.le)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "O4031010130000213000425160701070228211601070705042001500103369M3N0275302004Q51052C5105",
  "2hWWsXXuT0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V00000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_extended : armIsa.Hints :=
  let h := _decH #[
  "b2350615061506150A15061506050615190412060506361212150615060506151704120605065B1C1D0D85",
  "061E0E013F120G192505082H47070805082H05080105050F050506050E0I0J470705050G050K061A080409",
  "0104090901041A0811031900003L0L00060K0G55050A080M0G0M0M0N023N020L050G0A08050A08020K0G5L",
  "000A081A082O01050O07042039090704160O082906190827061805050O0O0O1O0504M00150010024P5F020",
  "00334P5FHA153010134P5FHA03000234P5FHA03000524P5F02000424P5F02000224P5F02000544PY3BY8DY",
  "5C1O401015Y3BY8DY5C4PYJO0500028Y3BY8DY5C4PYJOYQFYLEYM108b000074PYJOYQFY3BY8DY5CYLE0740",
  "009Y3BY8DY5C4PYJOYQFYLEYM1YV9159b011794PYJOYQFZVIa0JZUEY3BY8DY5C1A9S11014P010001B4PYJO",
  "YQFZVIa0JZUEY3BY8DY5Ca1Aa570BXmS003E4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Aa67a57aBKaA50EYmS000E",
  "4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Aa67a57aBKaA50EYmS008J4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Ab70aV9a",
  "S1a67b5LaT3a57aBKaA50JYmmS00B4Y3BY8DY5C4P1O401135Y3BY8DY5C4PcQ519501006Y3BY8DY5C4PcQ5c",
  "P11760101040010232eR6ZV51uWiWmkuWWWWWZsWWWWWXuWWWZsWZnaWWWWWWWXuWWWWZWXuiZeYyWd/beYebW",
  "WWYmWnWWXeWWWqWafYa10aWWaYWXWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWXWYeWWWWWXWWWW",
  "WWWWWWYaWWWWaWXWWWW80YWWYXXWnaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWmmXaWWmWWWWWWW",
  "aqeaYafXWWXbYXWnWem40YWeWaWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmuWWmWWWWuWXWWimWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWW00/x/vxyz+zmkv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl++/zt/+////////s",
  "dltxtjz//znxz+z/k/N0000A24056789AB"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_enter_dense_mode_extended }
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "54202021202300150010014A01000224A7P02000202043420230XYWWW50XW00bWr0000l/r+nV0000224"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints := _decH #[
  "aH2A13030A0Q1M2R191S1P2707073L0L0LD83901160Q2T0U0T0709081V0X03016040007080K69090807081",
  "10H0207080N0G07080X0070700082202082702080707090G09010G0911060X0000K0N0T010V49160906090",
  "90226090949090909290727070808080837070Q2H0X100000K0G0K0N0G0K1N060F0T0X20U0V0N0X04K160K",
  "060K0K0226090949090909290927070808080858B0015001020000000745AAX1LDM93MPKS1770100745AAX",
  "1LDM93MPKS1770107BXRU45AAX1LDM93MPKSYA0Y1VY2X00BXW00009XST45XRUAAX1LDM93MPKS2NX290230E",
  "XRU45AAX1LDM93MPKSYA0Y1VY2X0XSTY60YDK3NX27EbW037GGXRU45AAX1LDM93MPKSZ9X2a0Na1TZJ7a21ZV",
  "KZU0ZTX00Ge0002FXRU45AAX1LDM93MPKSZ9X2a0Na1TZJ7a21ZVKZU00Fe000BHXK145AAX1LDM93MPKSbC7c",
  "1Uc2VbK0c3Nc0X2bVTbUFXJ90HYWe0002FXK145AAX1LDM93MPKSbC7c1Uc2VbK0c3Nc0X2bVT0Fe000102041",
  "2bU6ZE6reWWWccWrmiWWbsWWmWWuWYqWWWZZWgucWWYxWWeWWXmWWWWWWXWXuWbvWcYid//Znrfq20XWWXYaeW",
  "WWWWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWeWaWWWWWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYYab",
  "YWWWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWWWWWYX00YWWWWWWWWoWWWWmWWWWWWWXWWWWWWWWfWWW",
  "WeWWWWmWWWWWWueWvWYWaWWWfnWWW00Z+//+zxt////++/tl//xxtnu///kzx/////llxt//zzx+tzZt/ypodv",
  "l+jl/Z+t/l/////xzV00003240"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "B2A35070405020702022705200150010024P6A020001020230uWWT0mXWm00me00eWW00d/uxlV0000224"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 32)]

@[expose] def hint_kissat_dense_propagate_unit : armIsa.Hints := _decH #[
  "Z035051P0E0Q2X31O1A1F073509093J0J0J18370D160Q210D250M16300K0667210H020908030G09080M050",
  "50005082202080M050500051817250X1021828250101300000183507160Q25012L0M16331K0608253H0G08",
  "493H0708080M050503050818C0015001026APLFJA4IHOBE06000074IHOBEX2JAPLFJA197010074IHOBEX2J",
  "APLFJA1970104BXGD4IHOBEX2JAPLFJAXQ0XJ5XKM0BXe0000B4IXGDHOBEX2JAPLFJAXQ0XJ5XKM23LBXe023",
  "0CXGD4IHOBEX2JAPLFJAXQ0XJ5XKMXRK33L9CXe037H00000005ZN0APLFJA4I11501005ZN0APLFJA4I11501",
  "049a51ZN0APLFJA4IaF3a8La9M09g0000Aa51ZN0APLFJA4IaF3a8La9MaHK17Ag0111040810530dkWXxWbvc",
  "iaueyiXWWZWmWWWWWWWWWXtWkfpXcYdZoqu90maWWmWWYWWaWWWWWWWWWmamWWYeWaWmWYWeWWWWWWWWWWWWWW",
  "00eYWWgeWXgWYmYWXeWmWWeYXeWXWWYqeWXaaqWYWmWgWaWWWXY00eWWXcWWfWWuaaWeYieWWWXWWWmWWXWWWW",
  "WpWcXXWYWpYmWW00X/lx//fl/zh/w/x/zl+///lxyl/z//wdl/ypod/x+//h/t///zxV0000824056789"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints := _decH #[
  "D2F1935040502270A150Q050502300150010024P6F192010024PB9020001020230ZWXL0XWem00ae00XWW00",
  "Xk//tlV00003240"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_watch_large_clauses : armIsa.Hints :=
  let h := _decH #[
  "cD2J1P1F87040505033L0D000D09042K31010904160B082106110829061809090B0B0B1B120G090L090Q21",
  "27020H07330307370707031K6920020H0939090939090909140M0307081637073N373X13729020H0733030",
  "737070703793R20020H0939090939090909140M0307081639313E3O090E05050G050K06140701040707010",
  "420031107073L0L07060K0G55050M0G0M0M0N023N020L050G05020K0G5L072E0O05050G050306140709040",
  "707090421001907073K0K0706030G55050L0G0L0L0M023M020K050G0502030G5K074GT000000004AF8P6J4",
  "I1A40101AAF8PM56JIARL4ISDJ7N31BAr0113AAF8PM56JIARL4ISDJ7N311Ar0100BAF8PM56JIAJ7RLN3T04",
  "ISD19BXc01046Y2BAF8P6J4IIA060003AAF8PYC1M56JIARL4ISDY2B13Ag4102B4IY2B6JIASDM5Z1K8PRLAF",
  "YC11MBXeG110BAF8PZ1KYC1M56JIARL4ISDY2B3M37Bq8350EAF8PZ1KYC1M56JIARL4ISDY2BZ47Z33Z2M19E",
  "gq8103A4IY2B6JIASDM5Z1K8PRLAF0AeG00194IY2B6JIASDAF8PM5Z1K179G110B4IY2B6JIASDM5Z1K8PaCN",
  "RLAF0BmG002B4IY2B6JIASDM5Z1K8PaCNRLAF13BmG102B4IY2B6JIASDM5Z1K8PaCNRLAF37M3BmG330F4IY2",
  "B6JIASDM5Z1K8PaCNRLAFbD7bF3bEMbJ90FwmG002E4IY2B6JIASDM5Z1K8PaCNRLAFbD7bF3bEM19EgmG1038",
  "4IY2B6JIASDAF8PM508G00114I01000094IY2B6JIASDd2OAF8PcUE09fG00014I010001A4IY2B6JIASDd2OA",
  "F8PcUEd390AvG002D4IY2B6JIASDd2OAF8PcUEd4Ed39d9Kd850DXfG000D4IY2B6JIASDd2OAF8PcUEd4Ed39",
  "d9Kd850DXfG006I4IY2B6JIASDd2OAF8PcUEe17dP1dM0d4EdVLdN3d39d9Kd850IXefG0089Y2BAF8P6J4IIA",
  "d2Of7ESD09k0002CY2BAF8P6J4IIAf8OSDf7Ed2OfD3fC50Cy0000CY2BAF8P6J4IIAf8OSDf7Ed2OfD3fC50C",
  "y0006HY2BAF8P6J4IIAg57fT9fQ1f8Og3KSDfR0f7Ed2OfD3fC50HxW0001020533Y551eE6ZM6aoWXxWWWWdW",
  "WWdiWdYeWWWWWWaWZsWWWWkWWWkuWkamWWWWWWyydkWWWkZmcZnuXukWxmzuyZmWWZmyXtWZmyXsWWeWWcWZWa",
  "ZsWkWd+L0eWWemeXWeaWWXWWWWqWXYWWWmWWnWmYWmeWWYWWWXeWYaWWWWWWnWWWWWWWaWWWWWWWWYWWaeWWWW",
  "WWWWWWWWmfWWXWmWeWWWWWYWW00XWWWWWaeaWmaYWWWoWWWYWmmemWWWWemeXWeaWWXaWWWaXXWnWWWWWemWWW",
  "YmaWWWWWgWXWWWWYaWWWWqWWWWWqWeamWWmeeafWWmWXWW00vYWWWZWnWZaepYWWWWWWeWWXoaWWWcXYWcenca",
  "WWWWWWmiiZcWWYdXuYWmueydWfmauaXmWWnukWpWnukWocWWWmYWXWWfoWceWW00z/////plt+/tv//+f///x+",
  "+/k/////c/lz/lp//yp///tzz+z/////kf///u/t/////Z/z////xol//+d////+d/ds/+k/dltiZsl/z//V00",
  "00924056789A"]
  { h with crossData := CrossOracleS19.cd_arm_kissat_watch_large_clauses }
@[expose] def ext_kissat_watch_large_clauses : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_extended, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_watch_large_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
