module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 1 .w64), (.slot 2 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_deactivate_variable : armIsa.Hints :=
  let h := _decH #[
  "YH400102131425161404071506050505081514191318030A080A1B071B071B0708020B0B022B0B23022818",
  "02232314181B060C0B0A2507082506050A2B0C010D191808000C0E20062F06100033030224025690000000",
  "164G809151C36806X800344G80519104400094G805191X63X05X88X24X4909YK00484G805191X63X05X88X",
  "2408YK00274G805191X63X05X8807YK002000000A54GZ05Z9DZ25Z81185211084GZ05Z9DZ25Z81ZOFZB9Z6",
  "B18821105H69636Z66XB6dWcyidWccWgWuWZWuWYraiYcWepWWeWnWbgmWaYbr10XWWWWWWWWWWXYWaYamWWWW",
  "WWWWWYWWWWWWWXXWmW00mXXWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmeW80ZWYiaZeYYWWWWWXWeWWWWaWYW",
  "WXWeWWWamWYWWYWW00d///+/zz/+++d/mwaZhyfl//z/+///mz/utX///++/l/F0000000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_deactivate_variable }
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 0)]

@[expose] def hint_kissat_assign_at_level : armIsa.Hints := _decH #[
  "X24401150C151B0C152B061H1B1I191F1D0J4516150605150726050527380828012101400000003B4G53V9",
  "X1F9184TI6870RBPH0Bj2002A4G53V9X1F9184TI6870RB0Aj200154G53V9X1F9105200402001Y8A3023203",
  "3334431112220282022332442114XG6B6F6B6XnmoeucYWesurgnqg40mYYWWWWWWW00YWWeXXWWWWaXWG0mWW",
  "WWaWWWoeWWWmW00/////x/llzz////tz+V0005000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_assign : armIsa.Hints := _decH #["15000030000000V0000000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_update_target_and_best_phases : armIsa.Hints :=
  let h := _decH #[
  "X22106110713151411180A0B0B180A0608060C200006180A180A060G060C2808061G0A9000000025G4C3I1",
  "NB4G0500016E5C3G4I1NB4G18601016E5C3G4I1NB4G0600027E5C3G4I1NB4GV807000200000013G4C3I11G",
  "301013G4C3I10300024G4C3I1XEG0400005J6L676O676meWWWmYXWWWYYreH0maXXYaYWmaaemWWW00eYWmnY",
  "XWeYYaeWWY40eWWWWWXWWWWmWW00X/dx++zxy/lxxtkl/xN0000000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : armIsa.Hints :=
  let h := _decH #[
  "YA3G0C1G1K1G1L0L0E0L1G0615141F1B1I1D1J1H111M0A780G0G0A29090C30000G286816080N18080E010M",
  "430A131O151P1Q141R0A5G01010A20000C3N0N3G6G160G0G2M0A3G081G0E1G0E90000000135S4TJL208302",
  "01DX0IUB5SQ4X6HJL4TCKX2DX4JSFO52Y0Z/////VU503N1MD0501EX0IUB5SQ4X6HJL4TCKX2DX4JSFO5XD32",
  "Y0Z/////VU40N1ME0400KXC0X0IUB5SQ4X6HJL4TCKXD3XGMXF1X2DXENX4JSFO5XJ8XKG2Y0Z/////VU0KiWW",
  "0003CZ5QZ3P5SYVOZ9RJL4TCKZ7VZ1X0YT3YTX13NM8C0301DZ5QZ3P5SYVOZ9RJL4TCKZ7VZ1X0YT3YTX1ZCM",
  "2N8D0200HZBNZ5QZ3P5SYVOZ9RJL4TCKZCMZH1ZD8Z7VZ1X0YT3YTX1ZGG0HYXW000335S4TaH003000504051",
  "062ZL6300317328X342812926233202200A96XM616I5186XB616I513666XWeeWbhiybmiXmgrgWWagsvmhWu",
  "ZWbgrgnXgH0YWXWWWWWWaXWWWWWYWWWWWWWeYWWWWWWWWW00aXWWmWWWWWYWmXWWWXWWWWWWWaXWWmWWWaWW40",
  "qWaeWnWWmWWWWWXeWemXYWXWWWWWWWe00X/tz/+kl////x+/z///yvy/////tz/+////tl/N0004A6AB5CDEFG",
  "H00"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack_without_updating_phases }
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_backtrack : armIsa.Hints :=
  let h := _decH #[
  "X53G0C1G061G071315141G180A0B0B180A0608060C200006180A180A0608060C200006180A1G9000000012",
  "4T510200026K4G34T51MGRB0600017I5G3K44T51MGRB18701017I5G3K44T51MGRB0700028I5G3K44T51MGR",
  "BX380800035K4G34T51MG18501015K4G34T51MG0500026K4G34T51MGXI806000302062YV2302022205N6L6",
  "76O676eWeaWWWeXWmWWXXgqeH0eYWmnYXWeYYaeWWWW00aXWeenWmaXXYaWWXY40aWWWWWWmWWWeWWW00X//pz",
  "/lkz+ltzzxtd/zxN00011600"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 128)]

@[expose] def hint_kissat_backtrack_after_conflict : armIsa.Hints :=
  let h := _decH #[
  "Y9390C18071806091G0E1315141G180A0B0B180A0608060C200006180A180A0608060C200006180A0G0713",
  "15141G180A0B0B180A0608060C200006180A180A0608060C200006180A0E1GH0000000124T510200036O4K",
  "34T51QGVB0600017M5K3O44T51QGVB18701017M5K3O44T51QGVB0700028M5K3O44T51QGVBX780800035O4K",
  "34T51QG18501015O4K34T51QG0500026O4K34T51QGXM806000234T51F90300017Y54Y134T51F9Y7GYCB070",
  "0018Y35Y13Y544T51F9Y7GYCB18801018Y35Y13Y544T51F9Y7GYCB0800029Y35Y13Y544T51F9Y7GYCBYK80",
  "900036Y54Y134T51F9Y7G18601016Y54Y134T51F9Y7G0600027Y54Y134T51F9Y7GZ3807000902062Z24301",
  "313L4210231342102313421023114210231XJ4210231A231202221BE6F6L676O676L6L676O676YWWXWmWWX",
  "WaYWWWabgmWXWmWWXWaYWWWabgnWmH0XXWeYWWWaXWeWWWWWWXWeYYaeaXWeenWWWWaa00mmaXXYaYWmaaemWW",
  "aWmaXXYaYWmaaemWWaYY40mWWWWWYWWWXWWWWWWmWWWWWYWWWXWWWWW00l/++ltzzxtv+/ttky//t+ltzzxtv+",
  "/ttky//nxxN00021600"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack_after_conflict }
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 128)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_deactivate_variable,
    hint_kissat_assign_at_level, hint_kissat_assign, hint_kissat_update_target_and_best_phases,
    hint_kissat_backtrack_without_updating_phases, hint_kissat_backtrack,
    hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
