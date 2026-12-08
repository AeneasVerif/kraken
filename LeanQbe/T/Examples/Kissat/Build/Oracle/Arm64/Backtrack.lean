module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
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
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 6 .w64), (.slot 5 .w64), (.slot 2 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 0 .w64)]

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
  "X24401150C151B0C152B061H1B191F1D1I0J4516150605150726050527380828012101400000003B4G53VF",
  "X1D9184T96870RBPH0Bj2002A4G53VFX1D9184T96870RB0Aj200154G53VFX1D9105200402001Y8A3023203",
  "3334431112220282022332442114XG6B6F6B6XnmoeucYWesurgnqg40mYYWWWWWWW00YWWeXXWWWWaXWG0mWW",
  "WWaWWWoiWWWmW00/////x/llzz////tz+V0005000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_assign : armIsa.Hints := _decH #["15000030000000V0000000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_update_target_and_best_phases : armIsa.Hints :=
  let h := _decH #[
  "X82106110710141B11180A0505180A0608060C0C230306080A180A180A060G060C0C2808060G0A1G0A5000",
  "000025I1GBC0N54G0500016I1GBC0N54GE4186010700000013I1GBC01G301007J6N63666Q63666XWXWWWWm",
  "aWaWWWYYreH0maWWWYaYWmWWWemWWW00eYeYYnYXWfWegaeWWY40XWWWWWWWaWWWWmWW00X/dvlxwzxy/b/lht",
  "kl/xN0000000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : armIsa.Hints := _decH #[
  "XP3G0C1K1L101M1F19131G151N1D1O1P1G1Q0Q0E0Q040A7G01010A0R0A2B0B0C3S0S0R0A012G6G160G081G",
  "0G0E0O0P0R0A0R0A5G08071G0E1G0E60000000155T4UX9QUDUV4OP8S50400L4UUDUVSNIFIX0GM5TCLQ5QX1",
  "X9QK9KX2XA4XAX3M3MX4E0EX5AK5OP8SRL0501SXCOXDPXFS4UUDUVSNIFIX0GM5TCLQ5QX1X9QK9KX2XA4XAX",
  "3M3MX4E0EX5AKXGRXK1XE8XJG0SbWWWW000745T4UZ1SX9Q04000135T4UZ1S03000604051062X623641C307",
  "31032833934A353XU237B342462B70G2702012822932A42352462B79V6H6F61606L51865666eYWXWWWegsv",
  "mWsXmWiWbgrgrgH0mXWWYWWWWWXWWmYWWWWWWWWW00XWeWmYXWWWWWWmWeXaWeWWWWWW40XeWimWYaWWaWZWWW",
  "WW00lz/l+/vypy///+l/lyt/j//////N0008B6CDEFGHI5JK00"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_backtrack : armIsa.Hints :=
  let h := _decH #[
  "XB3G0C1G061G0710141B1G180A0505180A0608060C0C230306080A180A180A0608060C0C230306080A180A",
  "1G50000000124U5102000264U51MGKBG0R506000174U51MGKBG0R5I4187010854U51MGKBG0185010302062",
  "Z92302022207N6N63666Q63666eWmWmWWWeYWYWWWXXgqeH0eYWWWXYXWeWWWaeWWWW00aXaXXenWmamabYaWW",
  "XY40mWWWWWWYWWWWeWWW00X//pytzzkz+lo/trxtd/zxN00011600"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 160)]

@[expose] def hint_kissat_backtrack_after_conflict : armIsa.Hints :=
  let h := _decH #[
  "YL390C18071806091G0E10141B1G180A0505180A0608060C0C230306080A180A180A0608060C0C23030608",
  "0A180A0G071315141G180A0B0B180A0608060C0C200006080A180A180A0608060C0C200006080A180A0E1G",
  "90000000124U5102000364U51QGOBK0V506000174U51QGOBK0V5M4187010854U51QGOBK0185010734U51F9",
  "03000174U51F9YDGYB4Y73YIB07000184U51F9YDGYB4Y73YIBY95188010864U51F9YDGYB4Y73186010B020",
  "62ZC430131AL42102A1342102A1542102A1042102A1342102A1042102A1XN42102A1A231202221FE6F6N63",
  "666Q63666L6N63666Q63666YWWYWYWWWXWeWeWWWabgmWYWYWWWXWeWeWWWabgnWmH0XXWeWWWWWaXWWWWWWWW",
  "WXWeWWWaeaXWWWWnWWWWaa00mmamabYaYWoWmqemWWaWmamabYaYWoWmqemWWaYY40YWWWWWWWeWWWXWWWWWWY",
  "WWWWWWWeWWWXWWWWW00l/++lo/trxtv+h++tky//t+lo/trxtv+h++tky//nxxN00021600"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack_after_conflict }
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 160)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_deactivate_variable,
    hint_kissat_assign_at_level, hint_kissat_assign, hint_kissat_update_target_and_best_phases,
    hint_kissat_backtrack_without_updating_phases, hint_kissat_backtrack,
    hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
