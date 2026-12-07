module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X25))), (.slot 4 .w64),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 6 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_deactivate_variable : armIsa.Hints :=
  let h := _decH #[
  "YH400102131425161404071506050505081514191318030A080A1B071B071B0708020B0B022B0B23022818",
  "022323151814060C040A2B070B2D060D0A2B0C050E191808010C0F21062G06130330000224025690000000",
  "164H809151C36806X800344H80519104400094H805191X63X05X88X24X4909YK00484H805191X63X05X88X",
  "2408YK00274H805191X63X05X8807YK002000000A54HZ0DZ9EZ2DZ85185211084HZ0DZ9EZ2DZ85ZOGZB9Z6",
  "B18821105H69636Z66XB6dWcyidWccWgWuWZWuWYraiYcWepWWeWnWbgmWaYbr10XWWWWWWWWWWXYWaYamWWWW",
  "WWWWWYWWWWWWWXXWmW00mXXWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmWW80ZWYiaZeYYWWWWWXWeWWWWaWYW",
  "WXWeWWWamWWWWYWW00d///+/zz/+++d/mwaZhyfl//z/+///mz/utX///++/l/F0000000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_deactivate_variable }
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 0)]

@[expose] def hint_kissat_assign_at_level : armIsa.Hints := _decH #[
  "X24401150C151B0C152B061I1B191G1E1D0J4516150605150726050527380828012101400000003B4H53VG",
  "X1E9184T96870RBPI0Bj2002A4H53VGX1E9184T96870RB0Aj200154H53VGX1E9105200402001Y8A3023203",
  "3334431112220282022332442114XG6B6F6B6XnmoeucYWesurgnqg40mYYWWWWWWW00YWWeXXWWWWaXWG0mWW",
  "WWWWWWYeWWWmW00/////x/llzz////tz+V0005000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_assign : armIsa.Hints := _decH #[
  "X3550401130C131B0C132B061I1B191G1E1D0J4316130603130726030327380828012101400000003B4H50",
  "X1GX3EB1A4V96895TBRI0Bj2002A4H50X1GX3EB1A4V96895TB0Aj200154H50X1GX3EB105200402051YBA30",
  "232533334431112220282522332442114XJ6B6F6B6iiaocXmmYbsbgqjYn30aWmmWWWWWWW00mWYWeeWWWXWe",
  "a00aWWWWWWWWWoWWWaWW00d////+/xx/ll///z/ltV0005000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_update_target_and_best_phases : armIsa.Hints :=
  let h := _decH #[
  "Y2210611071B131510110A0909110A060C061808040634063406380611080C0A18080806010A110A110A06",
  "0C06110108063806380631061H010C0A110101060H0A1H0AF000000025G5CBI0N94H0500016I0N94HE3CBG",
  "511601006E3CBI0N94HG511601038E3CBI0N94HG5U1X080800018E3CBI0N94HG5U1X080800018E3CBI0N94",
  "HG5U1X080800017E3CBI0N94HG5U107000600000013I0G5CB1H301003G5CBI01H301035G5CBI0Y7HY91050",
  "0015G5CBI0Y7HY910500015G5CBI0Y7HY910500014G5CBI0Y7H040000DJ6I6X2606863666L6X2606863666",
  "XWWWWeimvXoWWWWmaWWWXXoZaceWWWYYreH0maWYWYWaWeWmWYaYWmWeWeWmXWYWWemWWW00eYeXeXWYWaWeXf",
  "YXWfWbWaWeWmXWbaeWWY40XWaWWWWWWXWWWWWWaWmWWWWWWaWWWmWW00X/dvlydz/x/t/lybxy/b/m/t/l+/z/",
  "mtkl/xN0000000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : armIsa.Hints := _decH #[
  "XO3H0C1K1L1M1N1G1B131H151O111P1Q3E0E0F0E040A7801010A0R0A2H0H0C3S0S0R0A01286H160H0T1H0H",
  "0F0P0Q0R0A0R0A5H0T071H0F1H0F6000000016595U4VX9EX9X0U14PQTS60400L4VUX1SOIGIX2GN595UCLQ5",
  "QX3X9EX9X0KBKX4XA4XAX5M3MX6EMAK5PQTSRL0501SXCPXDQXFS4VUX1SOIGIX2GN595UCLQ5QX3X9EX9X0KB",
  "KX4XA4XAX5M3MX6EMAKXGRXK1XETXJ80SbWWWW00076595U4VZ1SX9EX9X00600014595U4VZ1S04000A06341",
  "061072D2353123381230032319E23640232A02371Y442642460E2352642912462832A22008XH6F61606L51",
  "865666eYWXWWWegsvmWsXmWiWdgrgrgH0mXWaYWWWWWXWWmYWWWWWWWWW00XWeWmYXWWWWWWmWeXaWeWWWWWW4",
  "0XWWemWYaWWaWZWWWWW00lz/l+/vypy///+l/lyt/j//////N0008BB7CDEFGHIJK00"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 0)]

@[expose] def hint_kissat_backtrack : armIsa.Hints :=
  let h := _decH #[
  "Y5380C1806180719151413180A0G0G180A060C0610000B063B063B06300618000C0A10000006080A180A18",
  "0A060C061000050635063506300618000C0A10000006080A180A18F0000000124H510200026K4G94H51M3R",
  "G06000174H51M3RGI5G9K418701007I5G94H51M3RGK418701039I5G94H51M3RGK4X28X400900019I5G94H5",
  "1M3RGK4X28X400900019I5G94H51M3RGK4X28X400900018I5G94H51M3RGK4X2808000754H51M3K4G918501",
  "005K4G94H51M318501037K4G94H51M3YB8YD00700017K4G94H51M3YB8YD00700017K4G94H51M3YB8YD0070",
  "0016K4G94H51M3YB8060002bQ431L30204220211DN6I6X2606863666L6X2606863666eWmWWWaceimvWWWWe",
  "YWWWWmvXoZaWWWXXgqeH0eYWXWXWYWaWeWXYXWeWaWaWeWmXWWaeWWWW00aXaWqWmXWYWaWqnWmamYmYWaWeWm",
  "YoaWWXY40mYWWWWWWWmWWWWWYWeWWWWWWYWWWeWWW00X//pyt+Z+/z/x/t+Yz+lo/ulx/t/l+/uhtd/zxN0002",
  "000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 160)]

@[expose] def hint_kissat_backtrack_after_conflict : armIsa.Hints :=
  let h := _decH #[
  "a5310C1H071H06011H0F191514131H0A0H0H110A060C10000B063B063B06300618000C0A10000006080A18",
  "0A110A060C1000050635063506300618000C0A10000006080A180A0H07191514131H0A0H0H180A060C1000",
  "0B063B063B06300618000C0A10000006080A180A180A060C1000050635063506300618000C0A1000000608",
  "0A180A0F1HT0000000124R5G0200036O4K94R5GQ3VH0600017Q34R5GVHM5K9O418701007M5K9Q34R5GVHO4",
  "18701029M5K9Q34R5GVHO4X58X700900019M5K9Q34R5GVHO4X58X700900019M5K9Q34R5GVHO4X58X700900",
  "018M5K9Q34R5GVHO4X5808000754R5GQ3O4K918501005O4K94R5GQ318501027O4K94R5GQ3YD8YF00700017",
  "O4K94R5GQ3YD8YF00700017O4K94R5GQ3YD8YF00700016O4K94R5GQ3YD806000634R5GF10300017ZN4ZJ94",
  "R5GF1ZP3ZUH0700018ZP34R5GF1ZUHZL5ZJ9ZN418801008ZL5ZJ9ZP34R5GF1ZUHZN41880102AZL5ZJ9ZP34",
  "R5GF1ZUHZN4a48a600A0001AZL5ZJ9ZP34R5GF1ZUHZN4a48a600A0001AZL5ZJ9ZP34R5GF1ZUHZN4a48a600",
  "A00019ZL5ZJ9ZP34R5GF1ZUHZN4a4809000764R5GF1ZP3ZN4ZJ918601006ZN4ZJ94R5GF1ZP318601028ZN4",
  "ZJ94R5GF1ZP3bC8bE00800018ZN4ZJ94R5GF1ZP3bC8bE00800018ZN4ZJ94R5GF1ZP3bC8bE00800017ZN4ZJ",
  "94R5GF1ZP3bC8070009040310B2bM4303311L4230211342302112423021104230211a94230211A23120222",
  "1RE6F6F6X2606863666I6X2606863666L6F6X2606863666I6X2606863666mWWmWWWaceimvWWWYWmWWWacei",
  "mvWWWYYreWXWWWWeimvXoWWWaXWWWWeimvXoWWWabgnWmH0eeYWXWXWYWaWeWWWeYWXWXWYWaWeWWWWWWWmaWY",
  "WYWaWeWmWnWmaWYWYWaWeWmWnWWWWaa00aaXaWqWmXWYWaXaeaXaWqWmXWYWaXaeWWYWeYeXeXWYWaWeYemeYe",
  "XeXWYWaWeYemWWaYY40mYWWWWWWWmWWWWWmYWWWWWWWmWWmWWWWWXWaWWWWWWXWWWWWXWaWWWWWWXWWXWWWWW0",
  "0Z//tpyt+Z+/z/x/tytlpyt+Z+/z/x/tytkl/x/dvlydz/x/t/lvk/dvlydz/x/t/lvky//nxxN00021B00"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_backtrack_after_conflict }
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
