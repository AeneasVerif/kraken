module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X25))), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : armIsa.Hints := _decH #[
  "XL2011121304551406070809090A0607140B280C25140B060728080C0607240445140607080C0C0A06071A",
  "2809151A0607280809060770019001004C360A28129B402004C360A2813CB6403056C360A281G6O82CB602",
  "04019001014C360A281296402056C360A281XP6Y1819601004X86G6X96F6iWmieWWXiWWXmXWueWWXiYL0XW",
  "WmWXXWXWWYaWYWWWXWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWWWaWWWmWWeWWWWaW00+l/b/++h+h/jv",
  "/yx/++h+h/lV00000"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : armIsa.Hints := _decH #[
  "Y63018045502321406070C140514050906072A0A04040D1505090C32141A090202390C32141A090202390C",
  "32141A090202320935141A02050506050D17320935141A0205050607B00000000370985129C30200351709",
  "839C6303073709851163010037098511630100370985116301025709851XB6XD50500015709851XB6XD505",
  "00015709851XB6XD50500014709851XB60400034709851ZG60400001U51YbvmWWahpmahpmahpmahmWWWWfW",
  "Yyu50XWWmWYaWXWWWXWWWXWWWXWWWmWmWYWWW00mWeWXYWWmWWWmWWWmWWWmWYgqeWXaWWG0umXWWXnmWXnmWX",
  "nmWXnWWWXWWWke00Z+kdl/zvyk//yk//yk//yk//vedaxyt/+V00000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : armIsa.Hints := _decH #[
  "E4918150E122525250E222525250E2000000015604651A88915501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV00000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : armIsa.Hints := _decH #[
  "XU4C0C131F1G1H1I121J2K650E2L0M0L0L210B0B380808010N07351A0105050707190O0A07090P0E070929",
  "49250507010711010101070J0J11010101070J0J5001600100AJIHH4660FGQKDFB39CL22JMA0201346VJXD",
  "B1130100DX6MJIHH4660FGQKDFB39CL2VJXDB11D0100GX6MJIHH46VJXDBXJ860X8LXLNFGQKDFB39CL211Gm",
  "0101020012ZS686XoyuWWWeWYuWkcZWljgr90XWYWWWWeXWXWWWWWWWaWWWW00mXWWWWbWrWqaWmWWWYWWWW00",
  "fupmWWWmceWWWWWWeXcaXWWWWW00ZZ+d+lz////r+n+nt+////x////V000042345"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_analyze : armIsa.Hints := _decH #[
  "X7581B1C151203390A0J380A0A310E182101200A200A1A00000129040E1E110E310122010E000000500100",
  "01136H246F5DCI3OJ106XG1107H246F5I3OJBBDC117O1007H246F5I3OJBBDC117O1074XU046F5DC1241100",
  "0iuWWWWuaiciXgXukgL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00ceWWWWiWaXaWWWmaW00d/n/+/t",
  "+x/j+//t+tz//V00000"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : armIsa.Hints := _decH #[
  "Z44Q16061R1C11151S1N186436040K060E2G0T3U0O0901070626313621101201050E182525250E0A05072V",
  "310O0A0701080E07283235172X007072X0063604072X0070631140505010747650600071600010E1521212",
  "10E1441003U260705321401010207110VB068Q4H5X1NNLSDR4VX00960400D5X1LSNNFCFX24H8Q6X3JX4HX5",
  "DRPX6BX73VX00D0307KX1VXCT5X1LSNNFCFX24H8Q6X3JX4HX5DRX2X0XBGPX6BX7Y66XI9XIX80KmW0000NX1",
  "VXCT5X1LSNNFCFX24H8Q6X3JX4HX5DRX2X0XBGPX6BX7Y66XI9XIX8X6KY81Y7215NmW0103JX2X0XCT8Q4H5X",
  "1NNLSFCFX26X3JX4HX5DRPX6BX7YO5XI9XIX8Y661VJXWW010E7aM94H8QaJVLSNNDR187010088Q4H5X1NNaM",
  "9aJVLSDR260802027b284HaJVaM9LSNNDR070000Ab28aM94H8Qb40b36aJVLSNNDR11A010234HaJVaM91630",
  "10174HaJVaM9b28LSNNDR2067020E0406102782318GA36933A32135734BN230CF221222273F42812C00428",
  "12C0L2215422B6X02272222B382281C22811XV6eWXkWiyuYWvsWWWlWWYyWuXuiWZWWjdcWWWccWWcjmWYmjd",
  "cWWyuWW/rgr50aWWaWWWWeWWWWmWWeWWeXWWWnWWWWWWWWWWWoYWWWWWWWWWWWWYYWWWWW00YWWYXWWmaWWXWe",
  "WYaWWaWqWWemXWWWWYmgmWfXWWWeWWWWWYbWXXXWWWW00dWaaeWWeoWWWbWWWkWeWyaWXWWaXoWWWYYWWYamWW",
  "WaXoWWaeWWWWWW00X/xx/xz/+/t//z/d/xtt/t+t//k/z////w/e//jz///l/////vn/zzz////V0007B2345D",
  "E6FGHI"]
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 48),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 0)]

@[expose] def hint_kissat_binary_clauses_backbone : armIsa.Hints := _decH #[
  "XO3604101S160A0A0A1A0A4K06060406001V0V0V00060600010104060D0V0V44340504080A08041G1Q0G04",
  "0111010D3115050N071A1A0A15079001T0010024H5N0200065MR4HCSPKLX010501016MR4HCSPKLX0X2V060",
  "0012CS4H2RT202005CS4HPKLX0XDV31TX1503058CS4HXTRPKLX0XDVXLX1Y0Q1T801018CS4HXTRPKLX0XDVX",
  "LX1Y0Q1T80100AXKTCS4HXTRPKLX0XDVXLX1Y0QY1G1NA010404031027P20H7020D7XT20D70XmWWXWWWWWXy",
  "WWWWWqWWYq10XWWWWaWeWWemWmeaYWWWWWWWWWWWW80mWXfYWWXWWeWeaYXYWWeWWeWgbeW40mWWWWWWWWWWWW",
  "mmWWWWWW00Z//+l/yjv//z//l/ltxzxy/l//l/Zrl/N0000B2345DE6FGHI"]
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 0),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 0),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
