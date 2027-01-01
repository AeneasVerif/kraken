module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 1 .w64),
  (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.ge)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_lucky_order : armIsa.Hints :=
  let h := _decH #[
  "aD20111213141506170809070A09090B070B160B0C070D0D080E08080D080F271D0G1H1I173J080K370D1D",
  "0K170L0D0E0G0K3E0I0H0A070K2D1A170K2D1A0I0I0B07070F0B277D0B0K3D0K0E063H0H0K2D0D0K07070K",
  "271B3D0D0K2D1J0K2K060B0E277D0B0K3D0K4D0D0K240A0K271E0K160D0A0K271B4E0A0K2D071D0K060B0C",
  "0C3E0414141D0E0B0K073D0D0KV0010001006G581A2E460C31960100260A2020005781C3A2G5E460T91J70",
  "1007G581T9A2E460C31J701057G581T9A2E460C30700028G581T9A2E4XAF60C31J801035Y7L60C3A2T9050",
  "000B81C3YAGA2Y9MY8NG5E460Y7LT92J7B0201B81C3YAGA2Y9MY8NG5E460Y7LT92J7B0201CYCJY9MY8NG58",
  "1E460C3YAGY7LA2T917C0106FC381A2Z7FY9MY8NG5E460Y7LZ3IT9YAGZ2IYFE0FeW0000FZ2IYFE81C3A2Z7",
  "FY9MY8NG5E460Y7LZ3IT9YAG1DF1102GZ2IYFE81C3YAGA2Z7FY9MY8NG5E460Y7LZ3IT92Y0d/////z/////V",
  "J1DG1103CC381A2Z7FY9MY8NG5E460T9YAGY7L0C0000EC381ZREA2Z7FY9MY8NG5E460Y7LZ3IT9YAG1DE010",
  "1FC381ZREA2Z7FY9MY8NG5E460Y7LZ3IT9YAGZTD0F0002CC381A2Z7FY9MY8NG5E460T9YAGY7L1JC0101CC3",
  "81A2Z7FY9MY8NG5E460T9YAGY7L17C0112DC381A2Z7FY9MY8NG5E460T9YAGY7LaGJ1DD01135A2C360T9Y7L",
  "0500005Y7L60C3A2T91D501026Y7L60C3b1EA2T91D601033A260C317301005A2C360T92Y01L2E7502016A2",
  "C360T9bKE2Y01L17601043A260C327D302013A260C317301034A260C3cHD1740103260A21D20100560A22Y",
  "0XWWWWWW8L2Y0uWWWWW6J2Y0mWWWWW412D75020402001ZC4302313X9220012221XHL63646D616365656261",
  "6E696067636561626B6B636160696F6A646D626X06E626F6A6R616H6G61616I61626262606663616uWYfYW",
  "WWWiWuXmWWXmXmiWcWYrgoWWWXmiWuWWcXmWcWYrgoWWWXiWhWXWWWpWXggomWWWWWWWWXXgL0mWeWWWXanWXa",
  "XWanYWYeaWYWbWWWWanYWaWmYYeWmWYWbWWWWgmWWXWWeWWWeWYmWWWWWaeaoWeeeeW00eWbWWWaoemWoWmYen",
  "WXaYWXWYmWWWYenWYWeXWaWeXXWYmWWWWeaYWmmamYWaWXeWWWWaoaYfYaaaaW00eWmWYWWWWaWeWmWWWmWmaW",
  "YWWWWYWWWWmaWeWWYWmWYWWWWYWWWXaWfWfWWWWWWWWWWYXWWWXXYWWW00dd/m///ofkl+x+/xky/ztx/y/ul/",
  "//vky/x/lz/p/lzy/ul////dnx+k/slxlmtyd////ovpvbvnpnt/V0002000"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_lucky_order }
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : armIsa.Hints :=
  let h := _decH #[
  "XQ4O2P1Q1R171S0T461E0E2E0E0K22160U00000A0E0A0E0U000U0E02000K102400121A0A070B1A061A0A17",
  "000A00000E0D0K1D220D1U0E1A0A0V0K70010001000000000000000000000000000000B4X0HNFR5MBPDQ8O",
  "JS6X1KT9X21VB0101C4X0HNFR5MBPDQ8OJS6X1KT9X2QV0C0006040420511231002061H2300T4220201XV22",
  "00DD686G676564646X1646264646Q6YcmWWYWWWWWnqWWWWsXmdor90mWWWWWWWWWWWWWeWWWWWaYWmWWWW00e",
  "WWXeWWaXWWYoobWWXWXYXWeWeWW00oWqWWW00Z/d//yl//nz//uuxn//ylzxz/l/l//V0002B57869AB4CDE00"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_lucky_scan }
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 32),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_analyze", [i64], [i64]), 1248),
   (("kissat_backtrack", [i64, i64], []), 160)]

@[expose] def hint_kissat_lucky_polar : armIsa.Hints :=
  let h := _decH #[
  "aB2U04131X2151V121E0O063D0D070C1D0G1D0D070C160X00K2D06170K2D061K0X00X00X01X007081F0D1I",
  "1A1A0B0I07080F67070K2X30X41A0G0H070H2D0K290G09010H012B0C3657160507070A0E0E3707071E1E0E",
  "0G080G080E0K3D16070K0G0G0K070K1G0F0G160G0D072K153707071E1E0E0G080G080E0K3F16070K0G0G0K",
  "070K1G0I0G1A0G0I072K2H0K200700K00100010076U40FV9374H2BX229170200A6U40FV9374H2BX2KOJED5",
  "391JAa0301DKOM9N16U40FV9374H2BX2JED5OJ0D1002DM9N16U40FV9374H2BX2KOJED5OJ1X0Dm0113DM9N1",
  "6U40FV9374H2BX2KOJED5OJ17Dm0100DM9N1JED5OJ6U9374KO40FVBX2H217De0104C6U40FV9374H2BX2XQX",
  "0KOJED5OJ291Ce0205E6U40FV9374H2BX2XQX0KOJED5OJN1M92GHEe0200GM9N16U40FV9374H2BX2XQX0KOJ",
  "ED5OJYAFY1I3GHDGXXW0340HM9N16U40FV9374H2BX2XQX0KOJED5OJYAFY1IYDD2GHHZXW020602DI0020076",
  "U40FV9374H2BX23DIH70301A6UZKHZJI40FV9374H2ZIDBX20A000286U40FV9374H2BX2ZKH2DI80202A6U40",
  "FV9374H2BX2ZKHZJIZQ51DA0102B6UZKHZJI40FVZQ593aFE74H2BX217B0102B6U40FV9374H2BX2ZKHZJIZQ",
  "5aFE2D7B0208AbAD6UZKH93bRE74H240FVBX217A0102AbAD6U40FV9374H2BX2ZKHbRE2I7A0200SR63646H6",
  "B516646F636O6X4696367636C64636C6B6367636C64636C676XYWWWsWWWgdWWaeWWYuWWXeyWXiWaWWWWXWu",
  "dWWYbaWWWuWiWmfWWWgr90maWWeWmWYaeWWWmWXWYWWenWWWeaWaWeWXWWeYWYYemXWWaYWXWWWWXWWW00eYWW",
  "amfWXYaWWWeWWoXaWaemWWaYWWebWWmWbXWXXaeWmWYXXWnaWeWYWW00XWWaWoWXWYcWWaWWmYeWaWeuWXaWWW",
  "WWWXWWZWuYaaWYWeWaWnXWWWWW00Z/dxxlodb/zvt///lj+eyt/tc///tx//ln/+lZnz/yztl+lvxyz+zmfd/x",
  "//V000055786900"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_lucky_polar }
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : armIsa.Hints :=
  let h := _decH #[
  "XD2006100610170C1A0A461A2A2A1O1X21U1S1T500630160700000A000A00070007000E0D0K1D220D1E1A0",
  "A0V000CB001000100000000000000000000000000000114X001000114X001000414X0101010114X0101010",
  "264X0X9TX7SX1OX3X2X5U1V6010174X0X9TX7SX1OX3X2X5UXHV070001020516YI676564646N6aWWWWWajWW",
  "WWbmdwrWWWWYemWgWH0eWWWWWWWWXWmWWWWWWefWWaYWa00aWWXeWWeWemeWmWWWaaamWYnWY40amWWWWWWWWW",
  "WWWW00//n//yl//Z/k/l+///ltts//uz/xN0000757869AB00"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_lucky }
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_lucky_polar", [i64], [i64]), 48),
   (("kissat_lucky_scan", [i64, .bool, .bool], [i64]), 1360),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_lucky_order, hint_kissat_lucky_scan,
    hint_kissat_lucky_polar, hint_kissat_lucky]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_analyze", [i64], [i64]), 1248),
   (("kissat_backtrack", [i64, i64], []), 160)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
