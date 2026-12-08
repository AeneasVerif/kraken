module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS23

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 5 .w64), (.slot 1 .w64), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.ge)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_lucky_order : armIsa.Hints :=
  let h := _decH #[
  "b120111213141506170809070A09090B070B160B0C070D0D080E08080D080F271D0G1H1I173E080J370D1D",
  "0J170F0K0L0G0J3I0E0H0A070J2E1A170J2M1A0E0E0B070J070H0B0J277D0B0J3D0J0I0637070J0D0J2D0D",
  "0J0J07070J0B0J270B0J3E0E0J271D0J0J060B0E277D0B0J3D0J4E0E0J070J2G0A070J0J070J2D070J1607",
  "0A0B0J0B2D0B4E0A070J0J070J270D070J060B0C0C3E0313131D0E0B0J073D0D0JP0010001006G581A2E46",
  "0C31960100260A2020005781C360G5E4T9A21E701007G581T9A2E460C31E701057G581T9A2E460C3070002",
  "8G581T9A2E4XAF60C31E801035Y7F60C3A2T9050000B81C3YAGY9LY8K60G5E4T9A2Y7F2D7B0202CYCDY9LY",
  "8K60G581E4C3YAGY7FT9A217C0108FZ8HY9LY8K60G581E4T9A2C3Y7FZ3EYAGZ2EYFI0FeW0000FZ2EYFI81C",
  "3Z8HY9LY8K60G5E4T9A2Y7FZ3EYAG1DF1102GZ2EYFI81C3YAGZ8HY9LY8K60G5E4T9A2Y7FZ3E2Y0d/////z/",
  "////VM1DG1103CC381A2Z8HYAGY9LY8K60G5E4Y7FT90C0000EZ8HY9LY8K60G581E4T9A2C3Y7FZ3EZTIYAG1",
  "DE0104CC381A2Z8HY9LY8K60G5E4T9YAGY7F1DC0107DC381A2Z8HY9LY8K60G5E4T9YAGY7FaND17D0113560",
  "A2C3T9Y7F0500005Y7F60C3A2T91D501026Y7F60C3b6EA2T91D60103360A2C31D30100560A2C3T92Y01K27",
  "D50208360A2C32D73020B260A21D20100560A22Y0XWWWWWW8K2Y0uWWWWW6M2Y0mWWWWW412D75020102001X",
  "NL63646D6163656562616E696067636561626B6B6364606C6F6A646A66616XC6D626F6A6D696668606N696",
  "66661606I61626262606663616cWWoemWWWcWWXmcWWWWcWWWuWiWcWYrgoWWWZWuWiWWWWcWZWWiWbgraWWWW",
  "XiWhWXWWWpWXggomWWWWWWWWXXgL0aWYWWWWfaeWeYWWWWWYaWaXWXWWYWbWWWWamqWeWmWeWaaWeWWaWgWWWW",
  "qmYWWXWWeWWWeWYmWWWWWaeaoWeeeeW00YWXeWWXaoaWanaXWbYnYWYeoWoWXWYmWWWYegWaWgWbaYYWamYYWb",
  "WWWWWgXaYWmmamYWaWXeWWWWaoaYfYaaaaW00YWaWWmWWWYWWWmYWWWWYWWWeWaWYWWWWYWWWXWeWaWWWWYWXW",
  "WaWWWWaWWWWXaWfWfWWWeWWWWXWYXWWWXXYWWW00Xv/yd//yohmdmytydnwzv/vkh+h/y/ul///vlf/t/h/rtx",
  "v/o/xv/m/////Xynx+k/slxlmtyd////ovpvbvnpnt/V00001200"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_lucky_order }
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : armIsa.Hints :=
  let h := _decH #[
  "Y44N27131G1H1O0P46100020000J0Q0J2D160Q0J0D00000A0Q0J000A000D000H000E0D0J1D220D1E1A0A0Q",
  "0J070B1A061A0A0Q0J17000A00000E0D0J1D220D170E1A0A0Q0J6001000100000000000000000000000000",
  "0000B4L9RHSFT5UBVDX08NJO6X1KP1QB010A040340211235002051H8306310327338F220092261F2275423",
  "48142922A3XR6262273284ID68676A6563676564646A6H6C646264646B6YcmWWYWWWWWWYcmWWWWWhWXmdor",
  "90aWWWWW00feWWaXWWXbbaaqWWaWaamamYeWeWW00XXWWWWWWWWWWXXWWWWWWfWWqWWW00X////al//nz//ynn",
  "tod//n/to/o/vl/l//V000672B5CDE300"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_lucky_scan }
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 16),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_analyze", [i64], [i64]), 1248),
   (("kissat_backtrack", [i64, i64], []), 192)]

@[expose] def hint_kissat_lucky_polar : armIsa.Hints :=
  let h := _decH #[
  "b0250G131N1H1R1Q1E0O063000070C100D1000070C160K0J2006170J2D061J0K0K0K1K00081I07121A1A0B",
  "0200080I6D0D0J070J2X20X3070J1A010M000M070J2901090F0M0F2B0C365016070J0I00000A070J00003D",
  "0D0D101H0H000800080H0J34160D0J00000J0D0J1009001600090D2J1I3000001D1H0H0D08070J0D08070J",
  "0H0J070J070J3D16000E0E0J001E0I0F1A0F0F002J070J070J1J070J2000100010M0010001000000000765",
  "4LFR937GHQBN29F70200A654LFR937GHQBNKOJEDH39F4Aa0301DKOM9NF654LFR937GHQBNJEDHO40D1002DM",
  "9NF654LFR937GHQBNKOJEDHO41KDm0113DM9NF654LFR937GHQBNKOJEDHO417Dm0100DM9NFJEDHO465937GK",
  "O4LFRBNHQ17De0104C654LFR937GHQBNXQKKOJEDHO429FCe0205E654LFR937GHQBNXQKKOJEDHO4NFM921ME",
  "e0200GM9NF654LFR937GHQBNXQKKOJEDHO4Y12YAI31M7GnW0348029F0020001900100019001007654LFR93",
  "7GHQBN39F770301A65ZM7ZLF4LFR937GHQZK9BN0A0006A4LFR6593BNZM77GHQZLFZUI19A0102B65ZM7ZLF4",
  "LFRZUI93aLH7GHQBN1DB0102B4LFR6593BNZM77GHQZLFZUIaLH29DB020AAbG94LFR6593BNZM77GHQc5H10A",
  "0104AbG94LFR6593BNZM77GHQc5H2F0A0200AbG965ZM7937GHQc5H4LFRBN10A010102021X6R63646H6B516",
  "646F63686A6A6X36563696367636C64636C6B636664626462666A6163696366666XYWXiWWWWWWgdWWaeWWY",
  "uWWXeyWWWbmWmWWWWeWiWdWWYbaWWWuWiWmfWWWgr90oaXWWWWWWnaWmYWWWWmWXWYWWenWWWaWaWWmXWWYWXW",
  "WmWYYemXWWaYWXWWWWXWWW00fYWoWWaYWeYefXaWWWeWWoXaWaemWWYeYeWXWqWXWWomfWXXaeWmWYXXWnaWeW",
  "YWW00XWXXaWWWWmWccmWaWWmYeWaWuwWWWamWWWWWWeWWWZWuYaaWYWeWaWnXWWWWW00X////bv+hxlnx/dvla",
  "yt///lj+eyt/tc///vlvl/z+d/yu+e/b/yztl+lvxyz+zmfd/x//V000052B5CD00"]
  { h with crossData := CrossOracleS23.cd_arm_kissat_lucky_polar }
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : armIsa.Hints :=
  let h := _decH #[
  "XD2006100610170C1A0A461A2A2A1O1N1R1P1X1500630160700000A000A00070007000E0D0J1D220D1E1A0",
  "A0Q000CB001000100000000000000000000000000000114L01000114L01000414L101010114L101010264L",
  "X9X1X7PX1OX3NX5R1Q6010174LX9X1X7PX1OX3NX5RXHQ070001020216YI676564646N6aWWWWWajWWWWbmdw",
  "rWWWWYemWgWH0eWWWWWWWWXWmWWWWWWefWWaYWa00aWWXeWWeWemeWmWWWaaamWYnWY40YYWWWWamWWWWWWWWW",
  "WWWW00//n//yl//Z/k/l+///ltts//uz/xN000072B5CDE300"]
  { h with crossData := CrossOracleS23.cd_arm_kissat_lucky }
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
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
   (("kissat_backtrack", [i64, i64], []), 192)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
