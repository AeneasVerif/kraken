module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X2))]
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

@[expose] def hint_kissat_next_decision_variable : armIsa.Hints := _decH #[
  "ZK20111213041513064714070707081919093303090606130626271407070708191909330309061A13241B",
  "03030C29141909080903080D070E0F052G0F06240G062F0B030H0I1J0K0J0C0D29042L05090C67070C2M0E",
  "062505062N0D0907053B5O0J05090C4304040P140P080B3314030303080P06H00130010036081A20300015",
  "4P6081A2F505000054P6081A2F52395020174P6081A2K9F5J307000454P6081A2F52395020274P6081A2XF",
  "9F5XE307000356081A24PY7A135010356081A2Y7A4P05000256081A2Y7A4P050002A6081A2Y7A4PZ5GZ0EY",
  "V7YR9Z250AX000796081A2Y7A4PZIHZBGZ5GZH31O9a0110D6081A2Y7A4PZIHZBGZ5GZH3ZJIZFFZMKa0L4J5",
  "9ODa0482Fa7O6081A2Y7A4PZIHZBGZ5GZH3ZJIZFFZMKa4Ja0L3975Fe132536081A21P3010136081A203000",
  "346081A2bPP0400000sWWeWWWkWWzmXmiZXmZZWaWuWcXmWWYbmWcqWvamWsWaWZaoWYubYL0aWYWeXXXWWWWW",
  "WWWaXWWWWWWWWXYWmWWWWmWeWWmWWWYWmWoWWWWeWWW00YYXWaemmmWWXWWaWYWmeXWegWaWnWeWbWmeaaeWeW",
  "WYXWemfWWWeaWme00eYWWWWWWcWWimWmaXWmXXWWWWWYWmWWYWmWWWWeWWeWWWWXWWXWWWW00Xvxz/tk++///y",
  "//sdx+/ly/lZ/mwz/l/n+/lmtl/l//xz/k/b///lt+/lV000040123"]
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_random_decision_level : armIsa.Hints := _decH #[
  "ZI3G081P041P041P190917070709170712020207120D020609090907070P071P1P0P181P0D0P1303190909",
  "031906190913030309030307070B0909290D070B0P0P0B0707090P091D09130D070B0P0P0B0707030P031P",
  "1719090P0P031P1P0P15120D070707141P0P0P0P0P29140909090803067001P001033405Q7G193010127G4",
  "002000337G40YIQ193010237G40Z2R13301025a05a227G40a6713501016a05a227G40a67a9306000602004",
  "B2305XF2250X04054305J2316J2261GX6616264636V62625AC5l/////////++D16H5l/////////++D16B65",
  "636A5GsWXWqXaXaWWWWWWWWWWfYYeeXaWWYYefeeH0aWYWWWWWWWWWWWWWWWWWWWWWWWYWWWWmWWWWW00YYXWW",
  "YWWWWWWWWfWWWfWWWWeWXXWWWWeWWWXY40eYmWiWYWYWZeWWZeWXYZWWuWWYWaeWuZWWW00lvxz//xZ/////uc",
  "bxucby///Z/zz///Zl///zxN0002201"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_next_random_decision : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64)]

@[expose] def hint_kissat_decide_core : armIsa.Hints := _decH #[
  "Y62828191712151308130303080E0803181E0417040318131S0P0P030P1309170647190303170B07020B17",
  "22040M151E1F1K120O47141704071708240707283909190929032P0P9001P001001401P10102640H5F28PB",
  "9D71360101540H5F28PB91350102440H5F28P13401020000003A40XFPYHFYJKXU3YL2YFEXS9YD5YBM0Aa20",
  "02940XFPYHFYJKXU3YL2YFEXS9YD509a2001540XFPYHFYJKXU3052001020041a06ZZXYocXmmYbsbgmwWea+",
  "amYWeeWYYre00aWmmWWWWWWWWWWWWmYYWWmWW40mWYWeeWWWYWnWWWmWWeXXWWeWY20XWWWWWWWWWWoWWWeWYW",
  "WWXWWWWWeWWW00l/////+/xx/ll///x+z//+dm/jzzm/l/xR000010"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48)]

@[expose] def hint_kissat_decide : armIsa.Hints := _decH #[
  "Z22828191712151308130303080E0803181E0417040318131S0P0P030P1309170647190303170B07020B17",
  "22040M151E1F1K120O47141704071708240707283909190929032P0P18090P030704070803040309041303",
  "030309090909090019030D0309C001P001001401P101001401P10102640H5F28PB9D71360101540H5F28PB",
  "91350102440H5F28P1340105A40XFPYHFYJKXU3YL2YFEXS9YD5YBM0Aa2002940XFPYHFYJKXU3YL2YFEXS9Y",
  "D509a2001540XFPYHFYJKXU30520021a0P13101003a0P40ZV90300022a0P4002000302004bO2304022401a",
  "06YWWWWWWZZXYocXmmYbsbgmwWea+amYWeeWYYre00mWWWWWeWWWWWWWWWWWaWmmWWWWWWWWWWWWmYYWWmWW40",
  "eWWWWmaYeaWWWWWWmWYWeeWWWYWnWWWmWWeXXWWeWY20YWWWWmeWXWWWXWWWWWWWWWWoWWWeWYWWWXWWWWWeWW",
  "W00Z/d///+/txlt/////+/xx/ll///x+z//+dm/jzzm/l/xR000110"]
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
