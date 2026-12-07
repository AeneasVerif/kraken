module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : armIsa.Hints := _decH #[
  "O4000011213010400300526171012040204120802090917074001A001000000000000000034AA159133610",
  "0636T656065626mYWqZXuYH0eXW00oWaaWm00eeWWWyW00Z///+h/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : armIsa.Hints := _decH #[
  "XT420301100417120201041B0B1C1D09070E50000E01040004030104083805030104260301040104131011",
  "0401041F21000E51010E0104083805262013048001A00100000000000000027PCRDNBS9T74AH2137Y81007",
  "4AH2S9PCRDNBT72317622C8PCRDNBS9T74AH2Y9F2308Y82119PCRDNBS9T74AH2Y9FYF3109g8101BPCRDNBS",
  "9T74AH2YF3YG0YL1Y9F0Bs800102001K365636960686267606B60686064646668696O616cZXuWdWZeYmWWu",
  "WkWWWZmYoXeH0eWWeXYWWWWWXXWXWWaWeWWWWWW00aWaaWnWXWYeWmnWnWYaamXWWmY00YWWyWZWXXWWWWWWdW",
  "WWXmWWie00l/p/tt+z/z/vl+kj+j/vnolz/+XeV0000000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : armIsa.Hints :=
  let h := _decH #[
  "YM271810130E311E0101010509040102011904180C0E2A211E0E19090D1E04310102020409043G09040E0D",
  "0909040E2D2E0D0D01010H0E0H0E0E112808040E020B0B02120F080F1E0E243B0B15020B0211040E080104",
  "0ED00000000467C3A04A0400005C34A6788A019501016C34A6788A0E90600044X2C67C3A018401015X2C67",
  "C3A0X481A501005X2C67C3A0X4819501036XDAX2C67C3A0XGD06X00007XDAX2C67C3A0XGDX48197X010D7X",
  "F9C3YHDXDA67X2CA00700007XDAX2C67C3XF9YHDA012701047XF9C3YHDXDA67A0X2C281702029XF9C3YHDX",
  "DA67A0X2CZE1ZD81B90100KJ6367646C6C6B6469686J61606G6B656Q6467606YWZmWWmeWXmWWWWciWWWZmW",
  "cWmWhWYWmWWXiYL0YWaWWWaaaWWYWWYXWXWWmXYWYWWWWaWWWeWXWWWW00XeYmXWYYYWWXeWneqWmWgWnaXaWb",
  "WYmWmaWWoYWe00XmWWWWWWmWWZWYaXmWWmZYWYWXWWWWWWeaW00Xzdwlz/xxx//zl+zcp+//h+ytyt/r/w/+/p",
  "/+hx/lV0000000"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : armIsa.Hints :=
  let h := _decH #[
  "ZH290511041B03010E03031004010I1A0E0H0E170101120204121602180818120204121602170717120204",
  "1216021808191101041116011707110H04113202041216021909140E0H0E110012010G0202000000121G02",
  "02000000121G0202000000121G010109010H04110012010G01010904B000000053H3OAG30340005OAJ0CBG",
  "3H319581005OAJ0CBG3H319581048OAJ0CBG3H3V1S9T712881019OAJ0CBG3H3V1S9XD8T712981019OAJ0CB",
  "G3H3XR7V1S9XD812981017Y99OAJ0CBG3H3XR7117G1037YR1OAJ0CBG3H3YQ9127G1022H3OA19201002H3OA",
  "1920100SB62656G61676867686768676867696S6361686168616861606B63616mWWbWYmXeWaWWWaYmkWXWq",
  "YebWoXeamgXWWWeYWeH0mWWeWWWWWWWWWWWXWWaWYWWXWWWeWWYWWWmWWWWWWW00eWWbWWWWWWWWWXeWmWYWXe",
  "WWmWWaWWXWWWeWbWYeaY40mWiWcWZWWWWWXWmcWaeaWYXWWmeWaYWeWWXWWW00d/dl/m+//l/t/x/yck/tx/zd",
  "z+//lt/xz/+/l/mvvYpuN0000000"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_unpermute_model }
@[expose] def ext_kissat_unpermute_model : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend : armIsa.Hints := _decH #["0010230200000000070001000"]
@[expose] def ext_kissat_extend : List (SigEntry × Nat) :=
  [(("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_weaken_binary,
    hint_kissat_weaken_clause, hint_kissat_extend_stack, hint_kissat_unpermute_model,
    hint_kissat_extend]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
