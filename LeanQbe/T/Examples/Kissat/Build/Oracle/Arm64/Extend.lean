module

public import LeanQbe.T.Main
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Extend
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : armIsa.Hints := _decH #[
  "U4000011213010400300526101304030713130808101110040005102808015001900100000000000000003",
  "49A15803600024958022000836S6560646A66626ZeYmabWgZXuYH0eXW00YeWWWfWaaWm00bXWWWqaWWWyW00",
  "d//vl///b/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : armIsa.Hints := _decH #[
  "XT4A000113041A100001041B0B1C1D080A0E53030E010403040201040F3F05020104260201040104121311",
  "0401041G21030E51010E01040F3F05262312048001900100000000000000027PCRDNBS8TA49H0127Y81007",
  "49H0S8PCRDNBTA2217622C8PCRDNBS8TA49H0Y9G2238Y82119PCRDNBS8TA49H0Y9GYF2139g8101BPCRDNBS",
  "8TA49H0YF2YG3YL1Y9G0Bs800102001K365636960686267606B60686064646668696O616cZXuWdWZeYmWWu",
  "WkWWWZmYoXeH0eWWeXYWWWWWXXWXWWaWeWWWWWW00aWaaWnWXWYeWmnWnWYaamXWWmY00YWWyWZWXXWWWWWWdW",
  "WWXmWWie00l/p/tt+z/z/vl+kj+j/vnolz/+XeV0000000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : armIsa.Hints :=
  let h := _decH #[
  "YL231F11100E321E1202050804020A0218041F0C0E29281E0E220B1E0438080A0A0402043H02040E0B0808",
  "040E2B2E0B0B08080I0E0I0E0E182A0A040E0F0D0D0F1F0G0A0G1E0E241F1F0F150F0D0F18040E0A08040E",
  "D00000000463C0A1490400007C049638FA12Y0dVJ2Y01K18701018C049638FA1E82Y0dVJ2Y01K0800046X2",
  "C63C0A12Y0dVJ2Y01K1F601017X2C63C0A1X4F2Y0dVJ2Y01K19701007X2C63C0A1X4F2Y0dVJ2Y01K197010",
  "38XD9X2C63C0A1XGB2Y0dVJ2Y01K08X00009XD9X2C63C0A1XGBX4F2Y0dVJ2Y01K129X010D9XF2C0YHBXD96",
  "3X2CA12Y0dVJ2Y01K0900009XD9X2C63C0XF2YHBA12Y0dVJ2Y01K1A901049XF2C0YHBXD963A1X2C2Y0dVJ2",
  "Y01K2A890202BXF2C0YHBXD963A1X2CZE8ZDA2Y0dVJ2Y01K1FB0100LJ6367646C6C6B6469686J61606G6B6",
  "56I676467606YWYmWWmeWXmWWWWciWWWZmWcWoWhWYWmWWfiYL0YmbWWWaaaWWYWWYXWXWWmXYWYWWWWaWWWeW",
  "XWWWW00XeYmXWYYYWWXeWneqWmWgWnaXaWbWYmWmaWWoYWe00XmWWWWWWmWWZWZaXmWWmZYWoWfWWWWWWfaW00",
  "Xzdwlz/xxx//zl+zcp+//h+ytyt/r/w/+/p/+hx/lV0000000"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : armIsa.Hints :=
  let h := _decH #[
  "Y628051104130A010E0A0A12040107190E11101000041016001808140E0I02100013010H0303000000131H",
  "0303000000131H0303000000131H0101080I04110110030H000008047000000053HAO9GA0340006O9J2C3H",
  "AGA2Y01J186G1018R1O9J2C3HAGAQ82Y01J108X010200000002HAO918201024HAO9XE22Y01J1840100JB62",
  "656861676I6563616861686168616B63616eWWbWYmXeWaWWYXebWeYWeH0eWWbWWWWWWWWWYemWYWWWWWW00a",
  "WWYmWWWWWWWWXaeWXWXYeaY40iWcWZWWWWWmeZWXWYW00d/pt/uk//l/t/x/ytlxz/zvYpuN0000000"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_unpermute_model }
@[expose] def ext_kissat_unpermute_model : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend : armIsa.Hints := _decH #["00102023000000000700001200"]
@[expose] def ext_kissat_extend : List (SigEntry × Nat) :=
  Oracle.Extend.sigs_kissat_extend.zip [0, 0]

@[expose] def hints : List armIsa.Hints := [hint_kissat_weaken_binary,
    hint_kissat_weaken_clause, hint_kissat_extend_stack, hint_kissat_unpermute_model,
    hint_kissat_extend]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
