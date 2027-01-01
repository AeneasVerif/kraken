module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : armIsa.Hints := _decH #[
  "U4000011213010400300526101304030713130808101110040005102808015001900100000000000000003",
  "49A15803600024958022000836S6560646A66626ZeYmabWgZXuYH0eXW00YeWWWfWaaWm00bXWWWqaWWWuW00",
  "d//vl///b/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : armIsa.Hints := _decH #[
  "XM4A030110041A130301041B0B1C1D080A0E51010E0104020F3F050226010210041210110401041G21000E",
  "51010E01040F3F05262012049001900100000000000000027PCRDNBS8TA49H3127Y81007PCRDNBS8TA49H3",
  "2207Y82218PCRDNBS8TA49H3X00128c81068PCRDNBS8TA49H3Y3G2208Y82119PCRDNBS8TA49H3Y3GY92109",
  "g8101BPCRDNBS8TA49H3Y92YA0YF1Y3G0Bs800102001G36563696068666864512646668696O616ZXmyWZmX",
  "qXeWcXuWZmYoXeH0aWWaWnWWWWWWmWWWXWWWWWW00YWYYWemWmXaWeWaWemXWWmY00XWWiWXmWmmWWmWuWXmWW",
  "ie00d/v/xx/k/+/yt/clt/Y/z/+XeV0000000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : armIsa.Hints :=
  let h := _decH #[
  "Y9281B13100E321E120205020A0211041B0C0E29211E0E2A0G1E0432020A0A043H01040G0101042G2G0G01",
  "010I0I0E112202040B0F0F0B1B0D020D1E241B1B0B150B0F0B11040201040EH00000000468C0A349040000",
  "7688BC049A32Y0dVJ2Y01K11701018688BC049A3E12Y0dVJ2Y01K0800008688BC049A3E12Y0dVJ2Y01K080",
  "003668C0X0CA32Y0dVJ2Y01K1B60101768C0X0CX2BA32Y0dVJ2Y01K1970100768C0X0CX2BA32Y0dVJ2Y01K",
  "19701027XB968C0X0CA32Y0dVJ2Y01K0700018XB968C0X0CA3XEG2Y0dVJ2Y01K08X00009XB968C0X0CA3XE",
  "GX2B2Y0dVJ2Y01K119X0101AXB968C0X0CA3XEGX2BXI12Y0dVJ2Y01K0AX00069XDAC0YAGXB968X0CA32Y0d",
  "VJ2Y01K090000968C0XDAXB9X0CYAGA32Y0dVJ2Y01K1290101AYH168C0XDAXB9X0CYAGA32Y0dVJ2Y01K0A0",
  "0029XDAC0YAGXB968X0CA32Y0dVJ2Y01K22190201BXDAC0YAGXB968X0CA3Z31Z222Y0dVJ2Y01K1BB0100JJ",
  "67656C6C6B6C646D61606A68656G676464606XWXeWXWmWuWWXpWWWyWuYeXiWeXWWfiYL0nWmWWYWmWWeWYeW",
  "WeYWXWWWWmWWXWWWWWW00emeWmXWeWWaWfaWWaXXWmWqWgWYWmWYYWe00eWWWWWeWZWnZWWaieYeXaWWWWWfaW",
  "00dkld+/z/l//t/ip//tyz+/+t/h/x+l/xx/lV0000000"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : armIsa.Hints :=
  let h := _decH #[
  "Y628051104130A010E0A0A12040107190E11101000041016001808140E0I02100013010H0303000000131H",
  "0303000000131H0303000000131H0101080I04110110030H000008047000000053HAO9GA0340005O9J2C3H",
  "AGA185G1017R1O9J2C3HAGAQ8107X010200000002HAO918201023HAO9XE21830100JB62656861676I65636",
  "16861686168616B63616eWWbWYmXeWaWWYXebWeYWeH0eWWbWWWWWWWWWYemWYWWWWWW00aWWYmWWWWWWWWXae",
  "WXWXYeaY40iWcWZWWWWWmeXWXWYW00d/pt/uk//l/t/x/ytlxz/zvYpuN0000000"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_unpermute_model }
@[expose] def ext_kissat_unpermute_model : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend : armIsa.Hints := _decH #["00102023000000000700001200"]
@[expose] def ext_kissat_extend : List (SigEntry × Nat) :=
  [(("kissat_extend_stack", [i64], []), 0),
   (("kissat_unpermute_model", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_weaken_binary,
    hint_kissat_weaken_clause, hint_kissat_extend_stack, hint_kissat_unpermute_model,
    hint_kissat_extend]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
