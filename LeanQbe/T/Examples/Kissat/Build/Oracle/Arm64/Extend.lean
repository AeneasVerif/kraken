module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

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
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : armIsa.Hints := _decH #[
  "M400001121301040030052617101204020412280837072001900100349A1581336100536T6667626ZmwWqZ",
  "XuYH0eXW00oWaaWm00XmeeWWWyW00Z///+h/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : armIsa.Hints := _decH #[
  "XT4703011004320201041A0A1B1C0817070D50000D010400040301040E3E05030104260301040104131011",
  "0401041F21000D51010D01040E3E052620130460019001027PBRCNAS8V749H2137Y8100749H2S8PBRCNAV7",
  "2317622C8PBRCNAS8V749H2YBF2308Y82119PBRCNAS8V749H2YBFYH3109g8101BPBRCNAS8V749H2YH3YI0Y",
  "N1YBF0Bs800102001K369696160686267606B60686064646668696O616uidWWyWjWgWWZWXuWWWkWooXuH0X",
  "WWXWaeWWWWWaaWaWWmXWWWWWWW00mWmmYaWaWfWYYaYaWemoWaWWmY00eWZmWiWaaWWWWWWyWWWcXmWiu00l+l",
  "++/xt/t/b/vvtvt/ccf/t/+XuV0000000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : armIsa.Hints :=
  let h := _decH #[
  "YF281E12130D301D00000005010400070011041E0B0D2D01201D1A0A0F1D04300007070401043G01040F01",
  "01042F2F0F01010H0H0D102E0E040D01070701110C0E0C1D243C0C1501070110040E00040DE00000000468",
  "C3A2490400005C349688EA211501016C349688EA2E10600044X2B68C3A21E401015X2B68C3X4EA21950100",
  "5X2B68C3X4EA219501025XD9X2B68C3A20500016XD9X2B68C3A2XGF06X00007XD9X2B68C3A2XGFX4E117X0",
  "1087XFAC3YEFXD968X2BA20700007XD9X2B68C3XFAYEFA217701047XFAC3YEFXD968X2BA22E0702019XFAC",
  "3YEFXD968X2BA2Z80Z7E1C90100KJ6367646F696B6469656D61606A6B656N6464606eWkWWmeWXmWWZcWWZm",
  "WcWmYuWYWmWWXiYL0aeaWWWmaWWYWWamWWmYWYWWWWWXWWeWXWWWW00YaYWaWeYWWXeWoeWWeXaXaWbWaWmmaW",
  "WoYWe00cWWWWWWmWcXYcWWmZYWYWeWWWWWWeaW00Xxpv/t/lx//zl+vd//lytyt/r/t++/p/+hx/lV0000000"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : armIsa.Hints :=
  let h := _decH #[
  "ZE280511041102000D02021004030I190D0H0D172303041316031E0E1E2303041316031707172303041316",
  "031E0E132808041816081707180H04182707041716071303140D0H110013010G0303000000131G03030000",
  "00131G0303000000131G010108010H14110013010G01010804C000000053H2O9G20340005O9J0C1G2H2135",
  "81005O9J0C1G2H218581047O9J0C1G2H2S8T713781018O9J0C1G2H2S8XCET713881018O9J0C1G2H2XR7S8X",
  "CE13881017YA3O9J0C1G2H2XR7187G1037YT8O9J0C1G2H2YS3177G1022H2O918201002H2O918201002H2O9",
  "1820100RB62656G686868686868686867686P6361686168616861606C63616eWWXeWqWgWXWWWebWuWaYmim",
  "gXoXecebWuWWeYWeH0eWWemWWWWWWWWWWYWWeWeWWaWWWmWWYWWWeWWWWWWW00aWWaeWWWWWWWWWmXWWaWbWWY",
  "WWWeWWXWWWaWbWYeaY40aWXWWmWeWWWWYXWeWnWmaaYWmmeYYXWeWWXWWW00Z/pt/tdt/x/z/+/+iz/lt/q/tx",
  "/+/l/xz//lt/mvvYpuN0000000"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_unpermute_model }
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
