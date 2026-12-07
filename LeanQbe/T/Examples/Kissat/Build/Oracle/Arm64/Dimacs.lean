module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X23)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : armIsa.Hints := _decH #["4100102000011600000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : armIsa.Hints := _decH #["21102001060000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : armIsa.Hints := _decH #[
  "G231405060205070103140107030301033001100100150111010315011101003D676C600YYYWYYW00XXWaW",
  "Xe1000yzytyzpT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : armIsa.Hints := _decH #[
  "S3408050605020605030609060209040305060502061403050605020640011001000000000000000425041",
  "14201003B6C6D610eXWWWYWem00aWmeXXWae4000X/v+lpz+lppN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : armIsa.Hints := _decH #[
  "R340806060502050403060609023506050A040306060902310602015001100100000000215024510200150",
  "364510310250413645203005A606B60626aWWWWWWWW10XWmWWee00aWmfWeaa40eWWW00d/v+la/dtpN00000",
  "00"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : armIsa.Hints :=
  let h := _decH #[
  "aC3315060902060701031501070303010318050B0118050605020601030506050206110305060502060102",
  "0502050B150B150B0108050605020601030506050206110305060502060508090901020905032101060206",
  "0102060901090A05034C010805060502060103050605020611030506050206050809090102090503210106",
  "02000102000901090A050301H0011001000000000264501120100000000025064112010325064112010926",
  "450020002264501120109250640200022506411201042645002000226450259202002645025920205364ZJ",
  "C5003000236450ZJC1130104264ZJC020002364ZJC5025930200MD676C6A6B6D6H6D6A6D6N606H60626M6D",
  "6N606L60626mWWWWWWWWWWWWWWWWYaWWWWWWWWWWWWWWWWnWWWWWWWWWYWWWWWWWW00XWWeeWWmWaWmWWYWWWa",
  "WWaWXWWeXWWWaWWWWWYWeWWXWWWYYYWYYW00oWaaWeeeYWeaWnWmWYeYYWmmmaWmeXYXYafaXWaYWemefXXWaW",
  "Xe10mWWWWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWW00X///+f/vp/ldly/dv++k//vdyv++k",
  "/v+lpzyzxtit+lpy/ldljyzytyzpT0000000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : armIsa.Hints := _decH #[
  "YD34031506090206070403150407030304031805070909050209050324040602010402010904090A050341",
  "070403010104080909050209050324040602010402010904090A050341070403010101D001100100000000",
  "00000000241501420100000000024150142010324150142010915001000115025910200250412592020715",
  "0010002150259102002504125920200GF676C6H606H60626G6569606H60626H6nWWWWWWWWWWamWWWWWWWWW",
  "WWWWWW10XWWXWWeWWWWWmWWmWaWWeeeWeeW00oWWoWmmaaaWamWfWeeYYXaaaWmWbW40cWWWWmWWWWWWmWWWeW",
  "WWWWWWWWWWWW00Z/+Z/+f/cltpt/m//a/pdxvztpto/pslN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : armIsa.Hints := _decH #[
  "X56102210B370701000000270D0E0F0E0G000211031004050204070103100107030301031B018001100100",
  "000000225H6I02000035H6I7J1G3010145H6IGG7J1E4010525H6I112010025H6I112010325H6I112010108",
  "0010230450675M6C6L676C6aWWWuWWc00XXXWXXWWWeeWWWWW20mmYWWqWmaWXWbWmG0ZWWW00++k+h+kv+/nz",
  "r/n++V000054068200"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : armIsa.Hints := _decH #[
  "43707170740011001000000000000000224I5E0200010400704900000qA000l+d3000024000"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs
