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
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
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
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : armIsa.Hints := _decH #["4100102000011600000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : armIsa.Hints := _decH #["21102001060000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : armIsa.Hints := _decH #[
  "F2314050602050701130401070301033001100100150111010315011101003D6767600YYeaYW00XXaWXe10",
  "00yztvzpT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : armIsa.Hints := _decH #[
  "N340805060502060503060906020904031506050206040320011001042504114201003B6C6D610XXWWYWem",
  "00mmXXWae4000X+ldz+lppN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : armIsa.Hints := _decH #[
  "N35080909040209050324040602010402010904090A050330011001021502591020025041259202005A606",
  "H60626XWWWWWWW10XWWXWWe00oWmmaa40mWWWW00/+f/cltpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : armIsa.Hints :=
  let h := _decH #[
  "ZR33150609020607011305010703010318050B0118050605020601031506050206010301020502050B150B",
  "150B0108050605020601031506050206010305080909010209050321010602060102060901090A05034C01",
  "08050605020601031506050206010305080606010206050321010902000102001601060A0503F001100100",
  "26450112010026450112010326450112010726450020002264501120108250640200022506411201032645",
  "002000226450259202002645025920205364Z8C5003000235064Z8C1130105264Z8C25620200364Z8C5025",
  "630200MD6767696B6D696D6A6D6F606H60626M6D6F606M60626eWWYWWWWWWWWWWWWnWWWWWWWWWWWWWWXYWW",
  "WWWWWXWWWWWWW00YWWYYWWmWaaWWmWWXWWXWWeWYYWWeWWWWWaaWWmWWYYeaYW00XaWXXWeeeYYWaeaWWoWmma",
  "aaXXWYaYaeoeYYWaeaanXaWXe10XWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWXWWWWWWWWWWWWWW00///yp/+i/ld",
  "lvy/tpt/+f/cltpty+lxvxtkvlvy/tptsyztvzpT0000000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : armIsa.Hints := _decH #[
  "YC340315060902060704130504070304031805070909050209050324040602010402010904090A05034107",
  "0403010104080909050209050324040602010402010904090A050341070403010101A00110010024150142",
  "01002415014201032415014201071500100011502591020025041259202071500100021502591020025041",
  "25920200GF67676G606H60626G6569606H60626H6emWWWWWWWWWYeWWWWWWWWWWWWWW10mWWmWaWWWWWeWWeW",
  "YWWefWmeW00fWWfWeeYYYWYeWamaaXXWoaamWbW40ZWWWWeWWWWWWeWWWaWWWWWWWWWWWW00l/X//a/pdxvx/u",
  "l/olvpzy+xps/dslN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : armIsa.Hints := _decH #[
  "X46102210B370701000000270D0E0F0E010002110310040502040701130001070301031B01700110010225",
  "G6H02000035G6H7I1J3010145G6HGJ7I1E4010525G6H112010025G6H112010325G6H112010108001023045",
  "0675M6C6L67676aWWWuWWc00XXaYXWWWeeWWWWW20moWWqWmaWXWbWmG0ZWWW00k+kxy+v+/nzr/n++V000054",
  "608200"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : armIsa.Hints := _decH #[
  "437071707200110010224H5G0200010406704900000qA000Z+d3000024600"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs
