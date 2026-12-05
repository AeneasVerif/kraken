module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.r12, Reg64.rsi, Reg64.r15, Reg64.rdx, Reg64.r9, Reg64.r8, Reg64.rcx,
  Reg64.rax, Reg64.rdi, Reg64.r14, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.r12), (.flag CondCode.z), (.gpr Reg64.rbx),
  (.gpr Reg64.rdi), (.gpr Reg64.r9), (.flag CondCode.nc), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.gpr Reg64.rbp), (.flag CondCode.l), (.gpr Reg64.r15), (.slot 4 .w64), (.slot 7 .w64),
  (.slot 8 .w64), (.slot 6 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 5 .w64), (.flag CondCode.g), (.slot 0 .w64), (.slot 10 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.slot 9 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : x64Isa.Hints := _decH #[
  "XD2011121304740506072805061409270A4409050627070A050624046405060928050618290A3805062909",
  "0A05067001A001004C38160A22A9402004C38160A23A95403056C38160A2G5O72A96020401A001014C3816",
  "0A22A5402056C38160A2XP5Y191A601004X86G6X96F6iWuieXmXyWWXmXmueXmXyYL0XWWmWXXWXWWYaWYWWW",
  "XWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWWWaWWWmWWeWWWWaW00+l/b/++h+h/jv/yx/++h+h/lV0000",
  "20100"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : x64Isa.Hints :=
  let h := _decH #[
  "Y3351004520A5401060B14021402030106280804040C330B3A1413020A0A330B3A1413020A0A330B3A1413",
  "020A0A330B3A1413020A0A010A0C163A0332141A0B02020106B00000000375905923B30200359759033B13",
  "03073759059113010037590591130100375905911301024759059XB10400014759059XB10400014759059X",
  "B10400014759059XB10400034759059ZG1040001020021U51YbvmWWahpmahpmahpmahpWWWWfWZyu50XWWmW",
  "YaWXWWWXWWWXWWWXWWWmWmWYWWW00mWeWXYWWmWWWmWWWmWWWmWYgqeWXaWWG0umXWWXnmWXnmWXnmWXnWWWXW",
  "WWie00Z+l/l/zv/+///+///+///+//vedaxyt/+V00001000"]
  { h with crossData := CrossOracleS22.cd_x64_kissat_keep_backbone_candidates }
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4B111506132525250623252525062000000015604A52A18B15501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XP4D0D1715111013191E2B86450205013F0F330303050506310218010106062G0806150606002040462506",
  "12020F0F14141514054115050E0E166001500100C4A6HH0HIFJQKDLB79DL9J3JM2E2C0201DX9N4A6HHIFJQ",
  "KDLB79DL9JMX4EXGF12D0100GX9NJMHI4AX4EXGFXM36HXBOXOPFJQKDLB79DL915Gm010CDX9N4A6HHIFJQKD",
  "LB79DL9JMX4EZ4F0D0000DX9N4A6HHIFJQKDLB79DL9JMX4EZ4F0D000A02034VA385336344377368K635831",
  "7322XC4288256142852573228482281J230902290O22220eYdofWmWWqZitcWYWcWXcWZpmud/jgr90XWWWWW",
  "WWYWWmWWWYWeWeWWWWWWWWWWWW00mWWWYXWXWWeWWWXebebYWaWWWWeWWWW00YWXmWWZWWWWaXYWWWWWWYWfnW",
  "eWWWWW00+///txz/y//l///zlqlqh/t////l////V0009601A3BC00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : x64Isa.Hints := _decH #[
  "X1551A1B111307480D4808350612250538200818000005340616263505231600000050010001136H349F1D",
  "BI7OD106XG1107H349F1I7ODBADB157O1007H349F1I7ODBADB157O1074XU049F1DB1341101020090YiueWW",
  "XuaikiXgZu+gL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeWWWWeWaWaWWWmaW00d/p/+/t+x/j+/",
  "/t+tz//V0000301A00"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : x64Isa.Hints :=
  let h := _decH #[
  "YV4515051F111A131B171D643H05062D0E3Q0G1801010605253135211A15010A06132A2A2A060801062D4G",
  "08060A160603133H31162B062B062B2B0544062B06055401011646600501061441003Q250602540101161A",
  "0001061221212106110DB07525RN78N49LMDF4DB1370400E525RLALMN7FP498N6SJKHJDFPTBU30B1E0307J",
  "X10XAE525RLMN7FP498N6SJKHJDFX2BX9DPTBUY6VXIL0JmW0000MX10XAE525RLMN7FP498N6SJKHJDFX2BX9",
  "DPTBUY6VXILX4HY81Y751AMmW0103JX2BXAE525RN7LMFP498N6SJKHJDFPTBUYO1XI5XILY6V1DJXWW010E74",
  "9aPDaS38NLMN7DF1B701009aS3525RN78N49LMDFaPD25190202449aPDaS38N154010198N49b8BLALMN7DFa",
  "PDaS3205902044c3549aPDaS30400008c3549aPDaS38B8Nc50c4A118010S0430200922328ME3CA33538637",
  "93573B83A4M2367D226512277222882434431552282123984624422025106244220251H22868229CM22497",
  "228512247222682231514251220022201225102251B2251122201224402244F22751XU6YaXpiWWYduXppWW",
  "ZuWe/WcW+ZZWiXmWcpoWaWdZWWZcuWXecppWXXvmW/rgr50mWWWWmWWmWWWaWWYWWYWeWWWaWmWWWWWWWWWWfX",
  "WWWWWWWWWWWWWaWWWWW00eWWYWeWWeaWYYWWnWWXWbWWWYWeWmWWWXebeWammWWaWWWWWXYgWYXWWWW00naWWW",
  "WuWmnWWXeWWZWYWcXXWaWmWYWnWWWXXWWXYeWWWYWnWWWemWWWWW00l/l//x/ll/lt/xv/+zz/z/r///x/l+//",
  "//zlql/s+///t/////yxZ/xz////V000D601A3BC00"]
  { h with crossData := CrossOracleS22.cd_x64_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints :=
  let h := _decH #[
  "XV4435280808180824150520172H241202110101020A0A02241A0A02020A02010144341418141D150D0402",
  "3C3237061818081106282815082824043506180414D001E0010024957020006349CI5715301015U549CIX2",
  "HTN12501016U549CIX2HTNXC10600012CI492FE202005CI49X2HTNXSM32ER503058YCFCI49X2HTNXSMY4RY",
  "F51E801018YCFCI49X2HTNXSMY4RYFO1E80100AY3EYCFCI49X2HTNXSMY4RYFOYGD17A01092CI491E201054",
  "Z9ECI49ZF50400013Z9ECI4903000F04012009J2348F2324XC6337140304G20B872318X723074228452284",
  "522845228452284X3228412284122840bbWaWdWcZWmuWWWWWicXmWmenWdmWauWYjempWWcy30mWWaXWWaeXY",
  "aeWWWWWWWWWWWWWWW80femeeaYXWmeXfYWWaWaWnYaeWWXWWWmWWagbeW40YWWWWWWWWWYWYWWWWWWWWWW00X/",
  "////ik/lltxz+/dyjv//t/t+zxtl//z//+///tZrl/N0005601A3BC00"]
  { h with crossData := CrossOracleS22.cd_x64_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 24),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 296),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 8)]

@[expose] def hint_kissat_count_watches : x64Isa.Hints := _decH #[
  "M3145053202080C1A020644010505066400050501060120011001032N2MA251202004S51052A51052lWZua",
  "XvT0XWWWWYWWW00mWYWXXeW00YXWmeWWuK0Z+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_assign_unit", [i64, i32], [.bool]), 296)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
