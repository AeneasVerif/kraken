module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS29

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
  (.slot 5 .w64), (.flag CondCode.g), (.slot 10 .w64), (.slot 12 .w64), (.slot 11 .w64),
  (.slot 9 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : x64Isa.Hints := _decH #[
  "XD2011121304740506072805061409270A4409050627070A050624046405060928050618290A3805062909",
  "0A05067001A001004C38160A22A9402004C38160A23A95403056C38160A2G5O72A96020401A001014C3816",
  "0A22A5402056C38160A2XP5Y191A601004X86G6X96F6iWuieXmXyWWXmXmueXmXyYL0XWWmWXXWXWWYaWYWWW",
  "XWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWWWaWWWmWWeWWWWaW00+l/b/++h+h/jv/yx/++h+h/lV0000",
  "20100"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : x64Isa.Hints := _decH #[
  "Y6351004520A5401060B14021402030106280804040C04330B3A14120A0802330B3A14120A0802330B3A14",
  "120A0802330B3A14120A080201020C063A03321401061B0208020106900000000375905923B30200359759",
  "033B13030735975901130100375905911301034759059XC10400014759059XC10400014759059XC1040001",
  "4759059XC1040001020021U51aWtcWWXYyyXYyyXYyyXYyuWWWWfWZyu50XWWmWWaWWeWWWeWWWeWWWeWWWmWm",
  "WYWWW00mWfWWYmWaWWWaWWWaWWWaWWggqeWXaWWG0ZYWeWWiiWWiiWWiiWWieWWWXWWWie00Z+j/b//ullt//l",
  "t//lt//lt//Xedaxyt/+V00001000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4B111506132525250623252525062000000015604A52A18B15501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XP4D0D1715111013191E2B86450205013F0F330303050506310218010106062G0806150606002040462506",
  "12020F0F14141514054115050E0E1670015001000000000C4A6HH0HIFJQKDLB79DL9J3JM2E2C0201DX9N4A",
  "6HHIFJQKDLB79DL9JMX4EXGF12D0100GX9NJMHI4AX4EXGFXM36HXBOXOPFJQKDLB79DL915Gm010CDX9N4A6H",
  "HIFJQKDLB79DL9JMX4EZ4F0D0000DX9N4A6HHIFJQKDLB79DL9JMX4EZ4F0D000A02034VA385336344377368",
  "K6358317322XC4288256142852573228482281J230902290O22220eYdofWmWWqZitcWYWcWXcWZpmud/jgr9",
  "0XWWWWWWWYWWmWWWYWeWeWWWWWWWWWWWW00mWWWYXWXWWeWWWXebebYWaWWWWeWWWW00YWXmWWZWWWWaXYWWWW",
  "WWYWfnWeWWWWW00X+///txz/y//l///zlqlqh/t////l////V0009601A3BC00"]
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
  "ZK4B15051E11121A13191H643F01062H053Q0G18020206012132312210100201061A21212106080106224G",
  "08060H160602123A31162306230623230144062306015402021646010A060000010F0C0202010C020C0260",
  "0105000C06600105061440023Q25060A540000161A00010612212121061101C0757N98B8N4DLMDE4I35H70",
  "400EN957L0LMFP4D8B8N6RJKHJDEPSBT3I35E0307JX1IXA5N957LMFP4D8B8N6RJKHJDEX23X9HPSBTY6UXIL",
  "0JamW0000MX1IXA5N957LMFP4D8B8N6RJKHJDEX23X9HPSBTY6UXILX4FY82Y7011MamW0103IX23XA5N957LM",
  "FP4D8B8N6RJKHJDEPSBTYO1XILY6U1IIbWW010E84DaPIaSH8B8NLMN9DE11801009aSH57N98B8N4DLMDEaPI",
  "215902009aSH57N98B8N4DLMDEaPI2159020A54DaPIaSH8B8N1550101A8B8N4Dc31L3LMN9DEaPIaSH225A0",
  "2044cU54DaPIaSH0400008cU54DaPIaSH8B8Nd00cVA118010X3040120A912325NE3C33363893723573B83A",
  "404180348041B034BK2362D22951222722278243083160207842252523980628025226106280252261H227",
  "63424B2244229C12342K224962246022451229722228243163080207806261280252022801426125204261",
  "252B2261122801225202252F22251XU6nWixWWWn+WiyuWW+WWlWWWWWWWe/WcW+ZZWiXmWcpoWaWdZWWZcuWX",
  "ecppWXXvmW/rgr50aWWWWaWWaWWWXWWaWWXXWmanYWWYWeWWWaWmWWWWWWWWWWfXWWWWWWWWWWWWWaWWWWW00Y",
  "WWWmYWWYXWWmmWYmWWmmeYWnWWXWbWWWYWeWmWWWXebeWammWWaWWWWWXYgWYXWWWW00afWWWWcWaaeWWgWebW",
  "WYWmWWWZWYWcXXWaWmWYWnWWWXXWWXYeWWWYWnWWWemWWWWW00Z/x//+/xx/xz/++l/ul//Yddvczz/z/r///x",
  "/l+////zlql/s+///t/////yxZ/xz////V000D601A3BC00"]
  { h with crossData := CrossOracleS29.cd_x64_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints :=
  let h := _decH #[
  "Y14435280808180824150520192H241A0A1101010A05050A2415050A0A05050C0544040448141D150D0402",
  "3C32390618180815060414282815082824043506180414E001E00100000000024759020006347CI5915301",
  "016UF47CIX2HTNV91A601017UF47CIX2HTNV9XC10700012CI472FE202005CI47X2HTNXSM3FEO503058YBFC",
  "I47X2HTNXSMY6OYE51E801018YBFCI47X2HTNXSMY6OYEV1E80100AY5EYBFCI47X2HTNXSMY6OYEVYFD19A01",
  "0B2CI471E201054ZBECI47ZH50400013ZBECI4703000G04002019J2348F2324020B8XH6338170317920B87",
  "2308XE23184228452284522845228452284X3228412284122840ggWeWkWicXXmWeWWWWcZWuWeaeWdmWauWY",
  "jempWWcy30XYeWWYWmWYaWnWamWWWWWWWWWWWWWW80onWmmeaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWW",
  "WWWWWWWYWYWWWWWWWWWW00d////+uz++/ltxz+zp+cy//x/x/k+xlt/z//+///tZrl/N0005601A3BC00"]
  { h with crossData := CrossOracleS29.cd_x64_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 24),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 312),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 8)]

@[expose] def hint_kissat_count_watches : x64Isa.Hints := _decH #[
  "M3145053202080C1A0206440105050664000505010601300110010000000032N2MA251202004S51052A510",
  "52lWZuaXvT0XWWWWYWWW00mWYWXXeW00YXWmeWWuK0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_assign_unit", [i64, i32], [.bool]), 312)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
