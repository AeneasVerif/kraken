module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS30

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.r12, Reg64.rbp, Reg64.rdx, Reg64.rdi, Reg64.rax, Reg64.r8, Reg64.rcx,
  Reg64.rsi, Reg64.r9, Reg64.r14, Reg64.r15, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.r12), (.flag CondCode.z), (.gpr Reg64.rbx),
  (.gpr Reg64.rdi), (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.flag CondCode.l), (.gpr Reg64.rbp), (.slot 3 .w64), (.slot 6 .w64), (.slot 7 .w64),
  (.slot 5 .w64), (.slot 2 .w64), (.slot 0 .w64), (.slot 1 .w64), (.slot 4 .w64),
  (.flag CondCode.g), (.flag CondCode.nc), (.vec RegMm.mm0), (.vec RegMm.mm1), (.slot 9 .w64),
  (.slot 8 .w64), (.slot 11 .w64), (.slot 10 .w64)]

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
  "X0311904500A5405060B14001400030506280804043A03301405061B0008000506400000000352719923B3",
  "0200352719933B530307352719915301001U51eXkiWWWfWZyu50YWXWWWWWmWYWWW00XWWoWWgqeWXaWWG0ca",
  "WWXWWWie00dyx+h//edaxyt/+V00001000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4B111506132525250623252525062000000015604A52A18B15501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XQ4C0C1D1511101A171523864E020E0E3000320202050506311805010106062F08061A06060A2A4A462506",
  "051505050E141415140541150501011670015001000000000C496GH0HHFIQJDKBD9CL7JAJL2M2C0201EX9N",
  "496GHHFIQJDKBD9CL7JAJLX4MXG015E0100IX9NJAJLHH49X4MXG0XM26GXBEXOOFBFIQJDKBD9CL715IXW010",
  "CEX9N496GHHFIQJDKBD9CL7JAJLX4MZ5E0E0000EX9N496GHHFIQJDKBD9CL7JAJLX4MZ5E0E000C04023004F",
  "2355FA376324333367305E231872345XA42672951426429632263B2250X7227032281323070malaoXWWWqZ",
  "itcWYWcWWsWZpmud/jgr90YWWWWWWWYWWmWWWYWeWeWWWWWWWWWWWW00XWWWWaYWXWWeWWWXebebXWaWWWWeWW",
  "WW00aWZWWWcWWWWaXYWWWWWWYWfnWeWWWWW00Zz///ltx/y//l///zlqlqj/t////l////V0008601AB2C00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : x64Isa.Hints := _decH #[
  "X1551A1B111307480D4808350612250538200818000005340616263505231600000050010001136H349F1D",
  "BI7OD106XG1107H349F1I7ODBADB157O1007H349F1I7ODBADB157O1074XU049F1DB1341101020040YiueWW",
  "XuaikiXgZu+gL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeWWWWeWaWaWWWmaW00d/p/+/t+x/j+/",
  "/t+tz//V0000301A00"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : x64Isa.Hints :=
  let h := _decH #[
  "ZM4B15051E11121A13191D643G05062D013P0F180002060A2A32322210100A02061322222206080A06224F",
  "080602160605133D3A16250625062525024406250602540A0A1646000Q060A0A00030Q0202000Q0Q020Q00",
  "0Q6R1S15010Q06600501061441003P25060A540101161A00010612212121061101D075CN98B8L47LHDE4O5",
  "1D70400DN95CLHFK478B8L6TJUHJDEPVBX03ON1D0307JX1OXA1N95CLHFK478B8L6TJUHJDEX2NX9DPVBX0Y6",
  "5XII0JamW0000MX1OXA1N95CLHFK478B8L6TJUHJDEX2NX9DPVBX0Y65XIIX4GY8AY7012MamW0103JX2NXA1N",
  "95CLHFK478B8L6TJUHJDEPVBX0YOAXI0XIIY651OJfWW010E847aPOaSD8B8LLHN9DE12801009aSD5CN98B8L",
  "47LHDEaPO25190205BaQ5aR1aSD5CN98B8L47LHDEaPO0B0002AaSD5CN9bD08B8L47LHDEaPO251A0204547a",
  "POaSD8B8L1550101A8B8L47c72L3LHN9DEaPOaSD205A02044d2547aPOaSD0400008d2547aPOaSD8B8Ld40d",
  "3A118010X3040B8014P4336329041503450I3BA3843783573A5393120342312X2225512287222482436330",
  "7522926427029204270292H2236322844226B12348S2255122372226822307142702920227012292022923",
  "225142315222511227012292042923152225142251722557223142315A22531XU6aeZcuWWalmZdcWWdmWfl",
  "WWWWWWWWe/WcW+ZZWiXmWcpoWaWdZWWZcuWXecppWXXvmW/rgr50XWWWWXWWXWWWWeWXeWWWWXWmanYWWYWeWW",
  "WaWmWWWWWWWWWWfXWWWWWWWWWWWWWaWWWWW00mWWaWmWWmeWaaWWqWWYXameYenWWXWbWWWYWeWmWWWXebeWam",
  "mWWaWWWWWXYgWYXWWWW00XYeWWWXmXXYWWYmWWbWWmgWmWWWZWYWcXXWaWmWYWnWWWXXWWXYeWWWYWnWWWemWW",
  "WWW00/+///t++/+/l/tp/+Z//xysddvczz/z/r///x/l+////zlql/s+///t/////yxZ/xz////V000C601AB2",
  "C00"]
  { h with crossData := CrossOracleS30.cd_x64_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints :=
  let h := _decH #[
  "XS4435280808180824150520192C241A0A1101010A05050A2415050A0A05050Q0544040448141D150D0402",
  "3Q323906181808150604142828282824180ED001E001000000000000000024759020006347CO5915301016",
  "UG47COX2CTLV91A601017UG47COX2CTLV9XC10700012CO472GE202002CO471G201005CO47X2CTLXSH3GEN5",
  "03058YBGCO47X2CTLXSHY6NYE51E801018YBGCO47X2CTLXSHY6NYEM1E80100AY5EYBGCO47X2CTLXSHY6NYE",
  "MYFD19A010H04008014J2345F232302025XH63351703179202572305XE2315422545225452254522545225",
  "4422542225412254122540icZXmWeWWWWcZWuWeaeWdmWauWYjempWWcy30XYeWWYWmWYaWnWamWWWWWWWWWWW",
  "WWW80meaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWWWWWWWWWYWYWWWWWWWWWW00X//++/ltxz+zp+cy//x",
  "/x/k+xlt/z//+///tZrl/N0005601AB2C00"]
  { h with crossData := CrossOracleS30.cd_x64_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 24),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 264),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 8),
   (("kissat_flush_trail", [i64], [i64]), 1096)]

@[expose] def hint_kissat_count_watches : x64Isa.Hints := _decH #[
  "M3145053202080Q1A0206440105050664000505010601300110010000000032N2MA251202004S51052A510",
  "52lWZuaXvT0XWWWWYWWW00mWYWXXeW00YXWmeWWuK0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_assign_unit", [i64, i32], [.bool]), 264),
   (("kissat_flush_trail", [i64], [i64]), 1096)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
