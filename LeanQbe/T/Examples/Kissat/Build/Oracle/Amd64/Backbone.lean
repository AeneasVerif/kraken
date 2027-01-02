module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS28

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.r12, Reg64.rbp, Reg64.rdx, Reg64.rdi, Reg64.rax, Reg64.rcx, Reg64.rsi,
  Reg64.r9, Reg64.r8, Reg64.r14, Reg64.r15, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.r12), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.rax),
  (.flag CondCode.c), (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.r13), (.gpr Reg64.r14),
  (.flag CondCode.l), (.gpr Reg64.rbp), (.slot 3 .w64), (.slot 4 .w64), (.slot 5 .w64),
  (.slot 7 .w64), (.slot 6 .w64), (.slot 0 .w64), (.slot 1 .w64), (.flag CondCode.g),
  (.flag CondCode.nc), (.vec RegMm.mm0), (.vec RegMm.mm1), (.slot 2 .w64), (.slot 10 .w64),
  (.slot 8 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 9 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_schedule_backbone_candidates : x64Isa.Hints := _decH #[
  "X12011121304740526140725084407250508290A240464072616270836270708190A90018001004C381A26",
  "0287402004C381A2603879403015C381A260G9287502026C381A260G9M528760203018001014C381A26028",
  "9402015C381A260XL918501026C381A260XL9XR718601004X06C6X26B6Xnmunm+WWWicZXZXyYL0eWaWYaYW",
  "XYWWWWWeaWW00aWYWXYXWanWWeWYaYWe00mWeWWYWWWaWXWWWaW00dp/x/zxz/sy//l/xtx/lV000020100"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : x64Isa.Hints := _decH #[
  "S3912045807540B1408140803210A26060404370331141B010601080A600000000379925023B3020037992",
  "5033B1303014799250D123B40205379925018301014799250XA80400001Q51YbvmWWWoZyu50XWWmWWWYWWe",
  "WW00mWeWXgnWWaWWG0umWWYWWie00Z+k/l/zWyvtt/+V00001000"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4B11190A132929290A232929290A2000000015684750A18B19501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV0000000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XN4C0C1513191D111E19288A4800080B390930000008080A31160901010A2F06170A0727476A090A091909",
  "0909141418140847180809091A80019001000000000B426GHDFHQID3B59CLEJ1JJ2K0B0201DX9L426GHDFH",
  "QID3B59CLEJJX4KXGM19D0100GX9LJJHD42X4KXGMXM06GXBNXO8FHQID3B59CLE19Gm0102HY09X9LJJHD42X",
  "4KXGMXM06GXBNXO8FHQID3B59CLE0HXW0007EX9L426GHDFHQID3B59CLEJ1JJX4KZ290E0000DX9L426GHDFH",
  "QID3B59CLEJJX4KZ290D000H04023004F2335F6343356375E23675230512318X12284122839225122257L4",
  "32930504292250F2265322650227732276323750YWnyoeaWWWbcvkiXWuWsWZpmud/jgr90eaWWWWWeeYWWWW",
  "WWWWWWWW00aWWWWmeWaYWWWWWabXXWaWWWWeWWWW00mWiWWWuWWWWeYaWWWWYWfnWeWWWWW00lt//z+/l/px//",
  "///tnzz/t////l////V0008601AB2C00"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_backbone_analyze : x64Isa.Hints := _decH #[
  "X159171B111305460E4606390A10290936280616080809340A1A2A3909231A08080850018001136H342F1D",
  "BI5OE186XG1107H342F1I5OEB7DB197O1007H342F1I5OEB7DB197O1074XU842F1DB1341101020040YiueWW",
  "XuaikiXgZu+gL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeWWWWeWaWaWWWmaW00d/p/+/t+x/j+/",
  "/t+tz//V0000301A00"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : x64Isa.Hints :=
  let h := _decH #[
  "ZJ4919091D181110171213643G090A2E073O0F1601010A0929313920111903010A102020210A06010A204F",
  "06001A03133E311A2B0A2B0A292909442B1A095401011A4A080P0A0707080B0P0000080P0P000P080P6Q1R",
  "19010P0A6809010A1441083O290A075401011A1708010A102121210A1101F065CN28S45LHDD4I91360400D",
  "N25CLHF8FJ458S6TJUHKDDPVBX03IB7D0307JX1IXA7N25CLHF8FJ458S6TJUHKDDX2BX9EPVBX0Y6X1XIL0Ja",
  "mW0000MX1IXA7N25CLHF8FJ458S6TJUHKDDX2BX9EPVBX0Y6X1XILX4GY83Y7911MamW0103JX2BXA75CN28S4",
  "5LHDDF8FJ6TJUHKPVBX0YO1XI9XILY6X11IJfWW0102GYTIX2BXA7N25CLHF8FJ458S6TJUHKDDPVBX00G0006",
  "FX1IXA7N25CLHF8FJ458S6TJUHKDDPVBX01BF0103745aNIaQ38SLHN2DD10701008aQ35CN28S45LHDDaNI29",
  "180205AaO9aP1aQ35CN28S45LHDDaNI0A00029aQ35CN2bB88S45LHDDaNI29190204445aNIaQ38S19401019",
  "8S45c50LBLHN2DDaNIaQ3289902044d0945aNIaQ30400008d0945aNIaQ38B8Sd28d17118010S040B701422",
  "325423A3H2334041503450E3C93873763533B5180348K2366F226722258243043185225212395462402352",
  "8106240235281H2256322744229C12347E22999225722298243183041428124006281240235F2281122402",
  "2235X522731XU6XYWvsWWXZyWvvmWXyWYhuWWWWWWWYduWu+ZZWiXmWZfvWmdZWWZcuWXecppWXXvmW/rgr50e",
  "WWWWeWWeWWWYWWgWWWWWeaXaemWWmYWWWaWmWWWWWWWWWfXWWWWWWWWWWWWWaWWWWW00aWWXWaWWaYWXXWWbWW",
  "WmfaYWoaeWWeXWWWYWeWmWWWXXeWammWWaWWWWWXYgWYXWWWW00eoWWWWiWeemWWqWWXeWaYmaWWWWuWecXXWa",
  "WmWXWeWWXXWWXYeWWWYWnWWWemWWWWW00d/t//z/tt/tx/zy//m//+/bnv+ftll/lz///x/l+////zzl/s+///",
  "t/////yxZ/xz////V000D601AB2C00"]
  { h with crossData := CrossOracleS28.cd_x64_kissat_backbone_round }
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 128),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints :=
  let h := _decH #[
  "XS4439260606160624190928122C24170711010107090907241909070709090P0944040446141E190E0400",
  "3P30320A161606190A04142626262624160DD001D001000000000000000024552020006345CI5219301016",
  "UG45CIX2CTSV217601017UG45CIX2CTSV2XC10700012CI452GD202002CI451G201005CI45X2CTSXSH3GDN5",
  "03058YBGCI45X2CTSXSHY6NYE91D801018YBGCI45X2CTSXSHY6NYEM1D80100AY5DYBGCI45X2CTSXSHY6NYE",
  "MYFE12A010H04007014J2345F232302025XH63351603169202572305XE2315422545225452254522545225",
  "4422542225412254122540icZXmWeWWWWcZWuWeaeWdmWauWYjempWWcy30XYeWWYWmWYaWnWamWWWWWWWWWWW",
  "WWW80meaYXWnaWqnWWYWYWemoeWWXWWWmWWagbeW40XWWWWWWWWWYWYWWWWWWWWWW00X//++/ltxz+zp+cy//x",
  "/x/k+xlt/z//+///tZrl/N0005601AB2C00"]
  { h with crossData := CrossOracleS28.cd_x64_kissat_binary_clauses_backbone }
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 24),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 288),
   (("kissat_assign_unit", [i64, i32], [.bool]), 248),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 8),
   (("kissat_flush_trail", [i64], [i64]), 1080)]

@[expose] def hint_kissat_count_watches : x64Isa.Hints := _decH #[
  "M3149093000060P17000A440109090A64080909010A01300110010000000032N0M7291202004S51052A510",
  "52lWZuaXvT0XWWWWYWWW00mWYWXXeW00YXWmeWWuK0d+u/wdyyl/V0000000"]
@[expose] def ext_kissat_count_watches : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone, hint_kissat_count_watches]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_assign_unit", [i64, i32], [.bool]), 248),
   (("kissat_flush_trail", [i64], [i64]), 1080)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
