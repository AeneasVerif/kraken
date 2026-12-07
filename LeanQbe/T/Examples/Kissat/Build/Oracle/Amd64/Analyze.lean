module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.r14, Reg64.rax, Reg64.rcx, Reg64.rbx, Reg64.rdx, Reg64.rdi, Reg64.r12,
  Reg64.r15, Reg64.rbp, Reg64.r13, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r13), (.gpr Reg64.r8),
  (.flag CondCode.le), (.gpr Reg64.r9), (.gpr Reg64.r14), (.flag CondCode.c), (.gpr Reg64.r15),
  (.gpr Reg64.rbx), (.gpr Reg64.r12), (.flag CondCode.l), (.gpr Reg64.rdi), (.slot 2 .w64),
  (.slot 5 .w64), (.slot 9 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 1 .w64),
  (.slot 3 .w64), (.slot 6 .w64), (.slot 4 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_failed_literal : x64Isa.Hints :=
  let h := _decH #[
  "e02021021313040504061718193A3121191B1C1314322303042D3E0E040D140113023303063122040D0F4F",
  "1G0D43020907001103030D2633030D141D232G0202030G03060G063122048122034F3352172G0404062102",
  "2202040D2F2733021103071D3C0D0C070D1E2F34010F0D02040406310F0D220F0D070D070F0D470F0D0302",
  "07070631220G0D074742072907001103030D2634040D131D162E1907001134040D131D713F3H020G0D0505",
  "16130603210407000809090B610301031221030373034G0D0G0D0G0D0G0D12221302211401042117100204",
  "000204000707090B02040B060409060004020004072D090B03010004037907001103030D2634040D131DX3",
  "0013001000000006C4IKJX9CX9KG560XDLX59M8XBMONX7B2F4CG203E4IKJX9CX9KG560XDLX59M8XBMONX7B",
  "Y2OXTE33FGEeWG353F4IKJX9CX9KG560XDLX59M8XBMONX7BY2OXTEY9G1FFuWG1054Z59Z70Z674I14401014",
  "Z59Z70Z674I0400025Z59Z70Z674IZG4050006E4IK7X9CX9KG560XD4X59M8XBMONX7Ba3Ga6G1FEaWG10464",
  "IKJX9CX9KG56023D6020014I01000054IKJX9KG5601P50100C4IKJX9CX9KG560X59X7BXDLM8XBMON4OF3QC",
  "0401F4IKJX9CX9KG560X59X7Bb7OXDLM8XBMONb8FbAQ2RGF0220F4IKJX9CX9KG560X59X7Bb7OXDLM8XBMON",
  "b8FbAQ13F0105F4IKJX9CX9KG560bORX59X7Bb7OXDLM8bPGXBMON2PQFaW0203F4Ic1PbORc2QKJX9CX9KG56",
  "0X59X7BXDLM8XBMON27DF0200E4Ic1PbORc2QKJX9KG560X59X7BXDLM8XBMON27DE0204Hc1P4IKJX9KG560b",
  "ORc2QcICXDLX59M8bPGcOEX7BXBMON2OFHae022J4eQ9eS0eR74I13401014eQ9eS0eR74I0400025eQ9eS0eR",
  "74If5305000354IfJEKJX9CX9K0500008fL9fN0fM7fJE4IKJX9CX9K13801019fL9fN0fM7fJE4IKJX9CX9Kf",
  "Q309000214I01000064IfJEK3KJX9CX9K1G60107E4IfJEKJX9CX9KgCGgFFh58h6OgO5gN5h40h37h240EXY0",
  "002D4IfJEKJX9CX9KgCGgFFh58h6OgO5gN5h40h370DXY000514I01000114I01000324IiL30200024kD9kF0",
  "kE74I13401014kD9kF0kE74I0400025kD9kF0kE74IkO305000XFX6237042351B2382123937224872325423",
  "13P2259D2231XF238244393325P224984393325O631413Z/////V36304120332K234552334843343634223",
  "7D2248J1F1819102315222297102315H1415122229417421531552332XC42152233230602260O230692260",
  "02260X22310X323062226032231Z62306322601nB6nWuamWmhpmWWXmWWWWquXcaumWWWZijoucaWZxWWufWW",
  "kulyXYXmmfmYaZWoWYWWWWxWXnuWWWjmWWZWdWWXumZoYdXmWWZWuWqWxWuyxWuyWWjmYaZWoWYWdmZiWcdWXX",
  "WyuvrgqvvwqXeD0YWeWmaWWWWWWWWWWWWWWWWWWWXXWWWWWWWWWWWWWWYaXWWWWWaWmWWWeeXWYWmWWWWWWWaa",
  "WWWeWYWYWaWWYWWWWWWWWaeWWWWWWWWWWWWWWWWWWWeXWYWmWWWaWWWmmWWeWWWWWWWWWWWWW00XWaWeYXWWWW",
  "WWWWWWWWXWaenXWmmmmWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWYYYYaWaWXYXaYeenaWaeaamWYbWqe",
  "WeWWWXXWWXXXabWWaWmXWeaWmYWWeeeeaaeXWYWWXYYWXWYG0eWWWWWWWWWWWWWaWWWWWWWWWWWWaWWWWWWWfW",
  "WWWWWWeWWWWWmWWmWWXWWWWWWWWXWWWeWWWWmWWWWXWWWypXmWZWmWWWWeWWWXWWaXWWaWWWWWWXWWWWWZmWaW",
  "WXWWXciWWWWWWWeWWW00d/y/t/lxz/////mZuapypz/tkzz+kkkl////llxt//zzx+e/+//v/lz//tp+/z/lt+",
  "/qx/hppxp/Z/uxutnlket/plps//xr+tl/l///zz//zzydn//p+/z/lt+/v//llllttWy/x//zxx/z/wV000A6",
  "47189A00"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_analyze_failed_literal }
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_update_smooth", [i64, i64], []), 96)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "XO41171F0D0F1G191C150144040D030D22030D2E030D2F06014404040D030D31030D22030D0D030D2E030D",
  "210907001103030D2634040D131D90000000174I5OI9GGA7M5KC1E701008A74IEFI9GG5OM5KC2E38020624",
  "I5O1E2010184I5OXDFI9GGA7M5KC2E38020A00000014YG9YI0YH74I13401014YG9YI0YH74I0400025YG9YI",
  "0YH74IYR3050003J231BYU2306022600emiYeWeWmZWWWuXuWcWaWuWuWiYrYJ0XWaWeYWWaYWYWmXWXWWXWmW",
  "mXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+lx/tz+/xy/ytb+h",
  "+h/s/d/b+h/l/lN000254718900"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints :=
  let h := _decH #[
  "aC311G170D071C1E151813140144040D030D22030D20030D2706014404040D030D31030D22030D0D030D20",
  "030D22211301032113030221033I30010D121D0I030D032104064303030D2311110303030D31220D044304",
  "163006000406350706243303030D31220D07440D0706090D0406030D2113031D1423030D0D130D21130D04",
  "032103030D062634040D131DN0000000194FHEFC9GL8J5JSNRPO1090100A9G4FD7HEFCL8J5JSNRPO203A02",
  "0694FFC9GHENRJ5JSL8PO1090101A4FXG7HEFC9GL8J5JSNRPO203A020B44FFC9GHE040000ANR9GJ5JSYGJ4",
  "FHEFCL8PO0A0000A4FFC9GHENRJ5JSYGJL8PO0A0002ANR9GJ5JSYGJ4FHEFCL8PO0A0000ANR9GJ5JSYGJ4FH",
  "EFCL8PO0A000664FYGJFC9GHEZJI060000CNR9GJ5JSYGJ4FZJIZMPHEFCL8PO249C0202ENR9GJ5JSYGJ4FZJ",
  "IZMPZT9HEFCZS4L8PO13E0111CNR9GJSYGJ4FZJIZMPHEFCL8POZT90C0000E4FHEFC9GL8NRJ5JSYGJZJIZMP",
  "ZT9POa730EeW0009E4FHEFC9GL8bB5NRJSYGJZJIZMPZT9b30PO274EaW0221F4FHEFC9GL8bB5NRJSYGJZJIZ",
  "MPZT9b30PObF40FqW000944FFC9GHE04000144FFC9GHE04000064FYG7YGJFC9GHE136010444FFC9GHE0400",
  "014FC9GHE4F13401045FC9GHE4FdK305000902046F230964313342Z0232BX92336K2332C2254XE2251Y422",
  "901hB51nWugWWoXWuYWcWaecWWWWcuWuyXuXiWdYZiWikWYXmcWcWWWWzvmmiWmieXmWWiWyWZWYWiWiWcXgrY",
  "J0YWeWWWYWWYXWeWWWWnXYYaWWoYXWWWXXWeWWfXWmemaWWmWWWWWWWXWaXWXWXWeWmWmWWmeWeWmWWWWW00XW",
  "aWmbXWWXWmbWXWWemnXYWWfXWmWeWmmaWWammeaeYWaeWYegWWaWmYWnWmWoamfWfWYeaWamfWaWWW40eWWWWe",
  "WWWWYWWWWWWWWWeWWaWyXWiZWWaWWYWWWmYWWWWWWiuWWWWWWWWmWWWWaWXWWWaWWWYWWWW00Zy/t+/rz/dz+/",
  "r/z//k+yzv//jz+//l+k/p//s+/ltlx/tk/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN0005647189A00"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_analyze_reason_side_literals }
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints :=
  let h := _decH #[
  "Z323141C0CC11G12020212120202221213022114010421171002040002040007070I0902040906040I0600",
  "04020004072D0I0903010004031222210219100I1103030D2637070D141D120D31130D110003040D040204",
  "14110D120203040D040633130D22G00130010000000000000000000000044F6S8OBC1G4010824FX5G02000",
  "434FX5GXB303000224FX5G0200011YUG0100022YUG4F0200015Z69Z9IZ80YUG4F14501015Z69Z9IZ80YUG4",
  "F0500026Z69Z9IZ80YUG4FZI406000454F6S8OQGBC05000154F6S8OQGBC0500015QG4F6S8OBC0500070204",
  "6J4313302L2072YG2072ZL223102250422300XnWWXXuWWeXYWXXWsWmaecXaWaqWieYWWWiWWWWbcWfnaaWYW",
  "Wl/yL0aWaWWWWWXWWWWWWWeWmYWaWWWWWWWWWWWWWWWWWWWWWWXWWWWWWW00YWYWWXYYmoWWWaXWbWeXWYWmeW",
  "ammaWWWWWWWWWeXYaeerarWmWW00umWWWWWWWWWWWWWYWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWW00d/x/x//yx",
  "u+x/Zxtz/r/dz/x+/l/s+/t/yW+Xa/a/lzxtlkXsX+///V0002347100"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_analyze_core }
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 424),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 632),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_analyze_reason_side_literals", [i64], []), 128),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_learn_clause", [i64, i64], [i64]), 1288),
   (("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 80),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 272),
   (("kissat_analyze_failed_literal", [i64], [i64]), 392)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "332224220013001000000001A23060tauXJ080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1336),
   (("kissat_decision_rate_update", [i64], []), 80)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 424),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 632),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 480),
   (("kissat_learn_clause", [i64, i64], [i64]), 1288),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 80),
   (("kissat_decision_rate_update", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
