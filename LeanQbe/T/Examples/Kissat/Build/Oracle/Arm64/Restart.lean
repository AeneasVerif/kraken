module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS22

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X15)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : armIsa.Hints := _decH #[
  "X92001101203100412151617010118012121013901392003000000000A0A080820020903110002001004A0",
  "010001000000000000000314B101010054BL6N7J5H205000244BL6N7J51C4010144BL6UCN7154010044BL6",
  "UCN704000514B101010024BXMA2022020502001X120214203172021820214Y1511696B6aWWWWWaWWWWWWWX",
  "gnYH0XWWfWYWXWWWWWWYeWWW00mWamfWWWaWgYYXaWae40XWWWWWWWWWWWW00l+/xs/by/ttlhxwzt/tlN0eWW",
  "WWWWWWWWWW00050234500"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_restart : armIsa.Hints := _decH #[
  "XM2000113A031D041E12041F2G10000008200808100000085008030H10100000081F2G1000000820080810",
  "0000085008030H101000000850000000014B101010114B121010364BDAJEGDRGOF320I6G30764BDAJEGDXV",
  "GXSF320I6030102001526XU616XE616bWcWYWubqWgWiWaXmheqYXW10aWWWWWWWWWeWWXWWWWWmeY00YWYmXW",
  "gYWWaWbWYWqaWYWeaX00pWYWeWemmXcWaWmWnXWWWWW00lx/w/z/hx//t/r/x+tt/x/ltzV00001000"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 192)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "dN200110120310000022030A0800000E0E0200080022001020220312200020120310120J02020222100J0A",
  "040255171K1C000004000E0E21243011001A04080A0J220E010022020J24020J2H080E0G0I10000A08032A",
  "042L041A0A3D0D092F0954460J04080A2270080J300J1E0000040002020E0E02040014080830140C0J020C",
  "0J300010000C0004000002020J02200400020204020202020000000000000002020A0A0A0A0A1004000020",
  "011004030000000A0A080820020904000322002012021A0A0A02011A0A1202020A02020E0E080A0A2A0302",
  "0800000E050A000805130512030A0800000E0E0200080E10151505000002101000M0000000014B25610202",
  "14B101010454BYE5YG7YKCYIK1E5010134BYE5YG70300015YKCYE54BYIKYG716501016YKCYE54BYIKYG7Z1",
  "6060005AYKCYE54BYIKYG7Z16ZM2Z9AZCAZHE0As0007AYKCYE54BYIKYG7Z16ZM2a3GZS2a2E10AY0110DYKC",
  "YE54BYIKYG7Z16ZM2a3GZS2a2EaHLa4Ia0H10DY011544BYE5YG7YRE04000054BYE5YG7YREYKC105010274B",
  "YE5YG7YREYKCbEA2Y0l///////////VM107010434BYE5YG71C3010744Bd5CcT5cU604000124Bd5C0200002",
  "4Bd5C020002000000114B101010124BePA2022020524Bg3C152010224BgJ51E2010202001l22021XSE6562",
  "6161686X4616R636XC6XI6X96A626F6A676361606R6667636166616E65636161616161636161686E696C6N",
  "6062625A66261616C62616168636262636XaXaWWWWWWWWWWfWaraWWWWWmiaWWWWWWWXeWWYaWWYuWYWWWYWu",
  "WgrgeWWWWdWcyidWccWeXmWcWuXmWWmsZaWYrgqYoXegawYramWWWYYH0eWWWmmXWaaWWWWWWWWXWWWeWWWYWW",
  "WWeWWWeWqWWWWoaWWWXWWWWWWWWWWYYWmWWWWWYWWmWWWWWWWWWWWWmWWWWWWWW80fWWWfWWWWaWWWeeamYYWW",
  "WWWWWaWmWWaWWaXaWmqaWYWaWgWWWWfYWWWWmXXWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe40YWYW",
  "WqWWWqWXYZWXmWWWWWYWWcWeWWWYYWWWWWWWWWWeWWWaWWWeWWWWeWWWWZWYiaZeYYWWWWWYWeWmWWWWWWWWWW",
  "WWWeWWWeWWWWbWWeW00Z////x/bxx/by///p///jlo+hx+//////t+/x/t//pyt++tt/x/p/X////bv///+/zz",
  "/+++d/Xqb/l/lyixz/tlz///yl/dz///l//+/vl/lN0aWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW000602345600"]
  { h with crossData := CrossOracleS22.cd_arm_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
