module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 1 .w64),
  (.slot 2 .w64), (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : armIsa.Hints := _decH #[
  "X92001101203100415161012010117012121013801382003000000000505070722060803110200021004A0",
  "01000100000000000000031491010100649LAN2NBJ6H5060002449LANBJ61C40101449LAUCNB1040100549",
  "LAUCN2NB0500051491210100249XM52262020A02001L232202311522213230304041230522224230112041",
  "820414Y1511696B6aWWWWWaWWWWWWWXgnYH0XWWfWYWXWWWWWWYeWWW00mWamfWWWaWgYYXaWae40XWWWWWWWW",
  "WWWW00l+/xs/by/ttlhxwzt/tlN0eWWWWWWWWWWWW00320400"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_restart : armIsa.Hints := _decH #[
  "XK2000113D0315041E12041F2G10000007200707160606075607030H360606071F2G100000072007071606",
  "06075607030H3606060750000000014910101011491210103649DDJEG5RGOF326I6G307649DDJEG5XVGXSF",
  "326I6030102001326XU6XG6dWcWYWubqWkWiWaXmheqYXW10aWWWWWWWWWeWWXWWWWWmeY00YWYmXWgYWWaWbW",
  "YWqaWYWeaX00pWYWeWemmXcWaWmWnXWWWWW00lx/w/z/hx//t/r/x+tt/x/ltzV00001000"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 192)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "dN200110120310000022030607000005050200070022001020220312200020120310120J02020222100J06",
  "0402591K1L150000040000002124321102160407060J2E0D010E22020J24020J2H070F0G0M16060D07032D",
  "042N041E0E3D0D082I0854400J040712027206070J320J10020204020606000006040014070730140L0J02",
  "0L0J30001000090004000002020J0220040002020402020202000000000000000202060606060610040030",
  "01100403000000060607072002080400032200201202160606020116061202020602020505070606260302",
  "070000050L0600070L130L120306070000050502000705101L1L0L000002101000M0000000014C2LK10202",
  "14C101010454CYE9YGKYK5YIL105010134CYE9YGK0300015YK5YE94CYILYGK10501016YK5YE94CYILYGKZ1",
  "0060005AYK5YE94CYILYGKZ10ZM2Z96ZC6ZHD0As0007AYK5YE94CYILYGKZ10ZM2a3GZS2a2F16AY0110DYK5",
  "YE94CYILYGKZ10ZM2a3GZS2a2FaHNa4Ma0H16DY011544CYE9YGKYR004000054CYE9YGKYR0YK5125010054C",
  "YE9YGKYR0YK5165010634CYE9YGK1L3010744Cd59cTLcUK04000114C01000014C010002000000114C10101",
  "0124CeP62022020524Cg391L2010224CgJL152010C02041dA4305311042502110430531104250211043053",
  "110425021104305311042502110430531104250211dE2001XRE65626161686X4616R636XC6XI6X96C6F606",
  "A676361606R6667636166616E656361616161616361616N696C6N6062625A66261616C6261616863626263",
  "6XaXaWWWWWWWWWWfWaraWWWWWmkaWWWWWWWXeWWYaWWYuWYWWWYWuWbgrWWWWWdWcyidWccWeXmWcWuXmWWmsZ",
  "aWYrgqYoXegawYramWWWYYH0eWWWmmXWaaWWWWWWWWXWWWeWWeYWWWWeWWWeWmWWWWYaWWWXWWWWWWWWWWYYWm",
  "WWWWWYWWmWWWWWWWWWWWWmWWWWWWWW80fWWWfWWWWaWWWeeamYYWWWWWWWaWmWWaWWaXaWmqaWYWaWgWWWWfYW",
  "WWWmXXWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe40YWYWWqWWWqWXYZWXmWWWWWYWWcWeWWWYYWWWW",
  "WWWWWWeWWWaWWWeXWWWaWWWWZWYiaZeYYWWWWWYWeWmWWWWWWWWWWWWWeWWWeWWWWbWWeW00Z////x/bxx/by/",
  "//p///jlo+hx+//////t+/x/t//pyt++tt/x/p/X////bv///+/zz/+++d/Xqb/l/lyixz/tlz///yl/dz///l",
  "//+/vl/lN0aWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWW0024046700"]
  { h with crossData := CrossOracleS21.cd_arm_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("f64u_log10_u64", [i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
