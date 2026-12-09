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
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X15)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : armIsa.Hints := _decH #[
  "XA200110120310041215101601011701212101380001002003000000000909070720020803110002001004",
  "A0010001000000000000000314A101010054ALBN6J5H205000244ALBN6J51C4010144ALBUCN6154010134A",
  "N6X1503000314A101010024AXK92022020602001M2301522204203142041720514XT511696B6eWWWWWeWWW",
  "WWWXgnYH0YWWoWaWYWWWWWYeWWW00XWWfWoWWWWgYYXaWae40YWWWWWWWWWWW00/z/tj+hv/llhxwzt/tlN0mW",
  "WWWWWWWWWW0014045300"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_restart : armIsa.Hints := _decH #[
  "XM20001139031D041E12041F2G10000007200707100000075007030H10100000071F2G1000000720070710",
  "0000075007030H101000000750000000014A101010114A121010364AD9JEGDRGOF320I6G30764AD9JEGDXV",
  "GXSF320I6030102001526XU616XE616bWcWYWubqWgWiWaXmheqYXW10aWWWWWWWWWeWWXWWWWWmeY00YWYmXW",
  "gYWWaWbWYWqaWYWeaX00pWYWeWemmXcWaWmWnXWWWWW00lx/w/z/hx//t/r/x+tt/x/ltzV00001000"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 192)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "dN20011012031000002203090700000E0E0200070022001020220312200020120310120J02020222100J09",
  "0402561K1L15000004000E0E2124301100190407090J220E010022020J24020J2H070E0G0I100009070329",
  "042M0419093D0D082F08544C0J0407092270070J300J1E0000040002020E0E0204001407073014050J0205",
  "0J30001000050004000002020J022004000202040202020200000000000000020209090909091004000020",
  "01100403000000090907072002080400032200201202190909020119091202020902020E0E070909290302",
  "0700000E060900070613061203090700000E0E0200070E10161606000002101000M0000000014A26C10202",
  "14A101010454AYE6YGKYK5YIL1E5010134AYE6YGK0300015YK5YE64AYILYGK1C501016YK5YE64AYILYGKZ1",
  "C060005AYK5YE64AYILYGKZ1CZM2Z99ZC9ZHE0As0007AYK5YE64AYILYGKZ1CZM2a3GZS2a2E10AY0110DYK5",
  "YE64AYILYGKZ1CZM2a3GZS2a2EaHMa4Ia0H10DY011544AYE6YGKYRE04000054AYE6YGKYREYK5105010274A",
  "YE6YGKYREYK5bE92Y0l///////////VN107010434AYE6YGK153010744Ad55cT6cUC04000124Ad550200002",
  "4Ad55020002000000114A101010134AeP92Y01N2023020524Ag35162010224AgJ61E2010202001l22041XS",
  "E65626161686X4616R636XC6XI6X96A626F6A676361606R6667636166616E65636161616161636161686E6",
  "96C6N6062625A66261616C62616168636262636XaXaWWWWWWWWWWfWaraWWWWWmiaWWWWWWWXeWWYaWWYuWYW",
  "WWYWuWgrgeWWWWdWcyidWccWeXmWcWuXmWWmsZaWYrgqYoXegawYramWWWYYH0eWWWmmXWaaWWWWWWWWXWWWeW",
  "WWYWWWWeWWWeWqWWWWoaWWWXWWWWWWWWWWYYWmWWWWWYWWmWWWWWWWWWWWWmWWWWWWWW80fWWWfWWWWaWWWeea",
  "mYYWWWWWWWaWmWWaWWaXaWmqaWYWaWgWWWWfYWWWWmXXWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe4",
  "0YWYWWrWWWrWXYZWXmWWWWWYWWcWiWWWZYWWWWWWWWWYeWYWcWWWeWWWWeWWWWZWYiaZeYYWWWWWYWeWmWWWmW",
  "aWWWWWWWeWWWeWWWWbeWeW00Z////x/bxx/by///p///jlo+hx+//////t+/x/t//pyt++tt/x/p/X////bv//",
  "/+/zz/+++d/Xqb/l/lyixz/tlz///yl/dz///l//+/vl/lN0aWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW000604536700"]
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
