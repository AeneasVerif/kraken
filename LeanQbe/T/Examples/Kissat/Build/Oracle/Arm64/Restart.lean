module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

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
  "gYWWaWbWYWqaWYWeaX00nWYWeWemmXYWaWmWnXWWWWW00lx/w/z/hx//t/r/x+tt/x/ltzV00001000"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128),
   (("kissat_next_decision_variable", [i64], [i64]), 80),
   (("kissat_backtrack", [i64, i64], []), 160)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "dK20011012031000002203090700000E0E0200070022001020220312200020120310120J02020222100J09",
  "0402561K1L15000004000E0E2124301100190407090J220E010022020J24020J2H070E0G0I100009070329",
  "042M0419093D0D082F08544C0J0407092270070J300J1E0000040002020E0E0204001407301402050J3000",
  "1000050004000002020J022004000202040202020200000000000000020209090909091004000020011004",
  "03000000090907072002080400032200201202190909020119091202020902020E0E070909290302070000",
  "0E060900070613061203090700000E0E0200070E10161606000002101000O0000000014A26C1020214A101",
  "010454AYGKYE6YK5YIL1E5010134AYGKYE60300015YK5YE64AYILYGK1C501016YK5YE64AYILYGKZ1C06000",
  "5AYK5YE64AYILYGKZ1CZM2Z99ZC9ZHE0As0007AYK5YE64AYILYGKZ1CZM2a3GZS2a2E10AY0110DYK5YE64AY",
  "ILYGKZ1CZM2a3GZS2a2EaHMa4Ia0H10DY011544AYGKYE6YRE04000054AYGKYE6YREYK5105010274AYGKYE6",
  "YREYK5bE92Y0l///////////VN107010434AYGKYE6153010134AYGKYE603000244AYGKYE6cH504000244Ad",
  "25cQ6cRC04000124Ad2502000024Ad25020002000000114A101010124AeM92022020524Ag05162010224Ag",
  "G61E2010202001kT2041XRE65626161686X4616R636XC6XI6X96A626F6A676361606T67636166616E65636",
  "161616161636161686E696C6N6062625A66261616C62616168636262636XaXaWWWWWWWWWWfWaraWWWWWmia",
  "WWWWWWWXeWWYaWWsWYWWWYWuWgrgeWWWWdWcyidWccWeXmWcWuXmWWmsZaWYrgqYoXegawYramWWWYYH0eWWWm",
  "mXWaaWWWWWWWWWWWWWWWeWWeeeWWWeWqWWWWoaWWWXWWWWWWWWWWYYWmWWWWWYWWmWWWWWWWWWWWWmWWWWWWWW",
  "80fWWWfWWWWaWWWeeamYYWWWWWWWaWmWWaWWaXWaaaWYWaWgWWWWfYWWWWmXXWWmmqWeXXWeWeXXYXWaeXWWWW",
  "WWWXWWWeWWWWYeWe40YWYWWrWWWrWXYZWXmWWWWWYWWaWiWWWZYWWWWWWWWWoWYWcWWWeWWWWeWWWWZWYiaZeY",
  "YWWWWWYWeWmWWWmWaWWWWWWWeWWWeWWWWbeWeW00Z////x/bxx/by///p///jlo+hx+//////t+/x/t//pz/tt",
  "t/x/p/X////bv///+/zz/+++d/Xqb/l/lyixz/tlz///yl/dz///l//+/vl/lN0aWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW000604536700"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_switch_search_mode }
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
   (("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("kissat_bubble_down", [i64, i32], []), 0),
   (("kissat_push_heap", [i64, i32], []), 0),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
