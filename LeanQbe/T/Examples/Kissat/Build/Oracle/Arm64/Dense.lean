module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS33

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.ge), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.slot 8 .w64), (.slot 9 .w64), (.slot 10 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "P403101013202031002042516050105030741160105050804074001800100000000000000033N269M02583",
  "0200756B6851052C5105216hWWsXXuT0aWWWWWmWW00YmWYmWeeW00YXWaYWWuO0X/we/wn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : armIsa.Hints :=
  let h := _decH #[
  "YP450615061506150615060506151104130605066A1B1C0C35061D0D011E130F050808072G49090708072G",
  "08070105050E050506050D0H0I08682J070K01050K0804190019090804160K07290619072806170K0K0K0K",
  "0K1K0504H0015001000000000000000034L5J6E03000334L5J6E03000134L5J6E03000234L5J6E03000424",
  "L5J02000244LX8AXDCXAB1K401015X8AXDCXAB4LXJK0500028X8AXDCXAB4LXJKXOEXLDXM108b000074LXJK",
  "XOEX8AXDCXABXLD0740009X8AXDCXAB4LXJKXOEXLDXM1XS5189b011794LXJKXOEYQHYRIYPDX8AXDCXAB1J9",
  "S1134X8AXDCXAB4L1K401135X8AXDCXAB4LZA519501006X8AXDCXAB4LZA5Z91186010106001023045FYN6A",
  "6I6868616562606H6863646H6B51ZWXmYXaWWWkWWWWWWiWdXmWYmWyrWWbgmWWYmWnYa10mWWmeWaWWWWaYWY",
  "WYWWeWmWWaYeWWWWaWWWWWWmWaWWW80eWWeaaYamXWYWWWWXWWamfWYYXaWYWWWWWWWaqeaYaem40eXWWmWaaW",
  "WWcWWWYWWWWZWWWWYWWWWWWWWWWWWWWWW00d/l/dlptxsXa/v////z//o/b/xxzt/x///////sdltxtk/N0000",
  "A2406789ABC00"]
  { h with crossData := CrossOracleS32.cd_arm_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_flush_large_watches_dedup", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400)]

@[expose] def hint_kissat_enter_dense_mode_extended : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 960)]

@[expose] def hint_kissat_enter_dense_mode_cong : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 960)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 960)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "N3506150605062305061803180608060605180413060506600150010000000000000005000000324JH5020",
  "00114J010001020250qeWWXWWeeXWY50mWW00YgaanXYeeeG000l////xZtszzxllkV00001200"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 64),
   (("kissat_watch_large_clauses", [i64], []), 208),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #[
  "N3506150605062305061803180608060605180413060506600150010000000000000005000000324JH5020",
  "00114J010001020250XemWWYWWmmYWY50XWWW00aqefYYammeG000/////sdljxxs+/kV00001200"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 64),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_watch_large_clauses", [i64], []), 208),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints :=
  let h := _decH #[
  "cS2L1M0M0L0N122O191P1J2808083Q0Q0QF711010900160N1R0S0R0809071T0U1V16040V08070069090708",
  "07110G0308070X00F0807160806080806081308000F4101010X0041X00X0032X00X0013101010X0041X00X",
  "0032X00X0013101010X0041X00X0032X00X0013101010X0041X00X0032X00X009010F074101010X0040907",
  "1X00X00309072X00X009070U08080V072303072803070908010F01000F011006000V0X00T0U0T0U4116010",
  "6010103260101390929082808070707073V010N2G0X10X20X0080T04072T13070T0S0F0T1S060S0U0R0R0R",
  "013116010601010326090929092908280807070757L001500100000000000000020000000745ALX1QD29MM",
  "JKP1S70100745ALX1QD29MMJKP1S70107CD245XSSALX1Q9MMJKPY9VY2TY3UY5V0CZW00009XTR45XSSALX1Q",
  "D29MMJKP2X0X290230ED245XSSALX1Q9MMJKPY9VY2TY3UY5VXTRYC03X0X28EZW0377CD245XSSALX1Q9MMJK",
  "PY9VY2TY3UY5V0CZW0003BXSS45ALX1QD29MMJKPY9VY2TY3U0BXW0001EXSS45ALX1QD29MMJKPY9VY2TY3UY",
  "5VZC8ZD019EZW0110EZC8D245ZD0XSSALX1Q9MMJKPY9VY2TY3UY5V19EiW0111FZC8D245ZD0XSSALX1Q9MMJ",
  "KPY9VY2TY3UY5VZF90FyW0002FZC8D245ZD0XSSALX1Q9MMJKPY9VY2TY3UY5VZF90FyW0002FZC8D245ZD0XS",
  "SALX1Q9MMJKPY9VY2TY3UY5VZF90FyW0002FZC8D245ZD0XSSALX1Q9MMJKPY9VY2TY3UY5VZF90FyW000IGXS",
  "S45ALX1QD29MMJKPcKX2dBX3dCX4cU8cT9dAX0d9Vd800Gae0002FXSS45ALX1QD29MMJKPcKX2dBX3dCX4cU8",
  "cT9dAX0d9V0Fae000EHXM045ALX1QD29MMJKPeKVfHX4fIReT8eSX0fGX3fFUfESXL90HYae0002FXM045ALX1",
  "QD29MMJKPeKVfHX4fIX5eT8eSX0fGX3fFU0Fae000J02043g1238D1239EX1G34F30533G31H32I35J36K3730",
  "2250542372L9342K6218342G32F4262H12I22J5Y2238M0239MK23AMB22180G34N30533G31H32I35J36O373",
  "02250542372LA342O6219342G32N4262H12I22J5X8L676K616761646962686A64626D66676F6A6B6A6B6A6",
  "B6A606G65636967606XQ6A696A6T6XQ6A686A6YrWWWiiYmiWWbiWYWWsWWZWWgmWWWiiYucWWYxWWeWWXmWWW",
  "WcWYWWyWWiYWkXmeXucXWdWuaWyWaWWXWWWWmWyWYoWeeW///Znrfq20aWWWWWWWWWWWWWWWWWWWeWemWWYaWW",
  "WWWWWWWWWWWYaXWYWeWeWeWeWWeWXWmWWaYWWWmeWWYXWWWmaXWXWaWYWWWWWWWWWWWWWWWWW00YWWYaeWWWWW",
  "maeWWeebWbWqeWWXYaeWWWWWeYaWWXXYWqXgaWaWamamWbWWmeWWYXWWWeaWWXWmWeeYWoWoYgXaWeqWmYmXWW",
  "WWWWYX00aWWWWWWWaWWWWWWWWWWWWWWWaWWWWWWWfWWWWWWWWWmWYWYWYiWmaYWdWmeWyYXWZmeaWiWWWWWWWW",
  "WWWiaWYWWWmWWWfnmWW00X/x//xtl///++/tl//llr/r+dZ//zxtl////llxt//zzx+tzZt/p/o/o//m/+/l//",
  "xz///lt//z+//llx+x+fvZyt/ct+dw/z//////xzV000B22400"]
  { h with crossData := CrossOracleS33.cd_arm_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "J2L350804050308030338051508040503080303200150010024J6L1520101020251L6uWWT0XWmmWWW00meW",
  "Wea00eWW00uxl/yjtV000022400"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 128)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints :=
  let h := _decH #[
  "ZK2H150F1L140503050303350818050405030503032I1A121E1P1L150D0C473X00R0X00F280U0U1H190909",
  "03072000010V160N110X22T0Q13071608060808060810130V064106080701010708071S0S0308072S0S080",
  "70Q08080008072M07160707080F180871000F0731070808080908071715031503F001500100000000126H4",
  "J132010036H4JBL183010614J010000AX5AXHCX3I4JXGDX72X9EXBPXDLXF51RA0100AX5AXHCX3I4JXGDX72",
  "X9EXBPXDLXF51RA0103EXRRX5AXHCX3I4JXGDY89Y4HY2UX72X9EXBPXDLXF51ME0100FY89XRRX5AXHCX3I4J",
  "XGDX72X9EY4HY2UXBPXDLXF5XQX02X2MFmW0205JYMX2YCMY89XRRX5AXHCX3I4JXGDX72X9EYPTYQQXBPXDLX",
  "F5XQX0Y4HY2U0JYaW0003KYMX2YCMY89XRRX5AXHCX3I4JXGDX72X9EY4HY2UXBPXDLXF5XQX0Z70YPTYQQ0Ks",
  "WW0001LYMX2YCMY89XRRX5AXHCX3I4JXGDX72X9EZ70YPTYQQXBPXDLXF5XQX0ZAVY4HY2U18LagW011CFXRRX",
  "5AXHCX3I4JXGDX72X9EXBPXDLXF5Y89aFMY4HY2U0F0000FXRRX5AXHCX3I4JXGDY89aFMY4HY2UX72X9EXBPX",
  "DLXF511F0100FXRRX5AXHCX3I4JXGDY89aFMY4HY2UX72X9EXBPXDLXF511F010102025TN6XE656363676167",
  "626F66686A686563696761696D656F606A646062606YaWWWWiWYrgmWWWXmWWWiWaWWWyWgWWWmavXWWYnmid",
  "ngreWWWZWWg50meWaWeWWWWWnWmXWWmWmWmXWWXWYWmYWWWWWWWeWWWWWYaYYWWWW00eaWYWbWWWWaeqeWmWeW",
  "fWfWoWemXWfXeWgWbWWaWeWWWWYXWWXWmG0nWaWmWWYYWWWmYWWaWaWeWiWWWWWWWuWYWenmaWWWWWWWWXWWW0",
  "0Zk/lt/v/m////pktl+//d/b/b+h/k/z/jzl/h/q//t/l///zZj//ns+V000082406789A00"]
  { h with crossData := CrossOracleS33.cd_arm_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 128)]

@[expose] def hint_kissat_forward_mark_removed_clause : armIsa.Hints := _decH #[
  "Y6302008161V18121100060F06490909071X00X0032X00X009390909071X00X0032X00X009390909071X00",
  "X0032X00X009390909071X00X0032X00X005090F074909090705071X00X00305072X00X005077000000015",
  "FVH8J2L1M015511105H8J2L1M0FV155G1136H8J2L1M0FVQ506XG0026H8J2L1M0FVQ506XG0026H8J2L1M0FV",
  "Q506XG0026H8J2L1M0FVQ506XG000F46C6K6A6A6A6A6A6A6A606F6563696iWaWZmWXmeZmiYWyZWmdWuaXuW",
  "XgoD0mWmWmWXWWaYWWXWmWWeaWWYXWWWmWW00eWfWfWWqWYXWWWmeWWaYWWXWmWgeWa00aWaWfmYWmeXuaYWkX",
  "WmZmeaWuWWWWC0ld/b/b/+Z/xz//+/l//tx//z+//Xl/tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_flush_large_watches_dedup", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_factor_flush_large", [i64], []), 64),
   (("kissat_watch_large_clauses", [i64], []), 208),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
