module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS31
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rdx, Reg64.rbx, Reg64.rsi, Reg64.r15, Reg64.rdi, Reg64.rax, Reg64.rcx,
  Reg64.r14, Reg64.rbp, Reg64.r13, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.z), (.gpr Reg64.rdi),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rbp),
  (.gpr Reg64.rbx), (.gpr Reg64.r12), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.slot 1 .w64), (.slot 3 .w64), (.slot 2 .w64),
  (.slot 0 .w64), (.flag CondCode.ge), (.gpr Reg64.r9), (.flag CondCode.l), (.vec RegMm.mm0),
  (.slot 6 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 5 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "M404101320203140205460001010305660701010005054001000100000000000000033N268M4210302004Q",
  "51052C51052lWW+XXvT0aWWWWWmWW00YmWYmWeeW00YXWaYWWuK0X/we/wn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : x64Isa.Hints :=
  let h := _decH #[
  "YC5626261619111101561A0A043B130C3101052D113808052D0105070018310101053348050401010B0101",
  "06011E00273F372F050F07010F000568080005160F0536180536150F0F0F0F0F1F15I00110010000000000",
  "00000034G5A6B03000424G5A02000244GJ9OHLI1F401015J9OHLI4GVF0500028J9X1A4GVFX6BX24OHLI08X",
  "G00074GVFX6BX1AJ9OHLI0740009J9X1A4GVFX6BX24O0OHLI119XG112AJ9X1A4GVFX6BX24O0OHLIXJ10AnG",
  "0038J9OHLI4GVFX6BX1AX2408b0000AY07J9Y10X1A4GVFX6BX24OHLI18Ac0110BY07J9Y10X1A4GVFX6BX24",
  "OHLIY280BXc000494GVJX6BYUEYVKX1AJ9OHLI1F9C1134J9OHLI4G1F401035J9OHLI4GZH118501006J9OHL",
  "I4GZH1ZG7106010806001023045U2336A231612263YV22630230742328D22821cF51YWWZmXuXW/mWWXuWvW",
  "WWWlZmdWWZWyZWyXkWdvgWWci30eWWeaWYWWWWWmeWaWXWWeWeaWWeWeWWeXaWWWWWeWWW80aWWaYYXYeWaWeW",
  "WWWWmWaWaYWWaaaWaaWoWWeWWWYem40aWmWeWYimWWWuWeWXWWXWmZWWWWiWWeWceWWWWWWW00d/t/ptvxzxW/",
  "p/d////+//p/tx//ptt/tt+x//l///xk/N0004620849A00"]
  { h with crossData := CrossOracleS31.cd_x64_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_flush_large_watches_dedup", [i64], []), 280),
   (("kissat_flush_binary_watches_impl", [i64], []), 328),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616)]

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1176)]

@[expose] def hint_kissat_enter_dense_mode_cong : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1176)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1176)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "B4626162316232616010301400110010000000000000000000000202025X120760uvXacD0mWW00XXYeeeG0",
  "00l/uzzxllkV00001200"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_flush_trail", [i64], [i64]), 1080)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #[
  "B4626162316232616010301400110010000000000000000000000202025X220760XnoYecD0XWWW00YYamme",
  "G000//nxxs+/kV00001200"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_flush_trail", [i64], [i64]), 1080)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints :=
  let h := _decH #[
  "YJ271F0F070C1A2L18101431013G0G0G553716080C290E090115180M321605020105313707052D03000C21",
  "051601060101060113071031010115334005010101020523030723053E07070C2D0N08010115430555G001",
  "10010000000000000002000000084BAIDA9FMJK0KHX1G1E8010074BAIDA9FMJKHX1G1E70107CDA4BXP8XJE",
  "AI9FMJKHX1GY22XQKXU20CZW00009XK94BXJEAIDA9FMJKHX1G20790230DDA4BXP8XJEAI9FMJKHX1GY22XQK",
  "XK9XU23041DbW0370EDA4BXP8XJEAI9FMJKHX1GY22XQKXK9XU2Y71204EjW0235CDA4BXP8XJEAI9FMJKHX1G",
  "Y22XQKXU20CZW0003CXJE4BAIDA9FMJKHX1GY22XP8XQ1XQK0CZW0001DZ37DA4BXP8XJEAI9FMJKHX1GY22XQ",
  "KXU210DcW0110EZ37DA4BXP8XJEAI9FMJKHX1GY22XQKXU2Z400EkW00058XJE4BAIDA9FMJKHX1G080006Aa9",
  "E4BAIDA9FM4MJK0KHX1G0A000D02005X56325317333J2252D230BT2260G2260X92271G2271T22526225214",
  "25227192263822710gqWdnWcWWgmWuWWWW+dYdWeWWYWWWudWWtamubm/Zprfq20mWWmWWWnWWWYWWWmWmWmeW",
  "XWeYWeWeYWWWWWWWWWWWWWWW00eWWeeYXemWWXXWqeWeWeaWWmaXaaYbXWYbWXWYeXWWWWYX00mWWWWWWWWWXW",
  "WYXWZWWWWWWWWWZXWZaWeWmWfnWWW00d/l//llxykd//zz+tl/d/lt/+/tztpvnz/vr/y/vlz////xzV000462",
  "0849A00"]
  { h with crossData := CrossOracleS31.cd_x64_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "D2B311513130337011115131303200110010024A6B1120101020250faWuaoT0XWmmWWW00meWWea00eWW00u",
  "xl/yjtV000022000"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints :=
  let h := _decH #[
  "YT2G110C1A1513130337001015131303281M1011141F1B070A45370G010C380832020203054816080C2801",
  "081M0G13160A060A0A060A3A13061831060101053348050G08080A08050129051605080C080C3O610C0531",
  "0508081215152323I001100100000000126G4E132010036G4EBA103010614E010000CX5MX5PXHQX38X3R4E",
  "XGSX70X9HXB4XDFXFB1GC0100CX5MX5PXHQX38X3R4EXGSX70X9HXB4XDFXFB1GC0103FXRTX5MX5PXHQX3R4E",
  "XGSY82XSJY2IX70X9HXB4XDFXFB19F0100FX70Y824EX9HXRTX5PXHQX3RXGSXSJY2IXB4XDFXFBXQ7219FmW0",
  "203HYN1YC9X70Y824EX9HXRTX5PXHQX3RXGSXSJY2IXB4XDFXFBXQ70HYWW0001KXB4XDFXFBXQ7YQMYNKYC9X",
  "70Y824EX9HYRGXRTX5PXHQX3RXGSXSJY2IYM80KmYW8003KYNKYC9X70Y824EX9HXRTX5PXHQX3RXGSXSJY2IX",
  "B4XDFXFBXQ7Z9AYQMYRG0KsWW0001KXB4XDFXFBXQ7YQMYNKYC9X70Y824EX9HZ9AYRGXRTX5PXHQX3RXGSXSJ",
  "Y2I18KcW8111LXB4XDFXFBXQ7YQMYNKYC9X70Y824EX9HZ9AYRGXRTX5PXHQX3RXGSXSJY2IZD80LXWcW8006C",
  "XRTX5MX5PXHQX3R4EXGSX70X9HXB4XDFXFB0C0001GXRTX5MX5PXHQX3R4EXGSX70X9HXB4XDFXFBY82aC9XSJ",
  "Y2I0G0000GXRTX5MX5PXHQX3R4EXGSY82aC9XSJY2IX70X9HXB4XDFXFB11G0103IXRTX5MX5PXHQX3R4EXGSY",
  "82aC9XSJY2IX70aH8aMOX9HXB4XDFXFB11I010E020A5Y1A38235331636B371L6331326344H222172306H22",
  "61XG22B6122B6722B6XF2263122325226522217022171dG6ciWWqWcWYrniWWWZWWWWlZmWyWhmWWafZWsWZp",
  "midngreXamZWog50meWYWbWWWXYanWXWWeWeaaWXWWmaXWWWWWWWeWWWWWYaYYWWWW00eaWXWYmWWWnYemWmWa",
  "WaYYWamWeYemWfWbWWaWeWWWWYXWWXWmG0mYWWWmaWmWXWXWWXWmWiWXmWWWXXWYWfnWaWWWWWWWWXWWW00Zk/",
  "lt/y/ul//+axkZ+//p/txx/s//lxk//b/q//t/l///zZj//ns+V0009620849A00"]
  { h with crossData := CrossOracleS32.cd_x64_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_forward_mark_removed_clause : x64Isa.Hints := _decH #[
  "H31071826371M12140610310101053340053000000015JML2N4A8H7105G1116JML2N4A8H7P006XG0000dnu",
  "Zmbhp90aWaYWWWWW00YWYXWWmWa00meXmWXm80Zv/xz/+//tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_flush_large_watches_dedup", [i64], []), 280),
   (("kissat_flush_binary_watches_impl", [i64], []), 328),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
