module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS33
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS34

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rdx, Reg64.rbx, Reg64.rsi, Reg64.r15, Reg64.rdi, Reg64.rax, Reg64.rcx,
  Reg64.r14, Reg64.rbp, Reg64.r13, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.z), (.gpr Reg64.rdi),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rbx),
  (.gpr Reg64.r12), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.rbp), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.slot 3 .w64), (.slot 1 .w64), (.slot 0 .w64),
  (.slot 2 .w64), (.flag CondCode.ge), (.gpr Reg64.r9), (.flag CondCode.l), (.vec RegMm.mm0),
  (.slot 5 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 4 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "M404101320203140205460001010305660701010005054001000100000000000000033N268M4210302004Q",
  "51052C51052lWW+XXvT0aWWWWWmWW00YmWYmWeeW00YXWaYWWuK0X/we/wn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : x64Isa.Hints :=
  let h := _decH #[
  "YI5626261611101101561909073A130B3101052C1138080501052C01050400113808080501053301054105",
  "0701010A010106011D0E273F372F050F07010F000568080005160F0536180536150F0F0F0F0F1F15G00110",
  "01000000000000000034G596A03000424G5902000254GL0LHJIOJ1F501015JIOJLH4GVF05000284GVFX6AX",
  "19X27JIOJLH08K00074GVFX6AX19JIOJLH074000A4GVFX6AX19X27J0JILHO4OJ11AK1168JIOJLH4GVFX6AX",
  "19X2708b0000B4GVFX6AX19X27Y24J2JIY30OJLH11BK11694GVKX6AZ4DZ5EX19JIOJLH1F9C1134JIOJLH4G",
  "1F401035JIOJLH4GZN118501006JIOJLH4GZN1ZM7106010706001023045U2316A4306337O2211YI2263523",
  "28D22821cP51YWWZmXuXW/mWWXuWvWWWW+WkWXuWXmWyZWyXkWdvgWWci30eWWeaWYWWWWWmeWaWXWWeWeWeWW",
  "XWYWWWeXaWWWWWeWWW80aWWaYYXYeWaWeWWWWWmWaWamamWWoXaWaaWoWWeWWWYem40aWmWeWYimWWWyWeWXWW",
  "YWYWWyWWWWkWWeWceWWWWWWW00d/t/ptvxzxW/p/d////+//p/o/o//+hyt/tt+x//l///xk/N0004620849A0", "0"]
  { h with crossData := CrossOracleS33.cd_x64_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_flush_large_watches_dedup", [i64], []), 264),
   (("kissat_flush_binary_watches_impl", [i64], []), 328),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616)]

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1192)]

@[expose] def hint_kissat_enter_dense_mode_cong : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1192)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1192)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "94626162316232613064001100100000000000000050000001020250uvXacD0mWW00YnXYeeeG000X//uzzx",
  "llkV00001200"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_flush_trail", [i64], [i64]), 1096)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #[
  "94626162316232613064001100100000000000000050000001020250XnoYecD0XWWW00bYYammeG000Z//nx",
  "xs+/kV00001200"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_flush_trail", [i64], [i64]), 1096)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints :=
  let h := _decH #[
  "YV271F0F070B192L101D1M31013G0G0G553716000B240E040815120E3016050008053137070501052C0301",
  "05080B01051608060808060813071831010115080533080548050E080800052303050D2305053E07070B2C",
  "0N000101150543050555C00110010000000000000002000000094AAHX1GD99FMMMKKDKI1E9010074AAHX1G",
  "D99FMKKI1E70107CXJJ4AAHX1GD99FMKKIY20XP2XQEXU00CZW00009XK44AXJJAHX1GD99FMKKI28D90230DX",
  "JJ4AAHX1GD99FMKKIY20XP2XQEXU0XK438D1DZW0377CXJJ4AAHX1GD99FMKKIY20XP2XQEXU00CZW0003BXJJ",
  "4AAHX1GD99FMKKIY20XP2XQE0BXW0001DXJJ4AAHX1GD99FMKKIY20XP2XQEXU0Z5718DZW011A02005X5632B",
  "319333K230AZJ42B2291742B2291842B2291442B2291XF22B252263842B22910bgWW+WmZWWbeWZWWWWW+Wk",
  "WeyXWWWeWWWiWdWWtamubm/Zprfq20eWWWWWeWemWWWXWYWeWeWeWeWWaXWeWeXWWmWWWWWWWWWWWWWWW00aWW",
  "abWbWqeWWWmqXgaWaWamamWYWmamamomfWYbWXWYeXWWWWYX00YWWWWWWWWWmWWmWYWYWWkWWWWWWWWWWZnWZa",
  "WeWmWfnWWW00Z/t//tr/r+dZ//++tzZt/p/o/o//x+/s/oke/b/vr/y/vlz////xzV0004620849A00"]
  { h with crossData := CrossOracleS33.cd_x64_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "D2A31151313033701111513130320011001002496A1120101020250faWuaoT0XWmmWWW00meWWea00eWW00u",
  "xl/yjtV000022000"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints :=
  let h := _decH #[
  "Z52A110B1915131303370010151313032812101411171G0M09453M0A0M0B380837070703054816080B280D",
  "08190F1305160206020206023213061138060105080805010533010541050F08080208050D2A0516050508",
  "0B080B3O610B05310508081715152323F001100100000000126A4E132010036A4EB9103010614E010000DX",
  "52X5PXHQX38X3R4EXGSX70X94X9IXBTXDJXFG1AD0100DX52X5PXHQX38X3R4EXGSX70X94X9IXBTXDJXFG1AD",
  "0103GXRHX52X5PXHQX3R4EXGSY87XSMY2KX70X94X9IXBTXDJXFG1AG0100GX70Y87XRHX5PXHQX3R4EXGSX94",
  "X9IXSMY2KXBTXDJXFGXQM2DAGXWW0205LYNDYCAX70Y87XRHX5PXHQX3R4EXGSX94X9IYQ9YRFXBTXDJXFGXQM",
  "XSMY2KYM80LXaeW0003KYNDYCAX70Y87XRHX5PXHQX3R4EXGSX9IXSMY2KXBTXDJXFGXQMZA2YQ9YRF0KsWW00",
  "01KYNDYCAX70Y87XRHX5PXHQX3R4EXGSX9IZA2YQ9YRFXBTXDJXFGXQMXSMY2K11KagW011CHXRHX52X5PXHQX",
  "3R4EXGSX70X94X9IXBTXDJXFGY87aJAXSMY2K0H0000HXRHX52X5PXHQX3R4EXGSY87aJAXSMY2KX70X94X9IX",
  "BTXDJXFG11H0103JXRHX52X5PXHQX3R4EXGSY87aJAXSMY2KX70aP8aUOX94X9IXBTXDJXFG11J010G020A5Y1",
  "E38234B30336631535C371L4321330O22C5XM2250A2256E42C525102251022C5722C53226422217XB22626",
  "226422217022171e06ciWXeWiWbhYuWWWWuWWWlWdWWWdWYyWWXWfZWsWZpmidngreXamZWog50meWaWgWWWYa",
  "emeWeWaWaWaWeWWeWaXWaWWWWWWWeWWWWWYaYYWWWW00eaWYWbWWWXYagaWaWYWYeYeamXaWYWoYmWfWbWWaWe",
  "WWWWYXWWXWmG0nWaWWXWeXWWWeWmWXWXWWWZmWiWWWWXXWYWfnWaWWWWWWWWXWWW00Zk/lt/v/m///yfthm/t/",
  "v/vlvlo/zt/x+xw//b/q//t/l///zZj//ns+V0009620849A00"]
  { h with crossData := CrossOracleS34.cd_x64_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_forward_mark_removed_clause : x64Isa.Hints := _decH #[
  "L31071826371M1214061130000005010533010541052000000015H7JML2N4A811511100XyWyWZmbhp90mWm",
  "WmWWWWW00eWfWfWWmWa00aWaWXuWXm80ld/b/b/+//tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_flush_large_watches_dedup", [i64], []), 264),
   (("kissat_flush_binary_watches_impl", [i64], []), 328),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_factor_flush_large", [i64], []), 216),
   (("kissat_watch_large_clauses", [i64], []), 392),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
