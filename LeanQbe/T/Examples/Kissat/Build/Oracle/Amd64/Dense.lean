module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS33

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rdx, Reg64.rbx, Reg64.rsi, Reg64.r14, Reg64.rdi, Reg64.rax, Reg64.rcx,
  Reg64.r15, Reg64.rbp, Reg64.r13, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.z), (.gpr Reg64.rdi),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.r12),
  (.gpr Reg64.r15), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.rbp), (.gpr Reg64.r13),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.slot 3 .w64), (.slot 2 .w64), (.slot 0 .w64),
  (.slot 1 .w64), (.flag CondCode.ge), (.gpr Reg64.r9), (.flag CondCode.l), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 9 .w64), (.slot 10 .w64), (.slot 8 .w64), (.slot 7 .w64),
  (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "M404101320203140205460001010305660701010005054001000100000000000000033N268M4210302004Q",
  "51052C51052lWW+XXvT0aWWWWWmWW00YmWYmWeeW00YXWaYWWuK0X/we/wn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : x64Isa.Hints :=
  let h := _decH #[
  "YB562626262616310513061661101101461909003A130B3101052C1138080501052C01050001010A010106",
  "011D0E273F372F050F07010F000568080005160F0536180536150F0F0F0F0F1F15H0011001000000000000",
  "000034G5F6903000334G5F6903000134G5F6903000234G5F6903000424G5F02000254GXA0XAHX8IXDJ1F50",
  "1015X8IXDJXAH4GXJF0500028X8IXDJXAH4GXJFXQAXL9XM008b000074GXJFXQAXL9X8IXDJXAH074000A4GX",
  "JFXQAXL9XM0XAHX84X8IXD7XDJ11AK11794GXJKXQAYVDZ0EXL9X8IXDJXAH1F9C1134X8IXDJXAH4G1F40103",
  "5X8IXDJXAH4GZI118501006X8IXDJXAH4GZI1ZH7106010806001023045YA23269430633762263H2212XD22",
  "6352312D22211cV51aWWdWZmYX/WWWZmXoWWWWiWdWudWhmXyrWWbgmYWZoXpci30mWWmeWaWWWWXWmWeWYWWe",
  "WmWWYWfWWWWWaWWWWWWmWaWWW80eWWeaaYamWeWmWWWWXWWamfWXXWamWYWWWWWWWaqeaYaem40eXWWmWavWWW",
  "XuWmWYWWWWZmWYWXoWWWWWWWWWWWWWWWW00d/l/dlptxsX/d+l////z//o/b/zz/s//x///////sdltxtk/N00",
  "04620489A00"]
  { h with crossData := CrossOracleS32.cd_x64_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_flush_large_watches_dedup", [i64], []), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 552)]

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1144)]

@[expose] def hint_kissat_enter_dense_mode_cong : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1144)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1144)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "F462616230106232616062105130616600110010000000000000005000000324FH102000114F0100010202",
  "50qeXWXmeuuXacD0mWW00YgaanXYeeeG000l////xZtszzxllkV00001200"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 184),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_search_propagate", [i64], [i64]), 1048)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #[
  "F462616230106232616062105130616600110010000000000000005000000324FH102000114F0100010202",
  "50XemYWZWnnmYecD0XWWW00aqefYYammeG000/////sdljxxs+/kV00001200"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 184),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_search_propagate", [i64], [i64]), 1048)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints :=
  let h := _decH #[
  "bC271909070B122L101D1731013G0G0GF5300F160B2A0E0A011518003M16050M0105303F0F0500052C0300",
  "05070B00051601060101060113070B11300000153340400000153340400000153340400000153341000B05",
  "1130000015010533010541050101010M052303050D23050F0F1B110B012600080M0A070707660106011326",
  "01017101450505053A0A0B2C0N080E0E150543051M0B01260M010101010156010601132601016101450505",
  "55L001100100000000000000020000000944AOX1GD299M7MPKDKH1E90100944AOX1GD299M7MPKDKH1E9010",
  "7CD244Y38XTEAOX1G99MPKHYCMY4IY8M0CZW00009XUA44XTEAOX1GD299MPKH27D90230DD244Y38XTEAOX1G",
  "99MPKHYCMY4IY8MXUA37D0DZW0377CD244Y38XTEAOX1G99MPKHYCMY4IY8M0CZW0003CXTE44AOX1GD299MPK",
  "HYCMY38Y41Y4I0CZW0001DXTE44AOX1GD299MPKHYCMY38Y4IY8MZF711DZW0110DZF7D244Y38XTEAOX1G99M",
  "PKHYCMY4IY8M11DcW0111EZF7D244Y38XTEAOX1G99MPKHYCMY4IY8MZH10EkW0002EZF7D244Y38XTEAOX1G9",
  "9MPKHYCMY4IY8MZH10EkW0002EZF7D244Y38XTEAOX1G99MPKHYCMY4IY8MZH10EkW0002EZF7D244Y38XTEAO",
  "X1G99MPKHYCMY4IY8MZH10EkW000IGXTE44AOX1GD299MPKHcRDdIAdJId5Fd4FdHMdG8dF00Gae0002FXTE44",
  "AOX1GD299MPKHcRDdIAdJId5Fd4FdHMdG80Fae000EJXMF44AOX1GD299M7MPKDKHeRAfOQfPRf4Ef3EfNSfMT",
  "fLUXL00JenW0002HXMF44AOX1GD299M7MPKDKHeRAfOQfPRf4Ef3EfNSfMT0HnW000X6H23390235302343222",
  "15XR2327X42262G2262aR42342937423429384234293J23231236372266P430531B2225032272A62B12342",
  "93342342933423429334234293742342930423429302293XA2326023760238602396043A62623436C2C2M2",
  "27622267122680430531B222503227A32279642B1234D22352h56ZO6gqWWjnsgXnWWzmWueZuYWiWXgWWWjn",
  "shWumWliWZXaWiWWWWZuXuXZmWZuye+dnunylZnZu+dYdWXWWWeWWWiWdWWtamufm///Zprfq20mWWWWWWWWWW",
  "WWWWWWWWXWXYWWWemWWWWWWWWWWWWWemaWeXWXWXWXWWWmWYXWWWaYWWWeaWWWmeWWaXWeWeXWWmWWWWWWWWWW",
  "WWWWWWW00eWWenWWWWWYWnWWXXWqWqYnWWWaenWWWWWXWemWWaaeYmbemWmWoWoWWgWXWmWWYXWWWaYWWWeaWX",
  "YWmamamomfWYbWXWYmXWWWWWWYX00mWWWWWWWmWWWWWWWWWWWWWWWmWWWWWWXaWWWWWWWWYWWeWeWXuXWeaWlW",
  "meW+XWmXyYXWZmWWWWWWWWWWZnWZaWeWmWWWfnWWW00d/l//kz////xx+z//zz+t+tuyl//tkz////zz/k///t",
  "tlw/qk/+l+h+h//X/z+///xz///tx///lt/zx+/s/oke/b/vr/y/w/z//////xzV000B620489A00"]
  { h with crossData := CrossOracleS32.cd_x64_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "D29311513130337011115131303200110010024F691120101020250faWuaoT0XWmmWWW00meWWea00eWW00u",
  "xl/yjtV000022000"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 264)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints :=
  let h := _decH #[
  "Z229110B1F15131303370111151313032812101411171A0M0F453M090M0B380838080803054207160B270D",
  "071F0G1305160206020206023213061137060105070705010533010541050G07070207052905160505070B",
  "A1070B05310507071815152323F00110010000000012694E13201003694EBF113010614E010000EX52X5OX",
  "HFXHSX38X3T4EXGPX70X94X9KXBUXDJXFA19E0100DX52X5OXHSX38X3T4EXGPX70X94X9KXBUXDJXFA19D010",
  "3GXRHX52X5OXHSX3T4EXGPY88XSMY2IX70X94X9KXBUXDJXFA19G0100GY88XRHX5OXHSX3T4EXGPX70X94X9K",
  "XSMY2IXBUXDJXFAXQM2D9GXWW0205LYNDYC9Y88XRHX5OXHSX3T4EXGPX70X94X9KYQFYRGXBUXDJXFAXQMXSM",
  "Y2IYM70LXaeW0003LYNDYC9Y88XRHX5OXHSX3T4EXGPX70X94X9KXSMY2IXBUXDJXFAXQMZA2YQFYRG0LXiWW0",
  "001KYNDYC9Y88XRHX5OXHSX3T4EXGPX70X9KZA2YQFYRGXBUXDJXFAXQMXSMY2I11KagW011CHXRHX52X5OXHS",
  "X3T4EXGPX70X94X9KXBUXDJXFAY88aI9XSMY2I0H0000HXRHX52X5OXHSX3T4EXGPY88aI9XSMY2IX70X94X9K",
  "XBUXDJXFA11H0100HXRHX52X5OXHSX3T4EXGPY88aI9XSMY2IX70X94X9KXBUXDJXFA11H010P020A5XC23711",
  "235B32315E838234C303366F23214226202330O22B5S2251B22518225142250422515225632251A22B5122",
  "B5622B53226422217XA22626226422217022171dU6XpWWgWZWWrgrmWWWiWWWlWdWWWdWYyWWXWfZXcWZpmid",
  "ngreXamZWog50aYWXWYWWWWWaeaWeWaWaWaWeWWeWaXWaWWWWWWWeWWWWWYaYYWWWW00YXWWmXeWWWXYbYWaWY",
  "WYeYeamXaWYWoYmWgWbWWaWeWWWWYXWWXWmG0aeXWaWWWmmWWaWmWXWXWWWZmWiWWWWXXWYWfnWaWWWWWWWWXW",
  "WW00xtxz/+lyd///yxrx/t/v/vlvlo/zt/x+xw//h/q//t/l///zZj//ns+V0009620489A00"]
  { h with crossData := CrossOracleS33.cd_x64_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 264)]

@[expose] def hint_kissat_forward_mark_removed_clause : x64Isa.Hints := _decH #[
  "XJ38071026341M1218060B0611370707053347470707053347470707053347470707053341070B05113707",
  "0705010533010541057000000015H4JML2N8A011511105JML2N8A0H4115G1136JML2N8A0H4R106XG0026JM",
  "L2N8A0H4R106XG0026JML2N8A0H4R106XG0026JML2N8A0H4R106XG001020650ZuXuWdWWdnuZu+dWlZuyXyl",
  "ZmdWWbhp90XWXWXWWXWWaYWWWmeWWYXWWWeaWWXWWW00mWoWoWWqWYXWWWeaWWXWmWWaYWWqmWa00eWeWZmYWm",
  "eXyYXWdmeaW+XWmZmWWXm80+l+h+h/+Z/xz///lt//z+///tx/+Y//tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_flush_large_watches_dedup", [i64], []), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 552),
   (("kissat_factor_flush_large", [i64], []), 184),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
