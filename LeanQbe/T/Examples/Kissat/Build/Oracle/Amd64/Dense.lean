module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS25
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS26

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rdi, Reg64.r14, Reg64.rdx, Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rax,
  Reg64.rcx, Reg64.r9, Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.r8),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r15), (.gpr Reg64.rbp),
  (.gpr Reg64.r12), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.slot 3 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.slot 0 .w64), (.flag CondCode.ge), (.flag CondCode.l),
  (.slot 6 .w64), (.slot 5 .w64), (.slot 9 .w64), (.slot 10 .w64), (.slot 8 .w64),
  (.slot 7 .w64), (.flag CondCode.le)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "L4041013202031402054600010003254607000001052001100103368M4N220130201020014Q51052C51052",
  "lWW+XXvT0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : x64Isa.Hints :=
  let h := _decH #[
  "ZV56262626261631051306166611101101961909003A130B3101052C1138080501052C01050001010A0101",
  "06010D0E1F370701010B0104061F0505000805000008051F05100822023G0G0206040B51010F050G0B3343",
  "01010B0F05010F0503040B51020F051F0528070108000562020005160005361805361501010101011115K0",
  "0110010034H5F6A03000334H5F6A113010134H5F6A03000234H5F6A03000524H5F02000254HXAIXFJXC0XC",
  "K11501015XAIXFJXCK4HXQ10500028XAIXFJXCK4HXQLY1AXS9XT008b000074HXQLY1AXS9XAIXFJXCK07400",
  "0AXA2XAIXF7XFJXCK4HXQLY1AXS9XT011Aq011794HXQLY1AZ5DZ6EXS9XAIXFJXCK1F9C11014H010001B4HX",
  "QLY1AZ5DZ6EXS9XAIXFJXCKZ7FZC70BXmC003E4HXQLY1AZ5DZ6EXS9XAIXFJXCKZ7FZD7ZC7ZI4ZH10EYmC00",
  "0E4HXQLY1AZ5DZ6EXS9XAIXFJXCKZ7FZD7ZC7ZI4ZH10EYmC008I4HXQLY1AZ5DZ6EXS9XAIXFJXCKZ7FaE2a3",
  "0ZD7aCMa48ZC7ZI4ZH10IXemC00B4XAIXFJXCK4H11401035XAIXFJXCK4Hc1118501006XAIXFJXCK4Hc11c0",
  "7106010806023045061YC2337E431734862234A232762253X92272XP23092d86ZV51mWWyWkWedyWWWWWXxW",
  "WWWWXykWWXxWXvoWWWWWWWWyWWWWXmWyZWyXkWd/oqWWbgmYWZoXpci30YWWYXWWmWWWWWYaeWWenWeWaXWmmW",
  "WeWWWaeWWnYWWWWeWXWYWWWeXaWWWWWWmWWWWWWmWaWWW80XWWXWmmeoWXWWXWaWWaemamYWmeeWWamWWYXWee",
  "memWWaWWoXaWaaWoWWeWWWWaWWWaqeaYaem40XWaWYWWpaWWWWWWvYWWWWWiYaWWvYaumWWWWWWWekWWeWWWWk",
  "WWeWceWWWWWWWWWWWWWWWWW00lz/yz+k/kudy//y/p//pklo/x+/dd//ol//vz/lklk///t/+hyt/tt+x//l//",
  "//t///sdltxtk/N00056642ABC00"]
  { h with crossData := CrossOracleS25.cd_x64_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_flush_large_watches_dedup", [i64], []), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 520)]

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1096)]

@[expose] def hint_kissat_enter_dense_mode_cong : x64Isa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1096)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1096)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "F4626162301062326160621051306164001100105000000324HH102000114H010001020610qeXWXmeuuXac",
  "D0mWW00YgaanXYeeeG000Z////xZtszzxllkV00001600"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_flush_large_connected", [i64], []), 184),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #[
  "F4626162301062326160621051306164001100105000000324HH102000114H010001020610XemYWZWnnmYe",
  "cD0XWWW00aqefYYammeG000d////sdljxxs+/kV00001600"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_flush_large_connected", [i64], []), 184),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints :=
  let h := _decH #[
  "bD271F0F070B142N101E1731013A0A0AF5300H160B2D090D011518003G1H050G0105303H010500052C0300",
  "05070B0005160106010106011307060B11300000153340400000153340400000153340400000153341000B",
  "051130000015010533010541050101010G052303050E23050H0H1B110B012600080G0D0707076601060113",
  "2601017101450505053D010B2C0O080909150543051G0B0G260G0G0G0G0G01560106011326010161014505",
  "0555J0011001020000000942APX1AD49FM7MQKEKI1190100942APX1AD49FM7MQKEKI1190107DD442Y38XT9",
  "APX1A9FMQKIYCGY4LY8GYAK0DZW00009XUD42XT9APX1AD49FMQKI27E90230ED442Y38XT9APX1A9FMQKIYCG",
  "Y4LY8GYAKXUD37E0EZW0377CD442Y38XT9APX1A9FMQKIYCGY4LY8G0CZW0004CXT942APX1AD49FMQKIYCGY3",
  "8Y41Y4L0CZW0001DXT942APX1AD49FMQKIYCGY38Y4LY8GZF711DZW0110DZF7D442Y38XT9APX1A9FMQKIYCG",
  "Y4LY8G11DcW0112EZF7D442Y38XT9APX1A9FMQKIYCGY4LY8GZI10EkW0002EZF7D442Y38XT9APX1A9FMQKIY",
  "CGY4LY8GZI10EkW0002EZF7D442Y38XT9APX1A9FMQKIYCGY4LY8GZI10EkW0002EZF7D442Y38XT9APX1A9FM",
  "QKIYCGY4LY8GZI10EkW000IGXT942APX1AD49FMQKIcSEdJDdKLd6Hd5HdIGdH8dG00Gae0002FXT942APX1AD",
  "49FMQKIcSEdJDdKLd6Hd5HdIGdH80Fae000EJXMH42APX1AD49FM7MQKEKIeSDfPRfQSf59f49fOTfNUfMKXL0",
  "0JenW0002HXMH42APX1AD49FM7MQKEKIeSDfPRfQSf59f49fOTfNU0HnW000X6H233B023650235522236XR43",
  "46328X52272H2272aU42552B3742552B3842552B3J23251234572274P43013102221032282A62012552B33",
  "42552B3342552B3342552B3742552B3042552B3022B3X9232902349023790238902399043A9292Q2284222",
  "771227804301310222103228A3228964201255D22562hA6ZO6gqWWjnsgXnWWzmWueZuYWiWXgWWWjnshWumW",
  "liWZXaWiWWWWZuXuXZmWZuye+dnunylZnZu+dYdWWaWWWmWWWiWdWWtamufm///Zprfq20mWWWWWWWWWWWWWWW",
  "WWWXWXYWWWemWWWWWWWWWWWWWemaWeXWXWXWXWWWmWYXWWWaYWWWeaWWWmeWWemYWmWeXWWmWWWWWWWWWWWWWW",
  "WWW00eWWenWWWWWYWnWWXXWqWqYnWWWaenWWWWWXWemWWaaeYmbemWmWoWoWWgWXWmWWYXWWWaYWWWeaWXaeXW",
  "fWamomfWYaWXWYmXWWWWWWYX00mWWWWWWWmWWWWWWWWWWWWWWWmWWWWWWXaWWWWWWWWYWWeWeWXuXWeaWlWmeW",
  "+XWmXyYXWZmWWWWWWWWWWWZnWZaWeWmWWWfnWWW00X/l//kz////xx+z//zz+t+tuyl//tkz////zz/k///ttl",
  "w/qk/+l+h+h//X/z+///xz///tx///lt/ytlz/j/oke/b/vt/y/w/z//////xzV000B6642ABC00"]
  { h with crossData := CrossOracleS25.cd_x64_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "82F31151313032701200110010024H6F020001020610ufaT0mXWm00me00eWW00d/uxlV000026400"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 216)]

@[expose] def hint_kissat_dense_propagate_unit : x64Isa.Hints :=
  let h := _decH #[
  "ZI31011H000B2V111A1D0741013E0E0E353709160B200900180G16300631373C030105040B010516010601",
  "0106010G0101000105230305160106010106010G0101000115173O03152530003404043541160B2100011G",
  "0216371605213C0B0518313C0805051601060101060102010107010515F0011001027AHLDJA4FH8HJB0070",
  "00074FHJBMX2EAHLDJA117010074FHJBMX2EAHLDJA1170104BXI94FHJBMX2EAHLDJAXS0XL8XMG0BXe0000B",
  "4FXI9HJBMX2EAHLDJAXS0XL8XMG242BXe0230B4FXMGXI9HJBMX2EAHLDJAXS0XL83421Bm2376BXI94FHJBMX",
  "2EAHLDJAXS0XL8XMG0BXe0007CXI94FHJBMX2EAHLDJAZ02XS0XL8XMG0CYu000A00000005a94AHLDJA4F105",
  "01005a94AHLDJA4F10501049aP0a94AHLDJA4Fb37aSGaT209g000094FaT2aP0a94AHLDJAb37aSG189a2118",
  "9aP0a94AHLDJA4Fb37aSGaT209g000602041M23174223182308aP2308422500aWXxmWdiXkfZXkZnvuYWWkX",
  "WWWWWWmWWWWWWeWWWkyXvaiaukddoqu90maWWmaWaWWWeWWmWWWWWWWWXWfWWWamWYWmYWeWXWeWeXWWWWWWWW",
  "WWWWWWW00eYWWeYeYoWWbeWgWmWgWaWWWmaYmWYWWXWfXgaWWmamamomWaYWXeWmWWWXY00eWWWWWWfuWXaWcX",
  "XWYWaumWWWYWWXWWWWWWWmWWWWWWWYkWuaaWeWpYmWW00X/lx//lxlwh//rl/h+//h/t//+/tu//x//z/jzZt/",
  "+/s/oke//tx/zl+////zxV00026642ABC00"]
  { h with crossData := CrossOracleS25.cd_x64_kissat_dense_propagate_unit }
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 296)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints :=
  let h := _decH #[
  "YT2F2B1H101513130327003814101211171D0G0H453G010G0B380838080803054407160B270E071H0A1305",
  "160406040406043413061137060105070705010533010541050A07070407052F05160505070BA1070B0531",
  "0507071815152323E00110010126F491320100349BH6F030004149010000EU4UQXAHXATS8SU49X9KX00X22",
  "X2JX4PX6MX8D11E0100DU4UQXATS8SU49X9KX00X22X2JX4PX6MX8D11D0103GXKIU4UQXATSU49X9KY18XLGX",
  "RLX00X22X2JX4PX6MX8D1FG0100GY18XKIUQXATSU49X9KX00X22X2JXLGXRLX4PX6MX8DXJG21FGXWW0205LY",
  "GEY5FY18XKIUQXATSU49X9KX00X22X2JYJHYKAX4PX6MX8DXJGXLGXRLYF70LXaeW0003LYGEY5FY18XKIUQXA",
  "TSU49X9KX00X22X2JXLGXRLX4PX6MX8DXJGZ34YJHYKA0LXiWW0001KYGEY5FY18XKIUQXATSU49X9KX00X2JZ",
  "34YJHYKAX4PX6MX8DXJGXLGXRL11KagW011CHXKIU4UQXATSU49X9KX00X22X2JX4PX6MX8DY18aBFXLGXRL0H",
  "0000HXKIU4UQXATSU49X9KY18aBFXLGXRLX00X22X2JX4PX6MX8D11H0100HXKIU4UQXATSU49X9KY18aBFXLG",
  "XRLX00X22X2JX4PX6MX8D11H010P020C1X223731235032311E8386349305367F23234224202337O2205S22",
  "11B22118221142210422115221632211A220512205622053227422237XA22726227422237022371dK6XpWW",
  "gWZWWrgrmWWWiWWWlWdWWWdWYyWWXWfZXcWZpmidngreWiaogD0aYWXWYWWWWWaeaWeWaWaWaWeWWeWaXWaWWW",
  "WWWWeWWWWWYeWmeW00YXWWmXeWWWXYbYWaWYWYeYeamXaWYWoYmWgWbWWaWeWWWWWWeaWG0aeXWaWWWmmWWaWm",
  "WXWXWWWZmWiWWWWXXWYWfnWaWWWWWWaWWW00htxz/+lyd///yxrx/t/v/vlvlo/zt/x+xw//h/q//t/l///z/y",
  "jt+V00096642ABC00"]
  { h with crossData := CrossOracleS26.cd_x64_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 216)]

@[expose] def hint_kissat_forward_mark_removed_clause : x64Isa.Hints := _decH #[
  "XE38071026321G1418060B11370707053347470707053347470707053347470707053341070B1511370707",
  "053341059000000015JGL4N8A0H2115G1105JGL4N8A0H2115G1105JGL4N8A0H2115G1126JGL4N8A0H2Q106",
  "XG0026JGL4N8A0H2Q106XG0026JGL4N8A0H2Q106XG0026JGL4N8A0H2Q106XG0046JGL4N8A0H2Z3106XG001",
  "020710ZuyXuWW+dWlZuyXylZmdnykWyWbhp90YWYXWWnWWmeWWYXWWWeaWWXWmWXWWW00XWXWmWemWeaWWXWmW",
  "WaYWWWmeWamWa00eaWyWeYXWdmeaW+XWmZuaYWkWWXm80Xy/z+//kl/lt//z+///tx//+/l/o//tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_flush_large_watches_dedup", [i64], []), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 520),
   (("kissat_flush_large_connected", [i64], []), 184),
   (("kissat_watch_large_clauses", [i64], []), 360),
   (("kissat_flush_elim_large_clauses", [i64], []), 56),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_assign_unit", [i64, i32], [.bool]), 296)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
