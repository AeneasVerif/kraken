module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PlainMode

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rsi), (Reg64.rdi), (Reg64.r8), (Reg64.r12), (Reg64.rcx), (Reg64.rdx),
  (Reg64.rbp), (Reg64.rax), (Reg64.r14), (Reg64.r15), (Reg64.r13), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rcx)), (.flag (CondCode.z)), (.flag (CondCode.nz)), (.gpr (Reg64.rax)),
  (.flag (CondCode.c)), (.gpr (Reg64.r14)), (.gpr (Reg64.rbp)), (.gpr (Reg64.rdx)),
  (.gpr (Reg64.r15)), (.gpr (Reg64.rsi)), (.gpr (Reg64.r12)), (.flag (CondCode.nc)),
  (.gpr (Reg64.r13)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbx)), (.slot 2 .w64), (.gpr (Reg64.rdi)),
  (.gpr (Reg64.r8)), (.slot 3 .w64), (.slot 4 .w64), (.slot 5 .w64), (.slot 7 .w64),
  (.slot 6 .w64), (.slot 0 .w64), (.slot 1 .w64), (.flag (CondCode.le)), (.flag (CondCode.l)),
  (.slot 8 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_config_mask_default : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_default : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_plain : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_plain : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_basic : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_basic : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_sat : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_sat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_unsat : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_unsat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_get : x64Isa.Hints := _decH #[
  "5300000010000020000000bV0000000"]
@[expose] def ext_kissat_config_get : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_config_flag : x64Isa.Hints := _decH #["1420102001020000000700001000"]
@[expose] def ext_kissat_config_flag : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_stable : x64Isa.Hints := _decH #[
  "44200020000060000000bF0000000"]
@[expose] def ext_kissat_config_stable : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_target : x64Isa.Hints := _decH #["2320300020000000N0000000"]
@[expose] def ext_kissat_config_target : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_restartint : x64Isa.Hints := _decH #[
  "2320300020000000N0000000"]
@[expose] def ext_kissat_config_restartint : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_default : x64Isa.Hints := _decH #[
  "223030102002000000000V00001000"]
@[expose] def ext_kissat_config_default : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_plain : x64Isa.Hints := _decH #[
  "223030102002000000000V00001000"]
@[expose] def ext_kissat_config_plain : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_basic : x64Isa.Hints := _decH #[
  "223030102002000000000V00001000"]
@[expose] def ext_kissat_config_basic : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_sat : x64Isa.Hints := _decH #["223030102002000000000V00001000"]
@[expose] def ext_kissat_config_sat : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_unsat : x64Isa.Hints := _decH #[
  "223030102002000000000V00001000"]
@[expose] def ext_kissat_config_unsat : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_has_id : x64Isa.Hints := _decH #["1140000000000010000000"]
@[expose] def ext_kissat_config_has_id : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_configuration : x64Isa.Hints := _decH #[
  "521010101012001300100000000000000gL000d//W10000000"]
@[expose] def ext_kissat_set_configuration : List (SigEntry × Nat) :=
  [(("kissat_config_unsat", [i64], []), 48),
   (("kissat_config_sat", [i64], []), 48),
   (("kissat_config_basic", [i64], []), 48),
   (("kissat_config_plain", [i64], []), 48),
   (("kissat_config_default", [i64], []), 48)]

@[expose] def hint_kissat_plain_calc_extend_cap : x64Isa.Hints := _decH #[
  "00000000000010000000"]
@[expose] def ext_kissat_plain_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_init_state_impl : x64Isa.Hints := _decH #[
  "R651614070809042A0B0C07290907070D0D040B0903070808040B7A3001300100000000366EA5J68FLANC3",
  "G376030506323045006E20784231604028302022201X05XWWWW0XgeWWWWWWWG0YeWmWWWW20XaWeWWaa00ZW",
  "cqWYW00Z///ypZd/pptV00036049A7B00"]
@[expose] def ext_kissat_plain_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0),
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 24),
   (("kissat_plain_calc_extend_cap", [i64], [i64]), 0),
   (("kissat_calc_scratch_cap", [i64], [i64]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 88),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 40),
   (("kissat_zero_tables_part2", [i64], []), 120)]

@[expose] def hint_kissat_plain_init_state : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_plain_init_state : List (SigEntry × Nat) :=
  [(("kissat_plain_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 200)]

@[expose] def hint_kissat_plain_init_workspace : x64Isa.Hints := _decH #[
  "45403041020013001000000001020060X00009040X//500001000"]
@[expose] def ext_kissat_plain_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_plain_init_state", [i64, i64, i64, i64, i64], [.bool]), 216),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_plain_delaying : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_delaying : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_compact : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_compact : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_eager_subsume : x64Isa.Hints := _decH #[
  "00000000000010000000"]
@[expose] def ext_kissat_plain_no_eager_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_bin_otfs : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_bin_otfs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_large_otfs : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_large_otfs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_classify : x64Isa.Hints := _decH #[
  "1230102002000000000V00001000"]
@[expose] def ext_kissat_plain_classify : List (SigEntry × Nat) :=
  [(("kissat_classify", [i64], []), 0),
   (("kissat_get_watermark4", [i64], [i64]), 0),
   (("kissat_set_watermark4", [i64, i64], []), 0)]

@[expose] def hint_kissat_plain_switch_mode : x64Isa.Hints := _decH #[
  "132100000001020020r30004000l/N00001000"]
@[expose] def ext_kissat_plain_switch_mode : List (SigEntry × Nat) :=
  [(("kissat_switch_search_mode", [i64], []), 224)]

@[expose] def hint_kissat_plain_restart : x64Isa.Hints := _decH #["000070000000XV0000000"]
@[expose] def ext_kissat_plain_restart : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200)]

@[expose] def hint_kissat_plain_reorder : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_reorder : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_rephase : x64Isa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_rephase : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_simplify : x64Isa.Hints := _decH #[
  "1521000000000C0X10G000+V0000000"]
@[expose] def ext_kissat_plain_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200)]

@[expose] def hint_kissat_plain_deduce_uip : x64Isa.Hints := _decH #[
  "XK8119032B0939392303011C1G10181D162H1E513507070B223103011900130702072B0411070701130114",
  "03111403052211031103C0013001000000000000000014A1E1010424ATE02000224AXAD152011014A01000",
  "094AXADUIX6JX4GXFHX2CXC6X8833E090302AXLE4AXADUIX6JX4GXFHX2CXC6X88230A0204G4AUIYA0YAKYC",
  "3YCLXLEXADX6JX4GXFHX2CXC6X88Y9MXR517GXmW010614A01000314A01000N02042N2008E2338N2345Q228",
  "42A35536132C30231362378082552C2220231282552C22202318221632386123960632C302313020980A28",
  "72552C22202311221612255322838632C302313020180A2872552C222023102255322830XWWWWWWXWWWmWW",
  "aXWWWmZnmkcsrgmWcZWipgL0eWWWeWWWWWWWWWWWWWWWWWWWWWWXWWmXWWW00XWaWYaWXYWeeoWmWaaYaWmWWW",
  "aWWWWmaW00aWWWWWWWWWWWW00Zx//z/t/xt/zx/lkh+//ntxt+////t///+lt/V000A6049A7B00"]
@[expose] def ext_kissat_plain_deduce_uip : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 128),
   (("kissat_analyze_literal", [i64, i32, i32], [.bool]), 24),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_plain_no_large_otfs", [i64, i32, i32], [.bool]), 0),
   (("kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], []), 0),
   (("kissat_plain_no_bin_otfs", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_kissat_plain_reduce : x64Isa.Hints := _decH #[
  "YS3G0G1A0G1A32221102113513171019100403010314411313044114006A0C221100020G0H0H0G110A0A0B",
  "020B0B14281604160G0B0G0G1403824037110A0A0A30000A120D00020D000D1H0404020A030A2101011102",
  "11120A010A1717J024E5M1A2010124E5M02000314E1A1010134EOK5M1J30102A4EX17X1NT5X3FVOOKRJ5MX",
  "5I13A0101AT54EX17X1NX3FVOOKRJ5MX5I13A0100A4EX17X1NT5X3FVOOKRJ5MX5I13A010464ET5VOOKRJ5M",
  "1860100AT54EX17X1NX3FVOOKRJ5MX5I286A0201BT54EX17X1NX3FVOOKRJ5MX5IY8318BXW0102FY28T54EX",
  "17X1NX3FVOOKRJ5MY83Y7CYD0X5IY6A0FtW0002DT54EX17X1NX3FVOOKRJ5MX5IY83Y28Y7C0DbW0000FY28T",
  "54EX17X1NX3FVOOKRJ5MY83Y7CYD0X5IYMA0FdW00065OK4EZ38RJ5M05000194ET5V9VOOKZ38RJ5MZH32DH9",
  "0202A4ET5V9VOOKZ38RJ5MZH3ZMH1DA010524ERJ1K2010044EOKRJ5M04000354EO5OKRJaOA05000H020026",
  "2361R2354241803480418134804180348C8331325306318M2260Q2260322603226052260Q2251L20B8XV22",
  "8402216T22551aU59aWWWWWWeWWWWWWmyWtiXmWWWWieWWWeWWnZYmdmWlWWoreWWWWccmH0bWWWWWWWfWWWWW",
  "YWWaWWWemXWaXXWXYaWWWmaWWeWWWWWeWWmmW00mXfgWWeamXXWWXWWYWWWWeWmoammWnYWWWeYWmaWWWWWaYm",
  "eeW00YiWYaWWWeWWaWWWWWuWWXWWWmWXWWWWWWWWWWWW00Z/n+/yiZ//lolzz//z//x/xd/l++xs+/+zx/udlx",
  "+/tZ////tu/ll/V00076049A7B00"]
@[expose] def ext_kissat_plain_reduce : List (SigEntry × Nat) :=
  [(("kissat_isqrt", [i64], [i64]), 0),
   (("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_plain_no_compact", [i64], [.bool]), 0),
   (("kissat_compute_and_set_tier_limits", [i64], []), 144),
   (("kissat_mark_reason_clauses", [i64, .bool], []), 40),
   (("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_sort_reducibles", [i64, i64], []), 56),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_sparse_collect_reduce", [i64, .bool], [i64]), 632),
   (("kissat_compact", [i64], [i64]), 1192),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_plain_classify", [i64], []), 16)]

@[expose] def hint_kissat_plain_learn_clause : x64Isa.Hints := _decH #[
  "YM3519130C1D0118081606032G0G040B1707032303040B3B6H0H002000040B3304327B0833030324132304",
  "2223030324110212321908411101310212121219110A041112022413470103070702100333120002071052",
  "21J00130010000000000000000000000164E5FBNCC75I81G6810174E5FBNCCI875K63A7G7Y832074E5FBNC",
  "CI875K627G7Y821094E5FBNCCI875K699ED4A7G39Y842194E5FBNCCI875K699ED3A7G9Y8323A4E5FBNCCI8",
  "75K699EDXE33A7GAY832474EBNCCYC6YBO755F07400074EBNCCYC6YBO755F07400274EBNCCYC6YBO755F07",
  "400654EYBO75BNCC1A5G10074EBNCCZH8YC6YBO751A7410184EBNCCZH8YC6YBO75ZNA08400184EBNCCZH8Y",
  "C6YBO75ZNA138410A54EaBACCYBO7505400244EaBACCYBO174411C020022232162308Y8231A02078XF2280",
  "822A212048M2280Q2280X82221C22800YZZmmWhoWWleuaWWmeXaWWXumZoWccXmcpZXYcWWWiiWWieWuoaL0Y",
  "aeWWWWWWWWWWWWmWaWWWWWWWnWaWWmaWYeWWW00aaWWWWWeaWXXfYaWmYfebYWWaaqeWYWmaWWWWemoWWeoWXa",
  "WWm00mWWXmWWXWWWWWWWWWWWWmWWmWWmWWeWeWWYWWWbaWWbWWgWW00//tt//w//lt/yzjvt+/xilrx//tsdd/",
  "x+lp/x//kkh//kh/zt/+/V00036049A7B00"]
@[expose] def ext_kissat_plain_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_determine_new_level", [i64, i64], [i64]), 0),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 216),
   (("kissat_defrag_vectors", [i64], []), 200),
   (("kissat_plain_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_reduce_purge", [i64], [i64]), 1112),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_plain_no_eager_subsume", [i64, i64], []), 0)]

@[expose] def hint_kissat_plain_analyze_reasons : x64Isa.Hints := _decH #[
  "Z6321A19040915181D1613100243030421271004230B0227230303043221042012212G03040322070B4303",
  "0304231212030303043221040743001B390B09000B3H070B2033030304322104074004070B0C04070B0304",
  "04172303041304120303042B3000041314K000000019H8F59AL6JDJN4ENJPO1790100AH8F59A4ED9L6JDJN",
  "NJPO270A0201BH8F59A4ED9L6JDJNNJPOS017B01039F59AH84ENJJDJNL6PO10901019H8F59AL6JDJN4ENJP",
  "O20390201AXI7H8F59AL6JDJN4ENJPO10A01064F59AH84E0400026F59AH84EY6FYBG060000BNJ9AJNF5H84",
  "EY6FYBGYEIL6PO27CB0202ENJ9AJDJNF5H84EY6FYBGYEIYLCYK7L6PO13E0111CNJ9AJNF5H84EY6FYBGYEIL",
  "6POYLC0C0000E4EH8F59AL6NJJDJNY6FYBGYEIYLCPOYV30EeW0009E4EH8F59AL6a3HNJJNY6FYBGYEIYLCZR",
  "9PO270EaW0221F4EH8F59AL6a3HNJJNY6FYBGYEIYLCZR9POa700FqW00095F59AH84EY6F13501016F59AH84",
  "EY66Y6F0600024F59AH84E13401014F59AH84E0400025F59AH84EbQ305000702002M631534830CY72325H2",
  "338222C072254XE22610emiamXWXWuWWWWWXsWcdWkWhWXumxWZZmWmiXmXmWYWiWuyXmWmXmucXgrYJ0XWaWm",
  "aaXWeWWeemnWWammeWWWeeYWWYeeaYaXWWaWeWeWoYXWWaYWYYWWWWW00mYWeYYWmaWYaaeemWYeeaWYWaaXWW",
  "XaaYXYWmXYWWeaWfXWmWoXWXXWaWWW40aWWWWWWeWWWWWWYWWXWcWeZWuWXWWWmWWaWmWWWWWaWWaWmWWWmWYW",
  "WWW00X+lx/lxx+/t/xttdkl/xllt/x/pty//zttxzx+/zxt/lt/jz+/+xy/zz/t//lN00056049A7B00"]
@[expose] def ext_kissat_plain_analyze_reasons : List (SigEntry × Nat) :=
  [(("kissat_plain_delaying", [i64, i64], [.bool]), 0),
   (("kissat_decision_rate_allow", [i64], [.bool]), 112),
   (("kissat_reduce_delay", [i64, i64], []), 32),
   (("kissat_bump_delay", [i64, i64], []), 32)]

@[expose] def hint_kissat_plain_analyze_failed : x64Isa.Hints := _decH #[
  "a129220113130006000B171C1G3P32221H1D13101A3123030024350500041802130133030B322100040A4A",
  "17044301232001010300030B000B3221078221034A3351172500000B220121010004272033011203001438",
  "04080004132330020100000B32210G040A4A1304030100000B322107040A4A410A3B2512393Q010A042142",
  "21N00130010000000000000006B4EKFX9MG669XDKX5HMCXBROLX7D2A0B8203D4EKFX9MG669XDKX5HMCXBRO",
  "LX7DY28XT533A7DaW8353E4EKFX9MG669XDKX5HMCXBROLX7DY28XT5Y971AEiW8109D4EKFX9MG669XDKX5HM",
  "CXBROGX7DZE0ZH01ADYW810454EKFX9MG6692345820014E01000054EKFX9MG6691O58100B4EKFX9MG669XD",
  "KX5HMCXBROLX7D4AO3JB8401E4EKFX9MG669X5HX7DaIAXDKMCXBROLaJOaLJ2I5E8220E4EKFX9MG669aIAXD",
  "KX5HMCXBROLaJOaLJX7D13E8105E4EKFX9MG669b3IX5HX7DaIAXDKMCb45XBROL2OJEYW8203E4EbCOb3IbDJ",
  "KFX9MG669XDKX5HMCXBROLX7D2A4EY8200E4EbCOb3IbDJKFX9MG669XDKX5HMCXBROLX7D2A0EY0204HbCO4E",
  "KFX9MG669b3IbDJXDKX5HMCXBROLX7Db45c3NbT82A3HYmWG220IbCO4EKFX9MG669b3IbDJXDKX5HMCXBROLX",
  "7Db45c3NbT8c531AIcmWG10G14E01000064EK8KFX96X9Me251A6010274EK8KFX96X9Me25e5A07000314E01",
  "000114E01000P02002XM236812385722A87635437232622258R2225O23682238516354372326X22372A226",
  "5D815031516Z/////V34604180318K2336E42862611431634542267D22288230842260S2265XC2285N2318",
  "742862510hpmiXdZWWZsWpWWWWWcuWikWWWWcuWikWXumZoYdXmWWWucWbWcucdcucdWWZiWdmZiWcdWXXWyuv",
  "rgqvvwqXeD0XWaWeYWWWWWWWWWWWWXXWWWXWWWXXWWeWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWaWWWmmWWeWWWW",
  "WWWWWWWWW00mYWaXWqWaWeWWYWWWmmmnWWmWWmmmnaWaeaamWXYmbYWYWWWWeeWWeefXeWWmYWWeeeeaaeXWYW",
  "WXYYWXWYG0oWXWWWWWWeWWYWWWWWeWWYWWupXmWZWmWWWWYWWWWeWXWeWXWWWWWZmWaWWXWWXciWWWWWWWeWWW",
  "00Z////+/x/ty+t/t/lt/xl/++++y/+l/++++yt/plps//zw/rx/x////ll//llXyl/+/v//llllttWy/x//zx",
  "x/z/wV00096049A7B00"]
@[expose] def ext_kissat_plain_analyze_failed : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 168),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_plain_analyze_core : x64Isa.Hints := _decH #[
  "X123101505821A11010111110101211121220111321101030004000B331304114131A00130010000000000",
  "000000000000044E6N8OB51A4010824EX1A02000124EX1A0200011X6A0100035MA4E6N8OB50500015MA4E6",
  "N8OB505000702002H4315308J2048D2048XF225102260422500XncaZYWWmyWWaaumWcaXWeWaWW/yL0aWmWe",
  "aWWWWYWmWWWWWWWYWWWWWW00YWeWaYWWWnXeeXWYeeYWngfgXWW00ieWWWWWWWWWWWWWWWWW00Z/x/l/tx//+j",
  "yllz/xllx+yZiZz//V0002304900"]
@[expose] def ext_kissat_plain_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 440),
   (("kissat_plain_deduce_uip", [i64], [i64]), 272),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_plain_analyze_reasons", [i64], []), 208),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_plain_learn_clause", [i64, i64], [i64]), 1384),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_update_tier_limits", [i64], []), 144),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 384),
   (("kissat_plain_analyze_failed", [i64], [i64]), 464)]

@[expose] def hint_kissat_plain_analyze : x64Isa.Hints := _decH #[
  "331214120013001000000001A23020tauXJ080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_plain_analyze : List (SigEntry × Nat) :=
  [(("kissat_plain_analyze_core", [i64], [i64]), 1432),
   (("kissat_decision_rate_update", [i64], []), 128)]

@[expose] def hint_kissat_plain_preprocess : x64Isa.Hints := _decH #[
  "86221721112112103300130010000000000000001020020Xoecrgiu00I0aoeWWnW0000l/xsxl/+z/V00001",
  "000"]
@[expose] def ext_kissat_plain_preprocess : List (SigEntry × Nat) :=
  [(("kissat_set_configuration", [i64, i64], [.bool]), 64),
   (("kissat_config_flag", [i64, i64], [.bool]), 64),
   (("kissat_search_propagate", [i64], [i64]), 1064)]

@[expose] def hint_kissat_plain_search : x64Isa.Hints := _decH #[
  "XS31223304111A1101H211410111030112001B03110211100B00100B00121211030B080505421304230214",
  "310203021B13030241021111032311024211D0013001000000000000000014E01000114E01000514E358A1",
  "030314E358A103035XB5XC8XDA4EXJ30500045XB5XC8XDA4EXJ310501134XB5XC8XDA4E04000244EXB5XC8",
  "XDA04000244EXB5XC8XDA04000444EXB5XC8XDA04000302002YJ2305422500fWWWWieWWZWYaWWZYWiaeuWa",
  "WaamWWeeaWWp//+YWeWZp30YWWWWWWWWWW80oWgWWWWmYmWmemYmaeWmmWafaWXWbWmofeXaWWWWqWmea40eWW",
  "WWWWWWWYWWWWWWWWWWWWWWWWWWWWWWW00d/+x/Z//++/u/+lc/u/pl++//tjs+z/n++xjlzt///+d+/ltN0001",
  "4049A00"]
@[expose] def ext_kissat_plain_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_plain_classify", [i64], []), 16),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_plain_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_plain_reorder", [i64, i64], [i64]), 0),
   (("kissat_plain_rephase", [i64], []), 0),
   (("kissat_plain_simplify", [i64, .bool, .bool], [i64]), 216),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_plain_restart", [i64], []), 216),
   (("kissat_plain_switch_mode", [i64], []), 240),
   (("kissat_plain_analyze", [i64], [i64]), 1448)]

@[expose] def hint_kissat_plain_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101030403040303030G0407000911120H110102033113031D011011033001300100000000954AONPET",
  "O9F135010602042K430132C0200852313H2231522C20YXaWaWWWWWW00mWeWmWWWWW00eWaWgnaYXaL0Xeo00",
  "d/+/l/t/YztvuoL000320400"]
@[expose] def ext_kissat_plain_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_plain_init_workspace", [i64, i64, i64, i64, i64], [i64]), 232),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1128),
   (("kissat_plain_preprocess", [i64], [i64]), 1080),
   (("kissat_plain_search", [i64], [i64]), 1672),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes_plain : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes_plain : List (SigEntry × Nat) :=
  [(("kissat_plain_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1720)]

@[expose] def hint_kissat_solve_bytes_cfg : x64Isa.Hints := _decH #[
  "261011001300100000805000/H0000000"]
@[expose] def ext_kissat_solve_bytes_cfg : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64]), 1736),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_config_mask_default,
    hint_kissat_config_mask_plain, hint_kissat_config_mask_basic, hint_kissat_config_mask_sat,
    hint_kissat_config_mask_unsat, hint_kissat_config_get, hint_kissat_config_flag,
    hint_kissat_config_stable, hint_kissat_config_target, hint_kissat_config_restartint,
    hint_kissat_config_default, hint_kissat_config_plain, hint_kissat_config_basic,
    hint_kissat_config_sat, hint_kissat_config_unsat, hint_kissat_config_has_id,
    hint_kissat_set_configuration, hint_kissat_plain_calc_extend_cap,
    hint_kissat_plain_init_state_impl, hint_kissat_plain_init_state,
    hint_kissat_plain_init_workspace, hint_kissat_plain_delaying, hint_kissat_plain_no_compact,
    hint_kissat_plain_no_eager_subsume, hint_kissat_plain_no_bin_otfs,
    hint_kissat_plain_no_large_otfs, hint_kissat_plain_classify, hint_kissat_plain_switch_mode,
    hint_kissat_plain_restart, hint_kissat_plain_reorder, hint_kissat_plain_rephase,
    hint_kissat_plain_simplify, hint_kissat_plain_deduce_uip, hint_kissat_plain_reduce,
    hint_kissat_plain_learn_clause, hint_kissat_plain_analyze_reasons,
    hint_kissat_plain_analyze_failed, hint_kissat_plain_analyze_core, hint_kissat_plain_analyze,
    hint_kissat_plain_preprocess, hint_kissat_plain_search,
    hint_kissat_plain_solve_bytes_seeded, hint_kissat_solve_bytes_plain,
    hint_kissat_solve_bytes_cfg]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0),
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 24),
   (("kissat_calc_scratch_cap", [i64], [i64]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 88),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 40),
   (("kissat_zero_tables_part2", [i64], []), 120),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_classify", [i64], []), 0),
   (("kissat_get_watermark4", [i64], [i64]), 0),
   (("kissat_set_watermark4", [i64, i64], []), 0),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_analyze_reason", [i64, i32, i32], [.bool]), 128),
   (("kissat_analyze_literal", [i64, i32, i32], [.bool]), 24),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], []), 0),
   (("kissat_isqrt", [i64], [i64]), 0),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_compute_and_set_tier_limits", [i64], []), 144),
   (("kissat_mark_reason_clauses", [i64, .bool], []), 40),
   (("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_sort_reducibles", [i64, i64], []), 56),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_sparse_collect_reduce", [i64, .bool], [i64]), 632),
   (("kissat_compact", [i64], [i64]), 1192),
   (("kissat_determine_new_level", [i64, i64], [i64]), 0),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 216),
   (("kissat_defrag_vectors", [i64], []), 200),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_reduce_purge", [i64], [i64]), 1112),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_decision_rate_allow", [i64], [.bool]), 112),
   (("kissat_reduce_delay", [i64, i64], []), 32),
   (("kissat_bump_delay", [i64, i64], []), 32),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 168),
   (("kissat_bump_analyzed", [i64, .bool], []), 336),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 440),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 456),
   (("kissat_update_tier_limits", [i64], []), 144),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 384),
   (("kissat_decision_rate_update", [i64], []), 128),
   (("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1128),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PlainMode
