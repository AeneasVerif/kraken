module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))),
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X29)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X19)))), (.slot 2 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X26)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 1 .w64), (.slot 0 .w64), (.slot 5 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X14)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.le)), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.flag (LeanQbe.T.Arm64.ArmCond.lt))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_config_mask_default : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_default : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_plain : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_plain : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_basic : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_basic : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_sat : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_sat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_mask_unsat : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_config_mask_unsat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_config_get : armIsa.Hints := _decH #[
  "5300000010000136200000C0bV0000000"]
@[expose] def ext_kissat_config_get : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_config_flag : armIsa.Hints := _decH #["1420102001020000020700001000"]
@[expose] def ext_kissat_config_flag : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_stable : armIsa.Hints := _decH #[
  "44200020000060000040bF0000000"]
@[expose] def ext_kissat_config_stable : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_target : armIsa.Hints := _decH #["2320300020000020N0000000"]
@[expose] def ext_kissat_config_target : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_restartint : armIsa.Hints := _decH #[
  "2320300020000020N0000000"]
@[expose] def ext_kissat_config_restartint : List (SigEntry × Nat) :=
  [(("kissat_config_get", [i64], [i64]), 48)]

@[expose] def hint_kissat_config_default : armIsa.Hints := _decH #[
  "22303010200211600000020V00001000"]
@[expose] def ext_kissat_config_default : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_plain : armIsa.Hints := _decH #[
  "22303010200211600000020V00001000"]
@[expose] def ext_kissat_config_plain : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_basic : armIsa.Hints := _decH #[
  "22303010200211600000020V00001000"]
@[expose] def ext_kissat_config_basic : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_sat : armIsa.Hints := _decH #[
  "22303010200211600000020V00001000"]
@[expose] def ext_kissat_config_sat : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_unsat : armIsa.Hints := _decH #[
  "22303010200211600000020V00001000"]
@[expose] def ext_kissat_config_unsat : List (SigEntry × Nat) :=
  [(("kissat_get_watermark", [i64, i64], [i64]), 32),
   (("kissat_set_watermark", [i64, i64, i64], []), 32)]

@[expose] def hint_kissat_config_has_id : armIsa.Hints := _decH #["1140000000000010000000"]
@[expose] def ext_kissat_config_has_id : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_configuration : armIsa.Hints := _decH #[
  "521010101012001300100000000000000gL000d//W10000000"]
@[expose] def ext_kissat_set_configuration : List (SigEntry × Nat) :=
  [(("kissat_config_unsat", [i64], []), 48),
   (("kissat_config_sat", [i64], []), 48),
   (("kissat_config_basic", [i64], []), 48),
   (("kissat_config_plain", [i64], []), 48),
   (("kissat_config_default", [i64], []), 48)]

@[expose] def hint_kissat_plain_calc_extend_cap : armIsa.Hints := _decH #[
  "00000000000010000000"]
@[expose] def ext_kissat_plain_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_init_state_impl : armIsa.Hints := _decH #[
  "P65161400070804290A0B0038100C0C040A0803000707040A793001300100000000366DA5J68EL9NB3F306",
  "030506323045006E2072423110408230814280251B9616466616060645XWWWW02606F6XgeWWWqWWWG0YeWm",
  "WWWW20XaWeWWaa00ZWcqWYW00Z///ypZd/pptV00036049A7B00"]
@[expose] def ext_kissat_plain_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0),
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 0),
   (("kissat_plain_calc_extend_cap", [i64], [i64]), 0),
   (("kissat_calc_scratch_cap", [i64], [i64]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 64),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0),
   (("kissat_zero_tables_part2", [i64], []), 144)]

@[expose] def hint_kissat_plain_init_state : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_plain_init_state : List (SigEntry × Nat) :=
  [(("kissat_plain_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 224)]

@[expose] def hint_kissat_plain_init_workspace : armIsa.Hints := _decH #[
  "454080G1H20013001000000001020063262606X00009040X//500001000"]
@[expose] def ext_kissat_plain_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_plain_init_state", [i64, i64, i64, i64, i64], [.bool]), 240),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_plain_delaying : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_delaying : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_compact : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_compact : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_eager_subsume : armIsa.Hints := _decH #[
  "00000000000010000000"]
@[expose] def ext_kissat_plain_no_eager_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_bin_otfs : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_bin_otfs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_no_large_otfs : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_no_large_otfs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_classify : armIsa.Hints := _decH #[
  "123010200212600000000V00001000"]
@[expose] def ext_kissat_plain_classify : List (SigEntry × Nat) :=
  [(("kissat_classify", [i64], []), 0),
   (("kissat_get_watermark4", [i64], [i64]), 0),
   (("kissat_set_watermark4", [i64, i64], []), 0)]

@[expose] def hint_kissat_plain_switch_mode : armIsa.Hints := _decH #[
  "22302100000001020020r10004000l/N00001000"]
@[expose] def ext_kissat_plain_switch_mode : List (SigEntry × Nat) :=
  [(("kissat_switch_search_mode", [i64], []), 192)]

@[expose] def hint_kissat_plain_restart : armIsa.Hints := _decH #["220000012610000000XV0000000"]
@[expose] def ext_kissat_plain_restart : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160)]

@[expose] def hint_kissat_plain_reorder : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_reorder : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_rephase : armIsa.Hints := _decH #["00000000000010000000"]
@[expose] def ext_kissat_plain_rephase : List (SigEntry × Nat) := []

@[expose] def hint_kissat_plain_simplify : armIsa.Hints := _decH #[
  "24002100000000040X10G000+V0000000"]
@[expose] def ext_kissat_plain_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160)]

@[expose] def hint_kissat_plain_deduce_uip : armIsa.Hints := _decH #[
  "XT73011003180I0030302J0H011K1L1F1B1C1M2N1951092508080I130220010H0116071H080208100A0411",
  "0803011601030G0311030G0305221103030103C0013001000000000000000014D191010424DT902000224D",
  "XAE152011014D01000094DXAEUOX6PXFNX4LX2KXCMX8B3H979G302AXO94DXAEUOX6PXFNX4LX2KXCMX8B2H7",
  "AX0204F4DUOYA7YCHYCQXO9XAEX6PXFNX4LX2KXCMX8BY96XR518Fue010614D01000314D01000B02002N204",
  "2X6630831332CQ222092355I43363422225572211A225542211K22224G6XH6P696aWWWWmXmmicsrgmWcZWa",
  "ngL0eWWWeWWWWWWWWnaXWmWWaWWWWWWXWWmXWWW00XWaWYaWXYWeeoWmWaaYaWmWWWaWWWWmaW00aWWWWWWWWa",
  "WWWWWWWWWWWW00Zx//z/t/xt/zx/lkh+//ntxt+////t///+dt/V0006A049A7BDEFG00"]
@[expose] def ext_kissat_plain_deduce_uip : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 64),
   (("kissat_analyze_literal", [i64, i32, i32], [.bool]), 0),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_plain_no_large_otfs", [i64, i32, i32], [.bool]), 0),
   (("kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], []), 0),
   (("kissat_plain_no_bin_otfs", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_kissat_plain_reduce : armIsa.Hints := _decH #[
  "Z2330319031923021302110211371K1B1R18100G0301031G201113130G28111G00690M221103020H0J0J0H",
  "1109090A020A0A0H0425160G19030A030314038248290J110808081H0H0812060802060806150G0G02090M",
  "09210101110211120N010N1818J024D5M1N2010124D5M02000314D1N1010134DON5M1L3010294DX1BT7X3R",
  "VKONRL5MX5P13901019T74DX1BX3RVKONRL5MX5P139010094DX1BT7X3RVKONRL5MX5P139010464DT7VKONR",
  "L5M1B601009T74DX1BX3RVKONRL5OX5P25690201AT74DX1BX3RVKONRL5OX5PY8815Am0102EY25T74DX1BX3",
  "RVKONRL5OY88Y7MYD3X5PY690Ehm0002CT74DX1BX3RVKONRL5OX5PY88Y25Y7M0CYm0000EY25T74DX1BX3RV",
  "KONRL5OY88Y7MYD3X5PYM90EZm00065ON4DZ3BRL5M05000184DT7VKONZ3BRL5MZH32658020294DT7VKONZ3",
  "BRL5MZH3ZM5169010524DRL1N2010044DONRL5M04000344DONRLaM9040007040D1002XK2306X8231D52062",
  "U2210I22D1F2092F2656Z760686M6C59N686364646161616XWWWWWWYWWWWWWaaWpiXmWWWWiWWWWeWWnZYmb",
  "mWhWWoreWWWWYYmH0XeWWWWWWYeWWWWYWWaWWWemXWaXXWXYaWWWmaWWeWWWWWeWWmmW00aWggmWYXaWeeWXWW",
  "YWWWWeWmoammWnYWWWeYWmaWWWWWaYmeeW00amWpaWWWeWWaWWWaeuWnXWWamWfWWWWWWWWWWWW00/ylt/ZW//",
  "xyp/ll/z//x/xd/l++xs+/+zx/udlx+/tZ////tu/ll/V0002B049A7BDEFGH00"]
@[expose] def ext_kissat_plain_reduce : List (SigEntry × Nat) :=
  [(("kissat_isqrt", [i64], [i64]), 0),
   (("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_plain_no_compact", [i64], [.bool]), 0),
   (("kissat_compute_and_set_tier_limits", [i64], []), 144),
   (("kissat_mark_reason_clauses", [i64, .bool], []), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_sort_reducibles", [i64, i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_sparse_collect_reduce", [i64, .bool], [i64]), 464),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_plain_classify", [i64], []), 16)]

@[expose] def hint_kissat_plain_learn_clause : armIsa.Hints := _decH #[
  "Z8391C160710011F0F18080325050G0A1J0J032303040I3A6J0J0H2H0H040I330G32630A0F23080303180G",
  "13180304130213080303180G110203022302100B41110131020J0208020302101105041103020213041320",
  "00080103080802100333120002081H43021301J00130010000000000000000000000164D5BB6C779IF1568",
  "10174D5BB6C7IF79K83ST57Y832074D5BB6C7IF79K82J57Y821094D5BB6C7IF79K89CE04ST539Y842194D5",
  "BB6C7IF79K89CE03ST59Y8323A4D5BB6C7IF79K89CE0XE33ST5AY832474DB6C7YCMYBP795B07400074DB6C",
  "7YCMYBP795B07400274DB6C7YCMYBP795B07400654DYBP79B6C7155G10074DB6C7ZHBYCMYBP79157C10184",
  "DB6C7ZHBYCMYBP79ZN508C00184DB6C7ZHBYCMYBP79ZN5138C10A54DaB5C7YBP7905400254DaB5C7YBJYBP",
  "1854115040B1002YI2308020D2XQ2092YA22309D6XH6O60686F606Y56U6YXXmmWhoWWZeeWWWmWWWWWXumXm",
  "WYYWmYnXWYcWWWiiWWieWuoaL0YaeWWWWWWWWWWWWmWaWWWWWWWnWaWWmaWYeWWW00aaWWWWWeaWXXfYaWmYfe",
  "bYWWaaqeWYWmaWWWWemoWWeoWXaWWm00mWWfmYWXWWWWWWWWWWWWmWWmWWmWWeWeWWYWWWbaWWbWWgWW00//tt",
  "//w//lt/yjjvt+/xilrx//tsdZ/x+ln/x//kkh//kh/zt/+/V00017049A7BD00"]
@[expose] def ext_kissat_plain_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_determine_new_level", [i64, i64], [i64]), 0),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 160),
   (("kissat_defrag_vectors", [i64], []), 128),
   (("kissat_plain_reduce", [i64, .bool], [i64]), 1120),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_reduce_purge", [i64], [i64]), 944),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_plain_no_eager_subsume", [i64, i64], []), 0)]

@[expose] def hint_kissat_plain_analyze_reasons : armIsa.Hints := _decH #[
  "ZO2302191J040J15171M161K1L0243030G1H012B180G280A02282000000G2H021H010G2B12212F0T040T22",
  "000A4303030G2312120303030G280218010G0023030300080I1C1J0A0J000I03030C0H0A5303030G280218",
  "010G082303000G0H0A0S0G000A0304041323030G1304030203030G130A30000G130004K000000018H7F599",
  "L6JM4DNKPL1B80100AH7F5994DDJL6JMNKPL2Y01U2B8A0201BH7F5994DDJL6JMNKPLS82Y01U1BB01038F59",
  "9H74DNKJML6PL1B801019H7F599L6JM4DNKPL2Y01U2B890201AXI8H7F599L6JM4DNKPL2Y01U1BA01064F59",
  "9H74D0400026F599H74DY6BYBF060000CNK99JMF5H74DY6BYBFYETL6PL2Y01U20SC0202ENK99JMF5H74DY6",
  "BYBFYETYLSYK0L6PL2Y01U13E0111DNK99JMF5H74DY6BYBFYETL6PLYLS2Y01U0D0000E4DH7F599L6NKJMY6",
  "BYBFYETYLSPLYV32Y01U0EaW0009F4DH7F599L6a2CNKJMY6BYBFYETYLSZRJPL2Y01U2H0FaW0221G4DH7F59",
  "9L6a2CNKJMY6BYBFYETYLSZRJPLa602Y01U0GqW00095F599H74DY6B13501015F599H74DY6B0500024F599H",
  "74D13401014F599H74D0400025F599H74DbO305000102002GXA616D6Q6XF6P63656664616X262686I6XD6a",
  "ZWaWWWecWWWWWWXmWmuZmWWXeWZWXXmWmiXmXmWYWiWeiXmWmXmecXgrYH0eXWaXXWeYWWYYaaeWXaaYWWWeeY",
  "WWYeeaYaXWWaWeWeWoYXWWaYWYYWWWWW00aWmYWmmaXWWnXYYaWWoYXWXWaaXWWXaaYXYWmXYWWeaWfXWmWoXW",
  "XXWaWWW40XWWWWWWYWWWWWWWmWWeXmWZWeWXWWWmemaWmWWWWWaWWaWmWWWmWYWWWW00ln+/x++/tz/+zzvxp/",
  "+xxz/z/ptyl/zttxzx+/zxt/lt/jz+/+xy/zz/t//lN00009049A7BDEF00"]
@[expose] def ext_kissat_plain_analyze_reasons : List (SigEntry × Nat) :=
  [(("kissat_plain_delaying", [i64, i64], [.bool]), 0),
   (("kissat_decision_rate_allow", [i64], [.bool]), 112),
   (("kissat_reduce_delay", [i64, i64], []), 32),
   (("kissat_bump_delay", [i64, i64], []), 32)]

@[expose] def hint_kissat_plain_analyze_failed : armIsa.Hints := _decH #[
  "b7281302011313000T000I171V1X03X1230213021J1F151U1923012303001H0G1X21S0S000G0X202030133",
  "030I20021001000G0H23030H1C0G3301232001010300030I000I2H021H010H2303330213010323030H3651",
  "162H03030I13020121010M0G2B2X2330112030X30X40G1X51X2040X20X30G0X553020103030I2002100100",
  "0G0S2X30X30S1C0G03010H0H0I2X2021X2010X20G0S23030S410S3I2B1230230X601090G13011303030213",
  "0113031303N00130010000000000000006B4DK7X95GT68XD9X5JMVXBUOX0X7F2H3B8203E4DK7X95GT68XD9",
  "X5JMVXBUOX0X7FY1X2XTS2Y01633HCEaW8353F4DK7X95GT68XD9X5JMVXBUOX0X7FY1X2XTSY7C2Y0161HFiW",
  "8109D4DK7X95GT68XD9X5JMVXBUOX0X7FZB0ZE01HDYW810454DK7X95GT682BA5820014D01000054DK7X95G",
  "T681B58100B4DK7X95GT68XD9X5JMVXBUOX0X7F4SB6MB8481E4DK7X95GT68X5JX7FaFSXD9MVXBUOX0aGBaI",
  "M26HEeW8220E4DK7X95GT68aFSXD9X5JMVXBUOX0aGBaIMX7F16EaW8105E4DK7X95GT68b06X5JX7FaFSXD9M",
  "Vb1HXBUOX02BMEYW8223E4Db9Bb06bAMK7X95GT68XD9X5JMVXBUOX0X7F2SAEY8200E4Db9Bb06bAMK7X95GT",
  "68XD9X5JMVXBUOX0X7F2S3EY8204Ib9B4DK7X95GT68b06bAMXD9X5JMVXBUOX0X7Fb1HbVX5bQX22Y01X42SC",
  "IYmaG220Jb9B4DK7X95GT68b06bAMXD9X5JMVXBUOX0X7Fb1HbVX5bQX2c1C2Y01X41SJcmaG10G14D0100004",
  "4DK7X95dTB194010254DK7X95dTBe0905000314D01000114D01000102002VXP6563626R6561616XI6J616F",
  "6V6C6465626T6561636A6L6561686J6K6C6I646emmaWXXWWXsWpWWWWWWuWacWWWWWuWacWXuWgWeycWWWXWu",
  "WqWZWeiZWeiWWjmWyWZWWmuWWWqeurgqevwqXe50XWaWeYWWWWWWWWWWWWXXWWWXWWWXXWWeWWWWWWWemWWWWW",
  "WWWWWWWWWWWWWWWXWWWaaWWaWWWWWWWWWWWWW00mYWaXWqWaWeWWYWWWmmmnWWmWWmmmnaWnWmoWWagWqeWeWW",
  "WXXWWXXXabWWYWmWYYYYXYeXWYWWXYYWXWYG0oWXWWWWWWeWWYWWWWWeWWYWWuiYWeiYWWWWYeWWWXWWaXWWaW",
  "WWWWiWXWWWeWWcaWWWWWWWeWWW00Z////+/x/ty+t/t/lt/xl/++++y/+l/++++yt+j+cx//th+tl/l///zz//",
  "zzydn//x+l/xxxxzxWqlx//zxx/z/wV00007049A7BD00"]
@[expose] def ext_kissat_plain_analyze_failed : List (SigEntry × Nat) :=
  [(("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 128),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144)]

@[expose] def hint_kissat_plain_analyze_core : armIsa.Hints := _decH #[
  "XL2310150582191101010301110101180103011301130201030103030302030101030004000A1313130G03",
  "0103031301030303010303A00130010000000000000000000000044D6P8OB5194010824DX1902000124DX1",
  "90200011X690100035M94D6P8OB50500015M94D6P8OB505000602002H4302311J2042D2042XD4260211722",
  "10866C6XM6I646M6A676mqWWWWWWWYWWWWWWWW/yL0aWmWeaWWWWWWWWWWWWWWYWWWWWW00YWeWaYWWWnXeeXW",
  "YeeYWngfgXWW00aeWWWWWWWWWWWWWWWWW00Z/x/l/tx//+jyllz/xllx+yZiZz//V0002304900"]
@[expose] def ext_kissat_plain_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 336),
   (("kissat_plain_deduce_uip", [i64], [i64]), 208),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 368),
   (("kissat_plain_analyze_reasons", [i64], []), 192),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_plain_learn_clause", [i64, i64], [i64]), 1200),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_update_tier_limits", [i64], []), 160),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 304),
   (("kissat_plain_analyze_failed", [i64], [i64]), 352)]

@[expose] def hint_kissat_plain_analyze : armIsa.Hints := _decH #[
  "8200110013001200020013001000000001A23021M6naeWH080XWY4000l/z/xN0001000"]
@[expose] def ext_kissat_plain_analyze : List (SigEntry × Nat) :=
  [(("kissat_plain_analyze_core", [i64], [i64]), 1248),
   (("kissat_decision_rate_update", [i64], []), 144)]

@[expose] def hint_kissat_plain_preprocess : armIsa.Hints := _decH #[
  "E5302130163021103020301130103300130010000000000000001020020mWYrgae00I0aoeWWnW0000l/xsx",
  "l/+z/V00001000"]
@[expose] def ext_kissat_plain_preprocess : List (SigEntry × Nat) :=
  [(("kissat_set_configuration", [i64, i64], [.bool]), 64),
   (("kissat_config_flag", [i64, i64], [.bool]), 64),
   (("kissat_search_propagate", [i64], [i64]), 928)]

@[expose] def hint_kissat_plain_search : armIsa.Hints := _decH #[
  "YQ2301130213100411191101G3020301410103010301000200080A031102000100080A0000080A00121203",
  "01030I0705050303130203000G03030302000G030311020302000A03000302130311021103010303030311",
  "0233020301D0013001000000000000000014D01000114D01000514D35791030314D3579103035XB5XC7XD9",
  "4DXJ30500045XB5XC7XD94DXJ310501134XB5XC7XD94D04000244DXB5XC7XD904000244DXB5XC7XD904000",
  "444DXB5XC7XD904000302002YJ2301422109YI6X561616D6C6T6L636X//+YWeWYn10YWWWWWWWWWW80oWgWW",
  "WWmYmWmemYmaeWmmWafaWXWbWmofeXaWWWWqWmea40eWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWW00d/+x/Z//",
  "++/u/+lY/u/nl++//tjs+z/n++xjlzt///+d+/ltN00014049A00"]
@[expose] def ext_kissat_plain_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_plain_classify", [i64], []), 16),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_plain_reduce", [i64, .bool], [i64]), 1120),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_plain_reorder", [i64, i64], [i64]), 0),
   (("kissat_plain_rephase", [i64], []), 0),
   (("kissat_plain_simplify", [i64, .bool, .bool], [i64]), 176),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_plain_restart", [i64], []), 176),
   (("kissat_plain_switch_mode", [i64], []), 208),
   (("kissat_plain_analyze", [i64], [i64]), 1264)]

@[expose] def hint_kissat_plain_solve_bytes_seeded : armIsa.Hints := _decH #[
  "U610101030G030G0303030C04080H0011120J110102033113031F011H110330013001000000009549OPPDT",
  "E9O135010602042K430131802002523237228194211232B662626060606260606F6C6YXaWaWWWWWW00mWeW",
  "mWWWWW00eWaWgnaYXaL0aWWWWWWXio00d/+/l/t/YztvuoL000320400"]
@[expose] def ext_kissat_plain_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_plain_init_workspace", [i64, i64, i64, i64, i64], [i64]), 256),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 992),
   (("kissat_plain_preprocess", [i64], [i64]), 944),
   (("kissat_plain_search", [i64], [i64]), 1472),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes_plain : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes_plain : List (SigEntry × Nat) :=
  [(("kissat_plain_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1520)]

@[expose] def hint_kissat_solve_bytes_cfg : armIsa.Hints := _decH #[
  "261011001300100000805000/H0000000"]
@[expose] def ext_kissat_solve_bytes_cfg : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64]), 1536),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1664)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_config_mask_default,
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
   (("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]), 0),
   (("kissat_calc_scratch_cap", [i64], [i64]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 64),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0),
   (("kissat_zero_tables_part2", [i64], []), 144),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_classify", [i64], []), 0),
   (("kissat_get_watermark4", [i64], [i64]), 0),
   (("kissat_set_watermark4", [i64, i64], []), 0),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_analyze_reason", [i64, i32, i32], [.bool]), 64),
   (("kissat_analyze_literal", [i64, i32, i32], [.bool]), 0),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], []), 0),
   (("kissat_isqrt", [i64], [i64]), 0),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_compute_and_set_tier_limits", [i64], []), 144),
   (("kissat_mark_reason_clauses", [i64, .bool], []), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_sort_reducibles", [i64, i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_sparse_collect_reduce", [i64, .bool], [i64]), 464),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_determine_new_level", [i64, i64], [i64]), 0),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 160),
   (("kissat_defrag_vectors", [i64], []), 128),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_reduce_purge", [i64], [i64]), 944),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_decision_rate_allow", [i64], [.bool]), 112),
   (("kissat_reduce_delay", [i64, i64], []), 32),
   (("kissat_bump_delay", [i64, i64], []), 32),
   (("kissat_backtrack_without_updating_phases", [i64, i64], []), 128),
   (("kissat_bump_analyzed", [i64, .bool], []), 288),
   (("kissat_tick_reluctant", [i64], []), 0),
   (("kissat_update_smooth", [i64, i64], []), 144),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 336),
   (("kissat_shrink_and_minimize_impl", [i64], [i64]), 368),
   (("kissat_update_tier_limits", [i64], []), 160),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 304),
   (("kissat_decision_rate_update", [i64], []), 144),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 992),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1664)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode
