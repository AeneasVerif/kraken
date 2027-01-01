module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rax), (Reg64.rbx), (Reg64.rdi), (Reg64.r15), (Reg64.rsi), (Reg64.r12),
  (Reg64.r14), (Reg64.rbp), (Reg64.r8), (Reg64.r9), (Reg64.r13), (Reg64.rcx), (Reg64.r10)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.flag (CondCode.c)), (.gpr (Reg64.rsi)), (.gpr (Reg64.rdx)),
  (.gpr (Reg64.rdi)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rbp)), (.gpr (Reg64.rbx)),
  (.flag (CondCode.nz)), (.flag (CondCode.nc)), (.gpr (Reg64.r15)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r14)), (.flag (CondCode.z)), (.gpr (Reg64.r8)), (.gpr (Reg64.r9)),
  (.gpr (Reg64.r13)), (.slot 0 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 3 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_rd32 : x64Isa.Hints := _decH #["1100000000000030000000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : x64Isa.Hints := _decH #[
  "321020120020300220000000162001000009040X/50000000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : x64Isa.Hints := _decH #[
  "2241210020300221020230i50X000000Z/V00001200"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : x64Isa.Hints := _decH #[
  "2241210020300221020230i50X000000Z/V00001200"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : x64Isa.Hints := _decH #["3254202000U0000060dV0000000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : x64Isa.Hints := _decH #[
  "C41161708291909491907270140010001000000000000000535AA64B2C73123204045063B20700umWYWYJ0",
  "eWXWWam00aXaXame40eWWWWW00l/pytzo/YN000052674800"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : x64Isa.Hints := _decH #[
  "XD302900090D0D0D0D0D000D01000200020E0E1C1F170B13180312000D4111003D00030305010312000D10",
  "293500600100011000000000000008344QEUF1230100644QEUFSCX07X1B30356XG372844QEUFSCX07XD5X1",
  "BXC308dG004X3630331932A02001A62302912A2062302912A20dcWeWXuemaabeWWWW60XWWXYWWmWWWWWW00",
  "eYWmYWnXWeWWWorg80ZWWeYWeWWaWWZWWWW00X////lx+lx+jz/l//mWrhF0003326700"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : x64Isa.Hints := _decH #[
  "64D0C0A1D070020010001100000002060400750630202100000Y2000X/xR00004267400"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : x64Isa.Hints := _decH #["53203150D0500000000000YV0000000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : x64Isa.Hints := _decH #[
  "F370121101B01172A00000A0A3D270140010001000000000000000255G4CFBD0DH1751113040B5073E2301",
  "920810XmWiXfH0XWWWWWW00maWWaY40mWaWW00l+dt//tvN0001626748B00"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : x64Isa.Hints := _decH #[
  "930153E0D153523020310152253112300XwXQ0e00a00uWO0d//tV0000000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : x64Isa.Hints := _decH #[
  "9331408003910253001200000001352739410311100diXu50YWWWX00XWWaWG0ZaWu00y//t+V0000000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : x64Isa.Hints := _decH #[
  "U5C1A082B223004040000010104090009022B01182B2036000006064B01396002030022000000006476H5I",
  "7GBA9C136E1106477GBA9C6H5I23B6XI2363476H5I13361106476H5I7GBA9C23B6E232040BC02344300315",
  "0XxWWWWWWWzm50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0vWWWWWWWim00X++l//z//djr//+V0002626748B00"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : x64Isa.Hints := _decH #[
  "B252501109002031D151D1520010001000000006V230342311020C12421123072230422301X96qqqqmmYrg",
  "raD0eWWWWY00aaWWWWX0000l////tt////yV0002000"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : x64Isa.Hints := _decH #[
  "I700404000023030E3E0E040E043202000203000bWkXuu700000cWue20//////V0000000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : x64Isa.Hints := _decH #[
  "X38D0D21091B202710141G281A23060C460C1A01003C0C000C01003A0A000A1C0A2D0C2D40010001000000",
  "0046JB9JP76KVG5L06X8000BJB9JP76KVG5L7MT4TIR0RH1ABZ811502073J835A32C330345D4313301T2254",
  "722030dWdWWXmWcXrggqc30XWaXWWWWYaWaeWWWWWWW00aWXWWWWWYWWWXeK0ZWZWWWWWYWWWWWW00X/lz////",
  "t/y/////x///ycN0006626748B00"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 136),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 120),
   (("kitten_solve", [i64, i64], [i64]), 488)]

@[expose] def hint_cec_cone_dimacs_bytes : x64Isa.Hints := _decH #[
  "Y2540B00040B1C1F101517082B203E04040E0E2C0C003A0A040A0036060E060G1F10001G1G0G1G0A1G061G",
  "0F0B01103C0C000C00370700071B1B0B0C1B0710000C1000300100010046JN7BL5N1B4910096JN7BL5N7IL",
  "5LKJ0JM2FB9P22C020234834131C35036502071120A19433C321X1230A022A00230A22301020B1H2256822",
  "050kWyWWWWWZmkcXxWgm00eWWWWWWWWWWWWW00aWWWWWWWWWWXWW00eeYWcWiWmXXWXmcYWnWWW80Z///////p",
  "//////////z//V0007626748B00"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : x64Isa.Hints := _decH #[
  "XH53000F030314201517082B2E3F02020F0F2C0C003A0A020A0036060F060G7A162B01103C0C000C003707",
  "00073C17300C30300100010054B6JM7BL5N145I100A4K6JM7BL5N7HK5KMI0II24BAXI228043500636634A3",
  "0C365020318632C311336XD20312226312256822050meWXuZmWWWXudZWzmbf00XWWWWWWWWWWWW00mWWWWWW",
  "WWWmW00uXmWWWWuZXWemWW80d//////+l////////+//V0007626748B00"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : x64Isa.Hints := _decH #[
  "A70000118341315051E2D200100010000000030A0B908C04007502302061L20610Xbgm2000aG080+///sV0",
  "000626748B00"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_cone_refute : x64Isa.Hints := _decH #[
  "C5D000D01070B01002909000940017001000000000000000454CD7EB768E05E0040608C065073M23090204",
  "0420210cW00mYWW00nee9000///+zle1000152674800"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]), 600),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1832),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : x64Isa.Hints := _decH #[
  "F79291000090E0D0E1C0D0009102952300100010000000025NC5B4786LH1A5A11408089040065023L23090",
  "2041623090dWcWXWfJ0XWeWWeWW00eXaWY40ZWWWWWW00d///lztZvN000152674800"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1896)]

@[expose] def hint_cec_fold_miter_xor : x64Isa.Hints := _decH #[
  "D201C282B2A05050A0A3D1D0B113001G0011000000004478C606H2GB4023502023823019208102001320B1",
  "0aWWcXL0mWWWW00eoWWY00YW00X/cx//xV0001626748B00"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : x64Isa.Hints := _decH #[
  "5500828281D2001000100000000204075023E20610Zc70YeWW00XaeG000X//ztkV0000326700"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1896)]

@[expose] def hint_cec_sim_cut_word : x64Isa.Hints := _decH #[
  "A2D0D0D0D0D0D0402180010010001000mW0000XgL0aW00/zyW10000000"]
@[expose] def ext_cec_sim_cut_word : List (SigEntry × Nat) := []

@[expose] def hint_cec_sim_map_cut_cone : x64Isa.Hints := _decH #[
  "U471A184D1903380B2B0601361F08242048250E0E05050E4D054D0222040150020200220000000044C6GAA",
  "871B4211054C6G5HAA872B65623764C6GAA87X26X4F22462232040B0073923050ulZuZdsWqWWWukaWY50mW",
  "WWWWWWWWmWmWWWaW00eWmaWWeWYWWWeWmfWa00eZWuXXYWWWWWeYWWW00//d+/t//l/x///d+/b/tV00016267",
  "48B00"]
@[expose] def ext_cec_sim_map_cut_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80)]

@[expose] def hint_cec_sim_chunk : x64Isa.Hints := _decH #[
  "YK771C1B1A081641030809061025340F0F0404180518020E3F3F450434420504353F05050F0F1802180E04",
  "3535420F354E0200090110253504040505180E180F0634344E05354F0E0001180018050232400333450D50",
  "9B7FB6K5M8GDCHA737H09iS000B8G737HB79F9IFB6K5MDCHA14BjN1124B7FB6K5M04C0008B7FB6K5M8GQ3D",
  "CHA108XS1129B7FB6K5M8GQ3DCHAT6109fS1160830C3300B900C923251231A62200aV2252222030dtdtYeW",
  "+y+zuoXxWWdtdtkamkydtdtkamkuWWZmYL0XWWWWWWWWWXeWWWWWWWWWWWWWWWWWWfXWWW00mWWWWWWWWWqWWW",
  "WWWWWWWWWWWWWWWammWm00XpXpWWWciciuWWvWWXpXpcWWciXpXpcWWceWWXmW00l///s+l////zt//+Z/////",
  "j////////j///o+/+/V0004626748B00"]
@[expose] def ext_cec_sim_chunk : List (SigEntry × Nat) :=
  [(("cec_sim_cut_word", [i32, i32], [i64]), 0)]

@[expose] def hint_cec_check_equiv_sim : x64Isa.Hints := _decH #[
  "X3692929090C0006001E0E0100140401143G0D0009000950054D054D000001000819270150010001000000",
  "000000000664BX0K5IX4G8C961A6XS1169XBAX0K5I4BXDMXVHX4G8C96179lL1180608A079063X543333154",
  "433331502041R42332511430132064233251A42332510dnymWWZqaYWcC0XXWWWWWWWaWWWWWWWW00mWeWmeY",
  "WWYYeXWmXeH0XXmiWWWXmmeqW00d//+l/l+tlx//xxlz+ZzcT0004626748B00"]
@[expose] def ext_cec_check_equiv_sim : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32]), 144),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_cec_compute_layout : x64Isa.Hints := _decH #[
  "XT2205091900012303050E1202070F02020B0000000C1A0A1F0F0F0F000F1001020F01131F1B1C1C131E03",
  "1E0C1C000505090502090E020105050109151C40010001000000000244621022110344627510361102YN5l",
  "////////mWW0A6aoWWWaeofaoWeYeWYXWW10YW00qWWWWWWWWnWWWWWWXa80aYXWWWWWeYyZsWWWW00X//+Ypd",
  "/////+b//////ztF00004267400"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : x64Isa.Hints := _decH #[
  "P2528102300193110201115281020111528000059102011000090000000024465102011024465102011214",
  "4010000244651020112144010000244U51020112144010000244XA510201100XgmauagqcmpWwYiZXZWP0mW",
  "WWWWYWWWeWWaWW00eWeWWeXWXWaWaYWX00eWWWWWXWWWaWWXW00l//d/l//ly/z/p/tv/zV0000000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : x64Isa.Hints := _decH #[
  "F2A17072150090009072C03030C071140010001000000000000000024B6A172011202063B20700aXmWWZ50",
  "mWWXaW00eWYeWa00imWWW00Z/d/xl/tV00004267400"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : x64Isa.Hints := _decH #[
  "F2A38501900090C2B03030B0C11300D400100010000000001470100002476A1C2011202023920600XuYWuY",
  "WWT0eWWWfW00aWXaWX00ceWWW00Xt/p/zt/zV00004267400"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : x64Isa.Hints := _decH #[
  "D38282920092D092B05230505052001000100000000502023A2060420C04230C922C00aYneWWWW00nWWWWa",
  "YYY20Ymmee80XuaWWeWW00X//////u+lllF000122600"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 40),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : x64Isa.Hints := _decH #[
  "XG4716281A000100141A00001B2B1931102503030505224303024505030011141E08102503030505024303",
  "0245050800018001000100000000034C87A61B3011056H5G4C87A61B5211166H5G4C87A6EB106X21122874",
  "C02000034C87A610301123Y4E87Y241031113040B507392300722000+dmcWqaZu+ucXmpWaWZ50YWWWWWWWm",
  "WWWWWWYWWWWW00XaWWWWYWeWWWWWYXWWWea00cXmYWWWWuceYWWXWaWW00Zyp////x/d/////xy///ltV00016",
  "26748B00"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : x64Isa.Hints := _decH #[
  "D210B182B0802051310010001052001000100000000204065023620500eWYmW80YWWWa00YeXWH0XWWW00d/",
  "/vlz+T000022600"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : x64Isa.Hints := _decH #[
  "R38284D0D0D0D0D110B182B08110B18A00F000B0B08110B188B08183001000100000000T0100010D020238",
  "2060X9231022320223302209012309020A012290I23002231022320220900XWWWWWWaWWXWWWWXJ0YWWWWWW",
  "WWWWWWWWWWWWam00eYWWYaXWWWWemaYabgmY40oWWWWWWWWWWWW00d//lx//xtz////k/txtmW/xN000422600"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1928),
   (("cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool]), 240),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 1960),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : x64Isa.Hints := _decH #[
  "X6222D1412150502082905090508132E0E0E0E3F0F0F0E3F0F0F0E3F0F0F03090113250505030160010001",
  "000000000000000434780H203600044780H2B4134611254780H2B4O5135M111020230YWWiWWkXudWuWWYWb",
  "e10nWWbWWWWWWWXYWqWW80mWYmWWWWWWenWYWY00XaWXcaupYeWeWWWW00d/+l/ul//////kj/v/xV00001200"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1896)]

@[expose] def hint_cec_init_ctx : x64Isa.Hints := _decH #[
  "D6D0D0118020105019D0D0F015830017001000000006147010001020230reaWbeXgrgmY00eWWWWWWeWWWWW",
  "00aWWqWWWWaL000//////t/wt///wsL00001200"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_run_ctx : x64Isa.Hints := _decH #[
  "B400D282B11200828280010400100010000000011470100001471B10111020230ZccYWc70eeW00emaWeG00",
  "0Z/tk/p/kV000022600"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 2024),
   (("cec_check_empty_hints", [i64], [.bool]), 1912)]

@[expose] def hint_cec_check_bytes : x64Isa.Hints := _decH #[
  "17D10010001010G0D505A0AC0CD0D303909000D000002000ZR0000000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248),
   (("cec_run_ctx", [i64], [i64]), 2056)]

@[expose] def hints : List x64Isa.Hints := [hint_cec_rd32, hint_cec_rd32_at, hint_cec_next_u32,
    hint_cec_hint_u32, hint_cec_subst_lit, hint_cec_read_cone, hint_cec_mk_and,
    hint_cec_aig_xor, hint_cec_aig_or, hint_cec_strash_step, hint_cec_map_local,
    hint_cec_clear_local, hint_cec_assign_cone_vars, hint_cec_init_kitten,
    hint_cec_fill_gate_lits, hint_cec_cone_refute_kitten, hint_cec_cone_dimacs_bytes,
    hint_cec_write_cone_dimacs, hint_cec_cone_refute_kissat, hint_cec_cone_refute,
    hint_cec_check_equiv_sat, hint_cec_fold_miter_xor, hint_cec_check_output_sat,
    hint_cec_sim_cut_word, hint_cec_sim_map_cut_cone, hint_cec_sim_chunk,
    hint_cec_check_equiv_sim, hint_cec_compute_layout, hint_cec_init_tables,
    hint_cec_parse_gates, hint_cec_parse_outs, hint_cec_parse_problem, hint_cec_eval_orig_cex,
    hint_cec_check_cex_pi, hint_cec_exec_hint_op, hint_cec_check_empty_hints, hint_cec_init_ctx,
    hint_cec_run_ctx, hint_cec_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kitten_max_vars", [i64], [i64]), 0),
   (("kitten_init", [i64, i32], []), 136),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 120),
   (("kitten_solve", [i64, i64], [i64]), 488),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core
