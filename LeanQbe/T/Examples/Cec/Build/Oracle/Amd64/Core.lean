module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rax), (Reg64.rdi), (Reg64.r15), (Reg64.rsi), (Reg64.r12), (Reg64.rbx),
  (Reg64.r14), (Reg64.rbp), (Reg64.r8), (Reg64.r9), (Reg64.r13), (Reg64.rcx), (Reg64.r10)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.c)), (.gpr (Reg64.rbp)), (.gpr (Reg64.rbx)), (.flag (CondCode.nz)),
  (.flag (CondCode.nc)), (.gpr (Reg64.r15)), (.gpr (Reg64.r12)), (.gpr (Reg64.r14)),
  (.flag (CondCode.z)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.rdi)),
  (.gpr (Reg64.r13)), (.slot 0 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 3 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_rd32 : x64Isa.Hints := _decH #[
  "E1000110112021303010002000300000f400000XgW00d//V0000000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : x64Isa.Hints := _decH #[
  "32403041002020020162001000009040/50000000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : x64Isa.Hints := _decH #[
  "220131002020020242302422200i50X000000Z/V0001000"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : x64Isa.Hints := _decH #[
  "220131002020020242302422200i50X000000Z/V0001000"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : x64Isa.Hints := _decH #["3214303000U0000060dV0000000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : x64Isa.Hints := _decH #[
  "C4415160728180848180626042001000105359A54A2B631221040340520umWYWYJ0eWXWWam00aXaXame40i",
  "WWWWW00Z/pytzo/YN000056573800"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : x64Isa.Hints := _decH #[
  "X7302800080C0C0C0C0C000C04000200020D0D1E13160A101721200C14144C000101020400283200300100",
  "01186SE4FQDU3X06X1A2126XG2328SE4FQDU3X06X72X1AX6108dG002X3831930232A334582912202A22430",
  "yuWW+aeuabeWWWW60mWWnWWWWWWWWW00XWeXWeoWeWWWorg80iWXWcWWiWWZWWWW00X///z/dz/cx/l//mWrhF",
  "000426500"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : x64Isa.Hints := _decH #[
  "64C03021C0002100100010606062320314222410220202301020011221000000Y2000/xR00031600"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : x64Isa.Hints := _decH #["5330211000000000000000ZV0000000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : x64Isa.Hints := _decH #[
  "F360424101A041623000003093C2004200100010255G4BFAD0DH1651113040B4072E2301920810XmWiXfH0",
  "XWWWWWW00maWWaY40mWaWW00Z+dt//tvN0001665738B00"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : x64Isa.Hints := _decH #[
  "932113E0C11312003001015321011231020100XwXQ0e00a00uWO0d//tV0000000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : x64Isa.Hints := _decH #[
  "N31120700380008102F3F3F3F3F3F3F300F0814102F3004400000001353719210311103537192103111035",
  "3719210311100ZsWWkyzvxpsWXu50XWWaeWWWWWWWWeX00mWYaWWWWWWWYaWG0XpWYckiyvvpXWu00kl/xp///",
  "////vt+V0000000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : x64Isa.Hints := _decH #[
  "U5B19072A23300F0F000004040F080008032A04172A2033000003054A0438500202002006466H5I7GB99B1",
  "26E1006467GB99B6H5I22A6XI2263466H5I12361006466H5I7GB99B22A6E222040BC062443003140XxWWWW",
  "WWWzm50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0vmWWWWWWiu00++l//z//djr//+V0002665738B00"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : x64Isa.Hints := _decH #[
  "B212104109003021C111C111001000106V230242311020C12421122072220422201X96qqqqmmYrgraD0eWW",
  "WWY00aaWWWWX0000d////tt////yV0002000"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : x64Isa.Hints := _decH #[
  "I700F0F000022020E3E0E0F0E0F3303000302000bWkXuu700000cWue20//////V0000000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : x64Isa.Hints := _decH #[
  "X38C0C24081A2026101F1G271922050B450B1904003B0B000B0400390900091B092C0B2C30010001046JA9",
  "JP66KVG5L06X8000BJA9JP66KVG5L7MTFTIR0RH19BZ811502072J835A32C330344D4312301T2244722030d",
  "WdWWXmWcXrggqc30XWaXWWWWYaWaeWWWWWWW00aWXWWWWWYWWWXeK0ZWZWWWWWZWWWWWW00/lz////t/y/////",
  "x///ycN0006665738B00"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 104),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 56),
   (("kitten_solve", [i64, i64], [i64]), 504)]

@[expose] def hint_cec_cone_dimacs_bytes : x64Isa.Hints := _decH #[
  "Y25F000D0F0A1B1B101116072A203E0F0F0E0E2B0B0039090F090035050E050G1D10001G1G0G1G091G051G",
  "0D0A04103B0B000B00360600061A1A0A0B1A0610000B1000300100010046JN6BL5N1A4910096JN6BL5N7IL",
  "1LKJ0JM2DA9P229020624834A31C350364A433C321X3230A022A00230A22301I2246822050kWyWWWWWZmkc",
  "XxWgm00eWWWWWWWWWWWWW00aWWWWWWWWWWXWW00eeYWcWiWmXXWXmcYWnmWW80Z///////p//////////z//V0",
  "007665738B00"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : x64Isa.Hints := _decH #[
  "XH52000F02021F201116072A2E3D03030D0D2B0B00390903090035050D050G79152A04103B0B000B003606",
  "00063B16300B30300100010054A6JM6BL5N1F5I100A4K6JM6BL5N7HK1KMI0II2FAAXI22A04350052523420",
  "430C364020216432C31112335XD20212225312246822050meWXuZmWWWXudZWzmbf00XWWWWWWWWWWWW00mWW",
  "WWWWWWWmW00uXmWWWWuZXWeuWW80d//////+l////////+//V0007665738B00"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : x64Isa.Hints := _decH #[
  "A7F0F04173F1211011E2C10010001040A06231432033C3495230104041210F23010Xbgm2000aG080k///sV",
  "00051600"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1816),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_cone_refute : x64Isa.Hints := _decH #[
  "C5C000C04060A040028080008200100010464BD6EA717I8D06U0040831C0A9054072M232A0430009042061",
  "0cW00mYWW00nee9000d//+zle10003365700"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]), 616),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1880),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : x64Isa.Hints := _decH #[
  "F7828100008030C031A0C000810285320010001025NA564F8ELM1B5A10502064L632430231906071220291",
  "52324243023190dWcWXWfJ0XWeWWeWW00eXaWY40ZWWWWWW00Z///lztZvN0003365700"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1944)]

@[expose] def hint_cec_fold_miter_xor : x64Isa.Hints := _decH #[
  "D201B272A23010103093C1C0A1420010001004468B606H2GA402240206262301B2081020010aWWcXL0mWWW",
  "W00eoWWY00ZW00/cx//xV0001665738B00"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : x64Isa.Hints := _decH #[
  "5500727271C100100010402062D231422301020010Zc70YeWW00XaeG000//ztkV00021600"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1944)]

@[expose] def hint_cec_sim_cut_word : x64Isa.Hints := _decH #[
  "A2C0C0C0C0C0C0F03170010010001000mW0000XgL0aW00/zyW10000000"]
@[expose] def ext_cec_sim_cut_word : List (SigEntry × Nat) := []

@[expose] def hint_cec_sim_map_cut_cone : x64Isa.Hints := _decH #[
  "U4619174C1802370A2A0004351D072F2047210E0E01010E4C014C03230F044002030022044B6GA9861A421",
  "1054B6G5HA9862A55623764B6GA986X25X4D23F62232040B0072723040ulZuZdsWqWWWukaWY50mWWWWWWWW",
  "WmWmWWWaW00eWmaWWeWYWWWeWmfWa00iZWuXXZWWWWWiZWWW00l/d+/t//l/x///d+/b/tV0001665738B00"]
@[expose] def ext_cec_sim_map_cut_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80)]

@[expose] def hint_cec_sim_chunk : x64Isa.Hints := _decH #[
  "YL761B1A19071G440207080710213F0D0D0F0F1701170E033D3D410F3F4E010F313D01010D0D170E17030F",
  "31314E0D31430E000108041021310F0F0101170E170D0G3F3F4E01314D0E0004170017010333400232410C",
  "509B6FA6K5M85DBH9727H09iS000B85727HB69D9IFA6K5MDBH91FBjN1124B6FA6K5M04C0008B6FA6K5M85Q",
  "2DBH9108XS1108B6FA6K5M85Q2DBH9108XS1150830C33008900C9431A32482200b22242222030XzvzuoWdt",
  "dtkamkuWW+y+zuoXxm+y+zuoXxWWWZmYL0eWWWWWWWWWeWWWWWWWWWWWWWWWWWWWXXWWW00aWWWWWWWWWbWWWW",
  "WWWWWWWWWWWWWWWqmmWm00iuiuWWXpXpdWWciWmciciyWWvmciciyWWvmWWXmW00Z///ztp/////j///m/////",
  "zt///////zt//+Y+/+/V0004665738B00"]
@[expose] def ext_cec_sim_chunk : List (SigEntry × Nat) :=
  [(("cec_sim_cut_word", [i32, i32], [i64]), 0)]

@[expose] def hint_cec_check_equiv_sim : x64Isa.Hints := _decH #[
  "X3682828080B0005001E0E04001F0F041F3G0C0008000850014C014C0400000007182604300100010664AX",
  "0K5IX4G8B95196XS1069XB9X0K5I4AXDMXVHX4G8B95169l41180608A079052X443323145433231402031R4",
  "2232411430132064223241A42232411Y25l///////////QdnymWWZqaYWcC0XXWWWWWWWaWWWWWWWW00mWeWm",
  "eYWWYYeXWmXeH0cXmiWWWXmmeqW00X//+l/l+nlx//xxlz+ZzcT0004665738B00"]
@[expose] def ext_cec_check_equiv_sim : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32]), 144),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_cec_compute_layout : x64Isa.Hints := _decH #[
  "XT2301081800042202010E1303060D03030A0000000B19091D0D0D0D000D1304000D04121D1A1B10121E02",
  "1E0212000101080103080E0304010104081112300100010024F63102211034F637110361102YN5l///////",
  "/mWW0A6aoWWWaeofaoWeYeWYXWW10YW00qWWWWWWWWnWWWWWWXa80aYXWWWWWeWzZsWWWW00//+Ypd/////+b/",
  "/////ztF00004657300"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : x64Isa.Hints := _decH #[
  "P2127102200183410201411271020141127000058102014000090000000024F61102011024F61102011214",
  "F01000024F61102011214F01000024FU1102011214F01000024FXA110201100XgmauagqcmpWwYiZXZWP0mW",
  "WWWWYWWWeWWaWW00eWeWWeXWXWaWaYWX00iWWWWWXmWWcWWXm00l//d/l//ly/z/p/tv/zV0000000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : x64Isa.Hints := _decH #[
  "F2916062450080008062B02020B0614200100010024A69162011202052B20700aXmWWZ50mWWXaW00eWYeWa",
  "00iuWWW00/d/xl/tV00004657300"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : x64Isa.Hints := _decH #[
  "F2937501800080B2A02020A0B14300C3001000100146010000246691B2011202062920500XuYWuYWWT0eWW",
  "WfW00aWXaWX00ciWWW00t/p/zt/zV00004657300"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : x64Isa.Hints := _decH #[
  "D37272820082C08220321030303100100010802062A2300420401220022314020C062200122410aYneWWWW",
  "00nWWWWaYYY20Ymmee80XuaWWeWW00//////u+lllF00021600"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 40),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : x64Isa.Hints := _decH #[
  "XG4116271D000400101D00001D2E18341022030302022E43030E42020300141E1D071022030302020F4303",
  "0F4202070004700100010034F81A61E3011056J534F81A61E5211166J534F81A6EE106X21122814F020000",
  "34F81A610301123Y4D81Y2E103111582350922050A34432230C31933A022A3282442222C02910+dmcWqaZu",
  "+ucXmpWaWZ50YWWWWWWWmWWWWWWYWWWWW00XaWWWWYWeWWWWWYXWWWea00cXmZWWWWuceYWWXmcWW00Xyp////",
  "x/d/////xy///ltV00061600"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : x64Isa.Hints := _decH #[
  "D240117210703011210040004011001000104040C40625230C02040122C00eWYmW80YWWWa00YeXWH0XWaW0",
  "0Z//vlz+T00011600"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : x64Isa.Hints := _decH #[
  "R37274C0C0C0C0C1403172307140317A00D00010107140317800717200100010T0100010L02062A2300020",
  "4012200I230422240C23041232022330223402209012319020A01229122240E23040231022320223302209",
  "0122400XWWWWWWaWWXWWWWXJ0YWWWWWWWWWWWWWWWWWWam00eYWWYaXWWWWemaYabgmY40oWWWWWWWWWWWW00Z",
  "//lx//xtz////k/txtmW/xN00051600"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1976),
   (("cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool]), 240),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 2008),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : x64Isa.Hints := _decH #[
  "X5232C1F1112020107280208122E0E0E0E3D0D0D0E3D0D0D0E3D0D0D020E0804122E0E0E02044001000104",
  "34680H103400044680H1BF124411044680H1BF1244111020620eWXmWWyZmkXmWYWbe10YaWWmWWWWWWWYWqW",
  "W80YWWgWWWWWWWnWYWY00auXYifncaueWWWW00d/v//X//////+j/v/xV00001600"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1944)]

@[expose] def hint_cec_init_ctx : x64Isa.Hints := _decH #[
  "D6C0C0417030104049C0C0D04572001000106146010001020620bgXWXgWbgrgWY00YWWWWWWXWWWWWW00XWW",
  "omWWWgaL000Z/////z/+Y////WsL00001600"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_run_ctx : x64Isa.Hints := _decH #[
  "B400C27201420072727001030010001011460100001461A10111020620ZccYWc70eeW00emaWeG000X/tk/p",
  "/kV000026500"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 2072),
   (("cec_check_empty_hints", [i64], [.bool]), 1960)]

@[expose] def hint_cec_check_bytes : x64Isa.Hints := _decH #[
  "17C10010001010G0D404A0AC0CD0D202909000D000002000ZR0000000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248),
   (("cec_run_ctx", [i64], [i64]), 2104)]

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
   (("kitten_init", [i64, i32], []), 104),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 56),
   (("kitten_solve", [i64, i64], [i64]), 504),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1816)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core
