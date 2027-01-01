module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X16))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X29))),
  ((XRegOrSp.reg (XReg.X4)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X15)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 0 .w64), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.slot 1 .w64), (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X12))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_rd32 : armIsa.Hints := _decH #["1100000000000030000000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : armIsa.Hints := _decH #[
  "32102032002020022000000016200112600009040X/50000000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : armIsa.Hints := _decH #[
  "420122000100202002210202118650X000000Z/V00001200"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : armIsa.Hints := _decH #[
  "420122000100202002210202118650X000000Z/V00001200"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : armIsa.Hints := _decH #["42430020000156E00000X70dV0000000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : armIsa.Hints := _decH #[
  "E3001151607280008084800083601400100010000000000000005359A54A2B63123204030021B20401X46y",
  "WWWWYH0eWXWWam00aXaXame40iWWWWW00l/pydzm/YN000052543600"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : armIsa.Hints := _decH #[
  "XF3C1D080C080E0E0E0E0E0D0E010D020D020F0F1G1H1I0J1D172C020E3C010C033C0E020D0D04012C020E",
  "1214083402600120011000000000000008340QFUH1C30100640QFUHSGX0IX1J32D46XG372840QFUHSGX0IX",
  "D4X1JXCD08dG006X3C30731832933134A35B040C12701228142292362132A42B5062132A42B58X261666M6",
  "060656E6dYWiWWyWWcabeWWWW20XWWXYWWmWWWWWW00eYWmYWnXWeWWWorg80ZWWiYWiWWcWWZWeWX00X////l",
  "x+lx+bz/l//mWrhF0006000"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : armIsa.Hints := _decH #[
  "64E0B091E0A00200100011000000020603D0400510202100000Y2000X/xR00004254300"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : armIsa.Hints := _decH #["53204120E0200000000000YV0000000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : armIsa.Hints := _decH #[
  "F3A0310011K1B0149000009093E2A0140010001000000000000000245L46FBDK1A41112040E0051O20612K",
  "6B6XmWkXeH0XWWWWWW00maWWaY40mbaWW00l+dt//tuN0000725436EF00"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : armIsa.Hints := _decH #[
  "93D1C3I0E12322400001015022411231060G101000G2H626XwXQ0e00a00XWuWO0d//tV0000000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : armIsa.Hints := _decH #[
  "83D1C0700384430012000000014527D9C2Y0Z/////VM10411101O6dkXu50YWWWX00XWWaWG0ZcWu00y//t+V",
  "0000000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : armIsa.Hints := _decH #[
  "S551L075230060600000303060N000N022B0117503B00000B0B46013860020200220000000064A6K5O79BL",
  "95146E11064A79BL956K5O24B6XI23634A6K5O143611064A6K5O79BL952466E2340803C0FD0H0021V20D0T",
  "20D0020D04G6F6O656XxmWWWWWWzu50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0qvmWWWamgiu00X++l//z//dj",
  "r//+V0000825436EFH00"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : armIsa.Hints := _decH #[
  "C2D120D03129C02041E141E1420010001000000007V23010200132310020D1242102017221042210346O6B",
  "6qqqqmmYrgra50eWWWWY00aaWWWWX0000l////tt////yV0002000"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : armIsa.Hints := _decH #[
  "I700C0C000024040I3I0I0C0I0C320200020400346D676bWkXuu700000YdeygI0//////V0000000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : armIsa.Hints := _decH #[
  "X6700E0E10010816202A1K1O1L2744050B2404050B1901003B0B0P0B030030000Q0Q1B0Q2E0B2E40010001",
  "0000000046J69RPA6QVL5P06X80009J69RPA6QVL5P7STORK199Z8112080IC0JD0K0041J23083XR6A696dWd",
  "WWWWWdXrggqY10XWaXWWWWYaWaeWWWWWWW00aWXWWWWWYWWWXeK0XZnZmWWWWZWWWWWW00X/lz////t/y/////",
  "x///yYN0001B25436EFHIJK00"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 48),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 16),
   (("kitten_solve", [i64, i64], [i64]), 304)]

@[expose] def hint_cec_cone_dimacs_bytes : armIsa.Hints := _decH #[
  "Y150090600091K1K1S1Q1A07503C0I0I0C0C2606003B0B0I0B0039090C09051K1K0K1K1K0K1K0B1K091K0K",
  "0L011030000B0B0030000P0P1K1K0K0B1K0P10000B1000300100010046PNAB65B1K4910076PNABR5T7OLQJ",
  "S2KL7P224080HC0KD040021520F1B4305314XN4250241S16162616I6D6763616061616061626260606A686",
  "2616062626063606kWyWWWWWZmkcXxmgm00eWWWWWWWWWWWWW00aWWWWWWWWWWXWW00eeYYdakWmXXWnwdYqnm",
  "WW80Z///////p//////////z//V0002B25436EFHIJK00"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : armIsa.Hints := _decH #[
  "XI5400060404102S1Q1A07503C02020C0C2606003B0B020B0039090C09057B192L011232020B0B0232020P",
  "0P3B1P22000B2200300100010054K6PMAB65B1I5I10084K6PMABR5T7OKQIS2IL8XI2250A0HC0KD04000L0F",
  "17208184305314XD208124250241A1616M6D676E6A686A656XuZmWWWXudZWzubf00XWWWWWWWWWWWW00mWWW",
  "WWWWWWmW00eynuWWWezZngeuWW80d//////+l////////+//V0002B25436EFHIJK00"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : armIsa.Hints := _decH #[
  "A7000011730141D0D1C2E200100010000000040A0EL06C03D0400210205152001F20511J6Xbgm2000aG080",
  "+///sV0000625436E00"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1664),
   (("cec_init_kitten", [i64], [.bool]), 256)]

@[expose] def hint_cec_cone_refute : armIsa.Hints := _decH #[
  "D5E000E03060B0302100808020840016001000000000000000454AD6EB758C05E0040606C040021M230L02",
  "030420510YW00mYWW00nee90eWW40///+zle1000152543600"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]), 416),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1728),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : armIsa.Hints := _decH #[
  "I600N1I081000080C0E0C1B0E000810120852300100010000000025NB564A85LR195A1140806L03D050021",
  "L230L020316230L0dWYWXWeH0XWeWWeWW00eXaWY40ZWWWmWW00d///lztZuN000152543600"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1792)]

@[expose] def hint_cec_fold_miter_xor : armIsa.Hints := _decH #[
  "E2K1B100759040409093E1E0602033001L00110000000034A8B6K2L63023402021I2061020D1320E12E6B6",
  "dWL0mWWWW00eoWWY00YpW00X/Yx//xV0000725436EF00"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : armIsa.Hints := _decH #[
  "8301407100710071E2001000100000000204040021E20510XY50YeWW00XaeG000X//ztkV0000325400"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1792)]

@[expose] def hint_cec_sim_cut_word : armIsa.Hints := _decH #[
  "A2E0E0E0E0E0E0002170010010001001C6mW0000XgL0yW00/zyW10000000"]
@[expose] def ext_cec_sim_cut_word : List (SigEntry × Nat) := []

@[expose] def hint_cec_sim_map_cut_cone : armIsa.Hints := _decH #[
  "V4619174E0D083D073B05013G1J07523D072D0I0I0D0D0I3I0E0D3D0E3B0C0150020B00220000000044A6L",
  "A9861B4211054A6L5KA9862B55623764A6LA986X2GX4J2BC62231060ED0F00215V606X36M606ydXuZZtWqW",
  "WWydWWY50mWWWWWWWWWmWmWWWaW00eWmaWWeWYWWWeWmfWa00iZmzfXZWWWWWiZWWW00//d+/t//l/x///d+/X",
  "/tV0000725436EF00"]
@[expose] def ext_cec_sim_map_cut_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80)]

@[expose] def hint_cec_sim_chunk : armIsa.Hints := _decH #[
  "YQ7A1B16190715410K0708044I3I0J0J0I0I170G170F023J3J3J0G0I3I3I0F0G0I323J0G0G0J0J170F1702",
  "0I3G3G3G0F0J3J3J020F0008014C3C0I0I0C0C170J170G0F3I3I3I0J0C3C3C0G0J0001170017020S343400",
  "0Q3434020E508BAF66Q5S8LDBH97K08aS00098L7KBA9OF66Q5SDBH9109ZB1124BAF66Q5S04C0008BAF66Q5",
  "S8LQKDBH9108XS1129BAF66Q5S8LQKDBH9T4109fS1110A0H80EL0FC0JD0I0FD696669696N6168696N616F6",
  "96N616ZtZtYeWkykzuoXxmWZtZtkamkyZtZtkamkyWWZmYL0XWWWWWWWWWXeWWWWWWWWWWWWWWWWWWfXWWW00m",
  "WWWWWWWWWqWWWWWWWWWWWWWWWWWWammWm00fpnpoeXckckyoqvmWfpnptarcifpnptarciWWXmW00l///s+l//",
  "//zt//+Z/////j////////j///o+/+/V0000A25436EFHIJ00"]
@[expose] def ext_cec_sim_chunk : List (SigEntry × Nat) :=
  [(("cec_sim_cut_word", [i32, i32], [i64]), 0)]

@[expose] def hint_cec_check_equiv_sim : armIsa.Hints := _decH #[
  "X768100N1C080806000K00120201001I0I011S3O0E000800085002320E02300E000Q030Q07182B01500100",
  "01000000000000000664AX0S5LX4O869K196XS1169XB9X0S5L4AXD5XVQX4O869K1B9lL113080F805L0E002",
  "1XB2031220604D616XH6M6ZmymWWZqaYWY40XXWWWWWWWaWWWWWWWW00mWeWmeYWWYYeXWmXeH0XXukWXXXmme",
  "qW00d//+l/l+tlx//xxlz+ZzYT0000A25436EFHIJ00"]
@[expose] def ext_cec_check_equiv_sim : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32]), 144),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_cec_compute_layout : armIsa.Hints := _decH #[
  "XT240D081802012I0D040J1G0G0U0F0H0H0H020202021V2U0U0U0U0C0U1C010X00U031I0I1F1H12121D1J0",
  "D1J0J1J02040408040C080I0C010404030N141J40010001000000000240641222110440647D2Y0eWWWW0M1",
  "246110UI68606260646060606164606460626262626262606260626061645l////////mWW0366626faWWWe",
  "naofYWeZeWYXWW10YW00XeWWWWWWWWnWWWWWWXa80eaYWWWWeeYzZsWWWW00Z//ybcl/////+b//////ztF000",
  "0000"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : armIsa.Hints := _decH #[
  "U2412074D020D0N2D03420D031D12074204031D12070202420842040302029000000002406412201102406",
  "41220112140010000340642Y0Z/////VM1230112140010000340UD2Y0Z/////VM1230112140010000340XA",
  "D2Y0Z/////VM12301106E6F6H6C6J666XgmWyWgqYmZmgWkXWZm90mWWWWWYWWWeWWaWW00eWeWWeXWXWaWaYW",
  "X00iWWWWWXmWWcWWXm00l//Z/l//lylz/n/tu/zV0000000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : armIsa.Hints := _decH #[
  "G2916061003500N000N3B02020B06000340010001000000000000000024A69162011202021B2040246Q6Xu",
  "WWX50mWWXaW00eWYeWa00ivaWW00Z/Z/xl/tV00004254300"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : armIsa.Hints := _decH #[
  "I2920075400080408360202060B000310120E4001000100000000014A01000024A691B2011202021920501",
  "U6XeWWyWWWD0eWWWfW00aWXaWX00cimWW00Xt/n/zt/zV00004254300"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : armIsa.Hints := _decH #[
  "D37272820082E082604220404042001000100000000502021A2050420D04230D922D06I6D606560606aYne",
  "WWWW00nWWWWaYYY20Ymmee80XuaWWeWW00X//////u+lllF000122500"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 0),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : armIsa.Hints := _decH #[
  "XK4A151007190001201900004B000N200340020200002434020402320002040B00031D1C07400202000004",
  "34020402320002070603800100010000000003468AA51B3011056R5L468AA51B5211166R5L468AA5EB106X",
  "211228A460200003468AA51B301123Y4C8AY2D1631113040E00519230D722D0EB666161656F6A6661616H6",
  "866636kZmdWqWXukudWmZmcWX50YWWWWWWWmWWWWWWYWWWWW00XaWWWWYWeWWWWWYXWWWea00ZdfwpWWWizdgo",
  "WWXpcWW00Zyp////x/Z/////xyl//ltV0001625436E00"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : armIsa.Hints := _decH #[
  "D2306172607020D14100100010D2001000100000000104050021326H626eWYmW80YWWWa00YeXWH0XWam80d",
  "//vlz+T000022500"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : armIsa.Hints := _decH #[
  "T200710074E0E0E0E0E1306172607130617A00I000606071306178607173001000100000000T0100010D02",
  "02182050X923102232022330220L01230L02080122L0I23002231022320220L04T6G6K6B6XWWWWWWaWWXWW",
  "WWWH0YWWWWWWWWWWWWWWWWWWam00eYWWYaXWWWWemaYabgmY40XWWXWWwWWWaWYXWWWWW00d//lx//xtz////k",
  "/txtmW/xN000422500"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1824),
   (("cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool]), 240),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 1856),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : armIsa.Hints := _decH #[
  "X4222E1C1D12020D072802080G074I0I0I0I3J0J0J0I3J0J0J0I3J0J0J0408014I0I0I0401600100010000",
  "00000000000434A80HD03600044A80HDBC144611254A80HDBCOG145M11102021IE6D636860616460616460",
  "616460616B60616YWWkWWkXudWyWWYWbe10nWWbWWWWWWWXYWqWW80mWYmWWWWWWenWYWY00XcWXcaupYiWeWW",
  "WW00d/+l/ul//////kj/v/xV00001200"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1792)]

@[expose] def hint_cec_init_ctx : armIsa.Hints := _decH #[
  "D6E0E031702080D089E0E0I08573001A00100000000614A010001020210reaWbeXgrgmY00eWWWWWWeWWWWW",
  "00aWWqWWWWaL0Y00//////t/wt///wsL00001200"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 256)]

@[expose] def hint_cec_run_ctx : armIsa.Hints := _decH #[
  "H20120E10072602031002071007100700104001000100000000114A01000014A1610111020211F6XYYWWY5",
  "0eeW00emaWeG000Z/tk/n/kV000022500"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 1920),
   (("cec_check_empty_hints", [i64], [.bool]), 1808)]

@[expose] def hint_cec_check_bytes : armIsa.Hints := _decH #["17E1001000100000002000ZR0000000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 272),
   (("cec_run_ctx", [i64], [i64]), 1952)]

@[expose] def hints : List armIsa.Hints := [hint_cec_rd32, hint_cec_rd32_at, hint_cec_next_u32,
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
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kitten_max_vars", [i64], [i64]), 0),
   (("kitten_init", [i64, i32], []), 48),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 16),
   (("kitten_solve", [i64, i64], [i64]), 304),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1664)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core
