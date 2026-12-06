module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X16))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X29))),
  ((XRegOrSp.reg (XReg.X4)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.slot 2 .w64), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 4 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_rd32 : armIsa.Hints := _decH #[
  "E1000110112021303010002000303000f400000XgW00d//V0000000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : armIsa.Hints := _decH #[
  "3240005100230002016200112600009040/50000000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : armIsa.Hints := _decH #[
  "4211021011002300020342301020211221018650X000000Z/V0001000"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : armIsa.Hints := _decH #[
  "4211021011002300020342301020211221018650X000000Z/V0001000"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : armIsa.Hints := _decH #["42133000300156E0000070dV0000000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : armIsa.Hints := _decH #[
  "E3304161708290309094903093704200130010535AA64B2C73122204030041B20501X46yWWWWYH0eWXWWam",
  "00aXaXame40iWWWWW00Z/pydzm/YN000056453700"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : armIsa.Hints := _decH #[
  "XB3D13090D090E0E0E0E0E030E04030003000F0F1G1H1I0J1018530E0D040D053D0E030000010403110931",
  "0330013001186SG42QFUHX0IX1J2016XG2328SG42QFUHX0IX71X1JX6008dG00502081X2C31930834A35B32",
  "C33D040012D3122C2282912802A42B56X2616S60606D6yeWWkWWyabeWWWW20mWWnWWWWWWWWW00XWeXWeoWe",
  "WWWorg80iWXWcWWiWWZWWWX00X///z/dz/Yx/l//mWrhF0006000"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : armIsa.Hints := _decH #[
  "64E00011E0301100130010608311081332320222020222302301020211221000000Y2000/xR0004000"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : armIsa.Hints := _decH #["530011E030300000000000YF0000000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : armIsa.Hints := _decH #[
  "F370513041K1B04400303000A3E2704200130010245L4CFBDK1741112040E0051O20712K6B6XmWkXeH0XWW",
  "WWWW00maWWaY40maaWW00Z+dt//tuN0000764537EF00"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : armIsa.Hints := _decH #[
  "9321D3G0E10302103031015320111231060G101000G2H626XwXQ0e00a00uWO0d//tV0000000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : armIsa.Hints := _decH #[
  "L311208033903094D3D3D3D3D3D3D330D09144D33044000000013507192133111035071921331110350719",
  "213311107F6C686868606G6ZtWWkyzvxptWXu50XWWaeWWWWWWWWeX00mWYaWWWWWWWYaWG0XpWYckiyvvpXWu",
  "00kl/xp///////vt+V0000000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : armIsa.Hints := _decH #[
  "S5C1A0850330D0D030305050D0M030M002B04185330030300064B0439500230002006476N5O7LBA9C116E1",
  "006477LBA9C6N5O21B6XI2263476N5O11361006476N5O7LBA9C21B6E226040E806144302310Q2020T20200",
  "2020522204G6F6O656XxmWWWWWWzu50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0mvmWWWameiu00++l//z//djr",
  "//+V0002664537E00"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : armIsa.Hints := _decH #[
  "C22100205109D00011E111E111001300107V2301020013231002021242012107221042210346O6B6qqqqmm",
  "Yrgra50eWWWWY00aaWWWWX0000d////tt////yV0002000"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : armIsa.Hints := _decH #[
  "I730D0D030321010G3G0G0D0G0D300003000100346D676bWkXuu700000dWyg20//////V0000000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : armIsa.Hints := _decH #[
  "X6730E0E1304091B23271K1P1L2841060C2D0D060C1A04033C0C030C05033A0A030A1C0A2E0C2E30013001",
  "046JB9QP76NVL5O06X80009JB9QP76NVL5O7RTPRK1A9Z8114040H8051J6329302310XB2201722203XR6A69",
  "6dWdWWWWWdXrggqY10XWaXWWWWYaWaeWWWWWWW00aWXWWWWWYWWWXeK0ZmZmWWWWZWWWWWW00/lz////t/y///",
  "//x///yYN0003964537EFIH00"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 32),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 0),
   (("kitten_solve", [i64, i64], [i64]), 336)]

@[expose] def hint_cec_cone_dimacs_bytes : armIsa.Hints := _decH #[
  "Y153020S030B1K1K1R1T17085D3G03030G0G2C0C0D3A0A030A0D36060G060L1K1K0K1K1K0K1K0A1K061K0K",
  "0B04133B0B030B03370703071K1K0K0B1K0713030B1303300130010046NN7BS5O1K4910076NN7BS5O7PLTJ",
  "R2KB7P225040I806144302310Y6220182220K2220S16162616I6D6763616061616061626260606A6862616",
  "062626063606kWyWWWWWZmkcXxmgm00eWWWWWWWWWWWWW00aWWWWWWWWWWXWW00eeYWdWkWmXXWXudYmnmWW80",
  "Z///////p//////////z//V0002B64537EFIHJK00"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : armIsa.Hints := _decH #[
  "XI51030S0101132P1R17085D3G00000G0G2C0C0D3A0A000A0D36060G060L7A162B04123B0B000B00370700",
  "073B1720030B2003300130010054T6NM7BS5O135I10084T6NM7BS5O7KKRIP23B8XI226063020F80J112280",
  "42310XS220182220I2220A1616M6D676E6A686A656XuZmWWWXudZWzubf00XWWWWWWWWWWWW00mWWWWWWWWWm",
  "W00yXuWWWWyZneeuWW80d//////+l////////+//V0002B64537EFIHJK00"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : armIsa.Hints := _decH #[
  "A7G0G0418331112021D2E10013001050A06131032233834L5230104001210F2301022101J6Xbgm2000aG08",
  "0k///sV00051600"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1600),
   (("cec_init_kitten", [i64], [.bool]), 96)]

@[expose] def hint_cec_cone_refute : armIsa.Hints := _decH #[
  "D5E030E05070B05001309090009200130010464CD7EB727O8D06U00406318040051M232L02300420610YW0",
  "0mYWW00nee90eWW00d//+zle10003364500"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool]), 448),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1664),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : armIsa.Hints := _decH #[
  "I6G0M1I091G0G09000E001G0E0209121G095020013001025NO57438DLU1Q5A10A02060L831934030133L08",
  "0212102L33223231912340023221430133L0209142211342222110dWYWXWeH0XWeWWeWW00eXaWY40ZWWWmW",
  "W00Z///lztZuN00051600"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1728)]

@[expose] def hint_cec_fold_miter_xor : armIsa.Hints := _decH #[
  "E2K1C1308500101000A3E1E0B000520013001003478C6K2LB3022302061I2071020212E6B6dWL0mWWWW00e",
  "oWWY00YZW00/Yx//xV0000764537EF00"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : armIsa.Hints := _decH #[
  "8331108130813081E100130010402061D231022301020210XY50YeWW00XaeG000//ztkV00021600"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1728)]

@[expose] def hint_cec_sim_cut_word : armIsa.Hints := _decH #[
  "A2E0E0E0E0E0E0300180310013001001C6mW0000XgL0iW00/zyW10000000"]
@[expose] def ext_cec_sim_cut_word : List (SigEntry × Nat) := []

@[expose] def hint_cec_sim_map_cut_cone : armIsa.Hints := _decH #[
  "V471A184E020933083B03043J1I08523308230G0G03030G3G0E03330E300D044002300022044C6LAA871B4",
  "211054C6L5KAA872B65623764C6LAA87X2JX4I20D62231060E20F00515V606X36M606ydXuZZtWqWWWydWWY",
  "50mWWWWWWWWWmWmWWWaW00eWmaWWeWYWWWeWmfWa00iZmzXXZWWWWWiZWWW00l/d+/t//l/x///d+/X/tV0000",
  "764537EF00"]
@[expose] def ext_cec_sim_map_cut_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80)]

@[expose] def hint_cec_sim_chunk : armIsa.Hints := _decH #[
  "YR771C1B1A081L44020809084D3G0I0I0G0G180D180J0F3I3I3I0D0G3G3G0J0D0G3D3I0J0J0I0I180D180F",
  "0G3J3J3J0D0I3I3I0F0D030D09044D3D0G0G0D0D180I180J0F3G3G3G0I0D3D3D0J0I030418031802003030",
  "03003030020E508B7FB6O5N86DCHA7K08aS0009867KB79PFB6O5NDCHA139ZB1124B7FB6O5N04C0008B7FB6",
  "O5N86Q2DCHA138XS1108B7FB6O5N86Q2DCHA138XS114060I907L0F894312300bB220022221FD696I696N61",
  "68696N61606F696N616zuzuoWZtZtkamkyWWkykzuoXxmkykzuoXxmWWZmYL0eWWWWWWWWWeWWWWWWWWWWWWWW",
  "WWWWWXXWWW00aWWWWWWWWWbWWWWWWWWWWWWWWWWWWWqmmWm00iyiyWWXpnptWaciWmckckyWmvmckckyWmvmWW",
  "XmW00Z///ztp/////j///m/////zt///////zt//+Y+/+/V0002864537EFI00"]
@[expose] def ext_cec_sim_chunk : List (SigEntry × Nat) :=
  [(("cec_sim_cut_word", [i32, i32], [i64]), 0)]

@[expose] def hint_cec_check_equiv_sim : armIsa.Hints := _decH #[
  "X769130M1G09090C0306031D0D04031I0I04133L0E000900095102320E02310E05010K0K08192704300130",
  "010664BX0O5PX4L8C961A6XS1069XBAX0O5P4BXDNXVKX4L8C96179l41180807905L0I0041X423115231102",
  "031R22111230062211A22114D616XI5l///////////QL6ZmymWWZqaYWY40XXWWWWWWWaWWWWWWWW00mWeWme",
  "YWWYYeXWmXeH0cXukWXXXmmeqW00X//+l/l+nlx//xxlz+ZzYT0002864537EFI00"]
@[expose] def ext_cec_check_equiv_sim : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32]), 144),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_cec_compute_layout : armIsa.Hints := _decH #[
  "XS2D01091900042202010G1D0D0I0H0D0D0J000000001F2H0H0H0H0D0H1D040V0H05121H1J1010121G021G",
  "021200010109010D090G0D040101050M111230013001002436D10221103436D711036110TI686062606460",
  "606061646064626262626262606260626061645l////////mWW0366626aoWWWaeofaoWeZeWYXWW10YW00qW",
  "WWWWWWWnWWWWWWXa80aYXWWWWWeWzZsWWWW00//+Ypd/////+b//////ztF0000000"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : armIsa.Hints := _decH #[
  "U2110084200020M22054002051210084001051210080000400940010500009000000002436110201102436",
  "11020112143010000243611020112143010000243U21020112143010000243XA210201106E6F6H6C6J666X",
  "gmWyWgqYmZmgWkXWZm90mWWWWWYWWWeWWaWW00eWeWWeXWXWaWaYWX00iWWWWWXmWWcWWXm00l//Z/l//lylz/",
  "n/tu/zV0000000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : armIsa.Hints := _decH #[
  "G2A17071305530M030M3C00000C070305200130010024B6A172011202041B2050246Q6XuWWX50mWWXaW00e",
  "WYeWa00ivaWW00/Z/xl/tV00004645300"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : armIsa.Hints := _decH #[
  "I2A230851030901093B00000B0C030513100E30013001001470100002476A1C2011202061920401U6XeWWy",
  "WWWD0eWWWfW00aWXaWX00cimWW00t/n/zt/zV00004645300"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : armIsa.Hints := _decH #[
  "D38282923092E09200221020202100130010802061A23004208012200223180202062200122816I6D60656",
  "0606aYneWWWW00nWWWWaYYY20Ymmee80XuaWWeWW00//////u+lllF00021600"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 0),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : armIsa.Hints := _decH #[
  "XK421J1D081G0I042I1G0I0G4D0G0M2005410D0D01012G3G0D0G0D3D010D0G0001051G1I0840010100000D",
  "3D010D01310001080305700130010034382AJ1D3011056X0504382AJ1D5211166X0504382AJED1G6X21122",
  "824302000034382AJ10301123Y4I82Y2G133111582362922260C35032130834D31L339040C12932A205212",
  "2802D42L1EB666161656F6A6661616H6866636kZmdWqWXukudWmZmcWX50YWWWWWWWmWWWWWWYWWWWW00XaWW",
  "WWYWeWWWWWYXWWWea00dXwZWWWWydgYWWXocWW00Xyp////x/Z/////xyl//ltV0007000"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : armIsa.Hints := _decH #[
  "D250118210800021113040304021001300103040200615230222220326H626eWYmW80YWWWa00YeXWH0XWam",
  "00Z//vlz+T00011600"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : armIsa.Hints := _decH #[
  "T230813084E0E0E0E0E1501182108150118A30G03010108150118830818200130010T0130010L02061A230",
  "00202012200I230222220C2302123202233022340220L01231L02090122L122220E2302023102232022330",
  "220L0122204T6G6K6B6XWWWWWWaWWXWWWWWH0YWWWWWWWWWWWWWWWWWWam00eYWWYaXWWWWemaYabgmY40XWWW",
  "WWwWWWWWYWWWWWW00Z//lx//xtz////k/txtmW/xN00051600"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1760),
   (("cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool]), 240),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 1792),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : armIsa.Hints := _decH #[
  "X3202E1D12100002082900094G0G0G0G3I0I0I0G3I0I0I0G3I0I0I010G09044G0G0G010440013001043478",
  "3H203400044783H2BD114411044783H2BD114411102061IE6D686061646061646061646061606B60616eWX",
  "uWWyZmkXuWYWbe10YaWWmWWWWWWWYWqWW80YWWgWWWWWWWnWYWY00auXYifncaueWWWW00d/v//X//////+j/v",
  "/xV00001600"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32, i64], [.bool]), 1728)]

@[expose] def hint_cec_init_ctx : armIsa.Hints := _decH #[
  "D6E0E0518000204049E0E0G045820017001061470100010206139606R6bgXWXgWbgrgWY00YWWWWWWXWWWWW",
  "W00XWWomWWWgaL000Z/////z/+Y////WsL00001600"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 96)]

@[expose] def hint_cec_run_ctx : armIsa.Hints := _decH #[
  "H23100E130820030513000813081308031330013001011470100001471B10111020611F6XYYWWY50eeW00e",
  "maWeG000X/tk/n/kV000026400"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 1856),
   (("cec_check_empty_hints", [i64], [.bool]), 1744)]

@[expose] def hint_cec_check_bytes : armIsa.Hints := _decH #["17E1001300100000002000ZR0000000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128),
   (("cec_run_ctx", [i64], [i64]), 1888)]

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
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kitten_max_vars", [i64], [i64]), 0),
   (("kitten_init", [i64, i32], []), 32),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 0),
   (("kitten_solve", [i64, i64], [i64]), 336),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1600)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core
