module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r15), (Reg64.rsi), (Reg64.r14), (Reg64.rdi), (Reg64.rbx), (Reg64.r12), (Reg64.r13),
  (Reg64.r8), (Reg64.rcx), (Reg64.rdx), (Reg64.rax), (Reg64.rbp), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.flag (CondCode.nz)), (.flag (CondCode.nc)), (.gpr (Reg64.rcx)),
  (.flag (CondCode.z)), (.gpr (Reg64.r12)), (.gpr (Reg64.rbx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.c)), (.gpr (Reg64.r15)), (.gpr (Reg64.r14)), (.gpr (Reg64.r13)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.rbp)), (.slot 0 .w64), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)),
  (.gpr (Reg64.r8)), (.vec (RegMm.mm0)), (.slot 3 .w64), (.slot 4 .w64), (.slot 1 .w64),
  (.slot 6 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 10 .w64), (.slot 8 .w64),
  (.slot 9 .w64), (.slot 11 .w64), (.slot 5 .w64), (.slot 13 .w64), (.slot 12 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_read_u32 : x64Isa.Hints := _decH #["14000030000010F0000000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : x64Isa.Hints := _decH #[
  "H2110020304050226070710020308050608300150010000000032594A2562122104001023000eWWWW20afW",
  "Yf10aZWa00Z/pb/xbT00004452000"]
@[expose] def ext_bv_count_atoms : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate_node : x64Isa.Hints := _decH #[
  "aV5505051717171512040404080804040801080404040802020209090917070715050B100C020C00020209",
  "09091707071002000209090B12080209090B18020209090500000B152B100C040C00020209090507070B15",
  "23000400000209090B1B180003000D04120209090500000B152B18080500050D041209090B1B1004000202",
  "09090500000B152B1808040412070707180D0D0D010903080308020909091460010001000000000000000R",
  "01000104010001060100010X404061043263073283390202A120BA1200A2231A0205AV22707402A2A13200",
  "A3208AA22A15405A2A13208AR22A18202A1205A0200A1208AA22A18202A1205AE205A52281A22A18202A12",
  "05A0200AO205A1208A622A18202A1205A0200AH22A1F22A2000YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWaWW00efXWWeYfaWWgWWeYWoWWbWmaWmWWWqWWWWqWeWaWWYmWWWYrgrgrgqW00ZWaWiZWWW",
  "WWxWWZWXeWWjmWgWcWWXsWWWXsWZWXmWiuWWciuWWWWWWWW30X+/lbz+/lvjt//Zt/lu+x//n+/t+/l/+dz//+",
  "c/hltt/u/t//uaWbWWWd/V000464520B600"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : x64Isa.Hints := _decH #[
  "R2408110008210144020A09090B090D0303030114122608070707124001000100000000A345Q9JE0340006",
  "45Q9JEHDGAIB166XS11704041053A202A5202A020BA0206AF230AH22A00G0XYWmWWWWWW00mYYeWbWqf50uW",
  "WWdrmWWa00X//t+lxxl/n+tbL000164520B600"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : x64Isa.Hints := _decH #[
  "B2F0F070700030000030000000000000D0Z/V0000000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : x64Isa.Hints := _decH #[
  "EBG2H0C0102020H012I600208300840000000100000002JC7310201034JC73NHRI10401000XmWrigWWWggL",
  "0mXeWWWnaeWW00eWqWWWeoaWW00mWWaWWWWWW00ld+Z///cxp//V0000000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : x64Isa.Hints := _decH #[
  "XF5104040404040004080F0C161H02000200020F0C0G0G1A17151730043808003400030C0C083004160022",
  "1202200C205001000110000000A649NHX2AX0GX47L61C6X2110849NHX2AX0GX47L6X8JX6530C38d2371B49",
  "NHX2AX0GX47L6X8FX8JX65XFCXG30BX/200502003X9630731C32162331062702C1212062702C12120uiauX",
  "uWZmWZngWWbWWW30YWWYeWWWWWWWWW00XfWaXWaXaeWWXamXbgK0eaWYWueWmWXmWuWWWWW00l/////zb/tzdt",
  "ytl//zs/WXgN00044452000"]
@[expose] def ext_bv_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_bv_aig_not : x64Isa.Hints := _decH #["11001020A300000000030000000"]
@[expose] def ext_bv_aig_not : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_or : x64Isa.Hints := _decH #["3370C1000000000000V0000000"]
@[expose] def ext_bv_aig_or : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_aig_xor : x64Isa.Hints := _decH #[
  "449050A1002060290510430200A000000000dV00004452000"]
@[expose] def ext_bv_aig_xor : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_aig_beq : x64Isa.Hints := _decH #["1400000000000070000000"]
@[expose] def ext_bv_aig_beq : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 128)]

@[expose] def hint_bv_aig_ite : x64Isa.Hints := _decH #[
  "7440404100610101001000112060280410538230A00000L000d/+H0001345200"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_lits_mark : x64Isa.Hints := _decH #["1200001000000070000000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : x64Isa.Hints := _decH #["142100000000030804000dN0000000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : x64Isa.Hints := _decH #[
  "B4110001303080703080707200100011000000001H6aJ000nW40YeW00Z/+j/N0000000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : x64Isa.Hints := _decH #[
  "YC3H041304020C1I1040020810100807083A150B081031270C0C07070F11060F08083D3G0C0C0D0D09090G",
  "0G09040G0404070C0D0C0908181D0C090828282707070G0C0708285C070G08282828F0000000247H4FA357",
  "0490004A37H574F10461116A37H57DCFI4F106E11337HA34F0310015A37HX55X3AX6B105Q1116X90A37HX5",
  "5X3AX6B06XL0018X90A37HX55X3AX6BXK7XIC08XL0006X90A37HX55X3AX6B3C7G6XL3677X90A37HX55X3AX",
  "6BXPF07ZL0028X90A37HX55X3AX6BYS9YRC08dL0017X90A37HX55X3AX6BYS907ZL0027X90A37HX55X3AX6B",
  "ZB707ZL0028X90A37HX55X3AX6BZNGZM708dL0017X90A37HX55X3AX6BZNG07ZL0000ZWucWcXmWWucXmXWmW",
  "WWWdkWWmcdWbcWXWWreeWH0XWeYWmWmaWWYWmaWeaWWWWWWoYWWmWWWmmXeWWWm00maXWeWeYWWXWeYWaYWgeW",
  "WWfXWWeXWWeeWqWWWg40XWeYWYWmWWeYWmWWWWWWWYaWWWYWWWYWWWWWWWW00X+/tz/l/lx//z/lx/tx+ed///",
  "bz//lz//ld+Z///hN000064520B600"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : x64Isa.Hints := _decH #[
  "A1800030301200C030301300100010000000010230002102236300aW00YWH000dx+T0000000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : x64Isa.Hints := _decH #["616060F0F1000000000000X00dV00001400"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : x64Isa.Hints := _decH #[
  "K300407030C0C0306060601270F03030F0C0C0C0120010001011702C7102110404105345346634600XWWWW",
  "00mWaW40ZmWy00X+//t/N000024500"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : x64Isa.Hints := _decH #[
  "5310F170710101571F11100010402000d/R0000000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : x64Isa.Hints := _decH #[
  "38F101001020490rA0000000l//V00001400"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : x64Isa.Hints := _decH #["12F00020000000V0000000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : x64Isa.Hints := _decH #[
  "bN241510021904130A0A021006084621230B0B03030011000C08083G3C00000G0G0H0H0C0C0H040C04040C",
  "00000G0G0H0H0G0H0C400807010C0C0H0H080C080H02020F1310000A10000A000B1B031B0B0A3G0B0H0H03",
  "0308070807080702020F100A100A100A100A0A660840100A1500021F0800080F1826212B0A0A0B0B001100",
  "0308083C3300000C0C07070303070403040403000H0C0007000C0C03430G017A1B2A0B0HG7007A1B5A0700",
  "0H0GH60840A0001608000806I0010001000000000000000114D01000374DMKGEALD95M8536BA7ZA33074DG",
  "EALD9MK855M47FA67ZK4B18GEALD9MK854D5MR637FA8cQ331E4DGEALD9MK855MR6QAPFX63X6NX4BO74CGH0",
  "EetK4D714D01000214D01000314D01000344Db1ObBP5M1F481008GEALD94Db1ObBP5M8526F8c22119GEALD",
  "94Db1ObBP5M85bE61F9k2101CGEALD94Db1ObBP5M85bE6bFFbQBbOA4HC07Ck24F0CGEALD94Db1ObBP5M85b",
  "E6bQBbOAbFF0Ck2000AGEALD94Db1ObBP5M85bE6bFF3BC3Ak236814D01000X0020B3H630831A3611228112",
  "344A22A072328C2270M233A1435C2C39233AH43833371437835A9235A0206A02282I2283C8373351338327",
  "T232AF43A33720203AB22A0K2210X5433C328C203A3839738135A349F203A2433A321B203A5C39C38733A3",
  "21358349F203A8223A022470rXeWegmrbeamWWWWWWWWWWWWWWWWWWWWWZtWWeZZWWYYWWgmWWWWWWgmWWWWWW",
  "WWWWWWWdkWWmccWWaeK0mWWWWWWWWWWWWWWWWWWWWWWfXWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWoYWWWWW",
  "WW00fWWWWWWWWeWWWWWWWWWWWWWXWWWbaWWWammWaXYemWaWWWWXeWWWWWWWWqWaWWWgeWWWfXWWeYYXY10aWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWXpWWWXWWXWamWWWvamWWWWWuXpWWWWWWWWWWZcWWWYWWWWW00////b/////",
  "///d/////////////z///aZ///o+//tzvk//p////zgt//////+rlq//+ed///bz//lxvzxT000C64520B600"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : x64Isa.Hints := _decH #[
  "B400028012407030C000203300130010000000014906C578004E0000ZWP0e00ab00mWW00Xy/trV0000000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : x64Isa.Hints := _decH #[
  "K711124211H0309011F0G080G3F08053G0G3G0F08400100011000000025865A697E4505F0036H086LH5AN9",
  "M31F6B1130804700902105332308J22800ddWdWWamcW30aWWYWWWWWmn00YWWXWaYXWee40ZZWZXWWWWW00/v",
  "//y/pxz/llN00014452000"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : x64Isa.Hints := _decH #[
  "XT71290A070207211F01020H1337370307333303073333030733330G0208133C3C0G080A010205173G3G07",
  "0G3737070G3737070G37370302081C37370308800100011000000055J069NF568A05R0006698AJ0NF75561",
  "G6XN1127698AJ0NF75QH561G7ZN1131J00110005J069NF56YIA135R1126J069NF56YIAYL5136XR1110A027",
  "0580090410B30XxmWdkZtXxmzuWWXxmWdkZtXxmzuWamWW30XWWWqWWWWWWWWWfXWWWqWWWWWWWWWfWWWn00mW",
  "WgWWWWWWWWWammWWgWWWWWWWWWanXWW40vmWZcXpWvmiuWWWvmWZcXpWvmiuWWWeW00X/+l//X/////////o+l",
  "//X/////////ozy//N000054520B00"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : x64Isa.Hints := _decH #[
  "C51311501095F121A333F1608300190011000000044B96DF55B164B112060B90610438200A0dkWduam30eW",
  "WWWXWX00aWWYWWnW40ZcWZeWW00X/p//x/+z/N000064520B600"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : x64Isa.Hints := _decH #[
  "H510101314115000H011F370F3C510F36085001300110000000054A79866B5D05U007A4AONN0NLM56B5DI3",
  "IE7916A/011194AONNLM56B5DIE79Q6109lG1140A0470080690B1023O430A08A9432731AL22800XumWyyWf",
  "WWim00mWWWWWWWYaWaI0eXWWWWaYWWmY90uWWiiWWWWWW00d/dz////rx/+/v5000364520B600"]
@[expose] def ext_bv_blast_bin_bitwise : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_and : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_and : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_blast_or : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_or : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_blast_xor : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_xor : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_full_adder_carry : x64Isa.Hints := _decH #[
  "66121212121002001000110000000306029051043323087230A0aen3000nY4000Z/kzxN0001345200"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_add : x64Isa.Hints := _decH #[
  "G61411A012F3D0F3B21210333082116084001J0010000000046457EHADJ6N5L2966XQ2338457EHADCDJ6N5",
  "LK6198dQ1180205336308329311E233A2221142292C22939200AF41AZ/////V33A0XWkafvuYeW30aWWWWWW",
  "WWWn00YYYWemWWemW40XcWWuuWWW00Z/vxv/k///k//N000464520B600"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_eq : x64Isa.Hints := _decH #[
  "B613A012F370F3C212105083001900110000000357E46EA6B5D2955P233060690B104332308S200A0eppma",
  "W30eWWWWWn00anWWWmW40XnmWW00Z/oz//+//N000164520B600"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_ult : x64Isa.Hints := _decH #[
  "E613A014F472102303F1F372106083001000110000000357B45EA5D6E2965P236060680B105332309G2290",
  "6200A82290B200A0pnuWfvuaW30mWWWWWWWWn00fWWWYmWWmW40XmuWWuuWW00d/b///w//+//N000164520B6",
  "00"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_get_lsb_d : x64Isa.Hints := _decH #[
  "561281007302001000110000000548321338303319222301429128332230022120XdaY3080m40ZWW00//+/",
  "N0004000"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : x64Isa.Hints := _decH #[
  "V50016302030203011H3G3G0H0G3H3H0H0G3H3H0H0G3H3H0F0208133H3H0F084000000010000000476906C",
  "571F4D112576906C57L31F5T111020480kyWXxmzukydkWWX/10eWWbWWWWWWWWWWemW80aWWYmWWWWWWWWYae",
  "W40ciWWvmiuciZcWYWx00dp//ul////////xpl/N00001400"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : x64Isa.Hints := _decH #[
  "E61150907020721010102170706084001D0011000000041HD0110025HD794A5B65165R1120800805906102",
  "3E20BA0XWW30mWamWX00eXYgYW40mWWWm00//dzxhx/N000064520B600"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 8)]

@[expose] def hint_bv_blast_rotl : x64Isa.Hints := _decH #[
  "K6131041F0H0G01180C37073703080C3707370308300100011000000046C066HF55JGIH136XR1130604905",
  "102332308B22800kkWddWWmm30eWWaWWWWWX00aWWYWWaebW40csWZhWWWW00Z/p//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : x64Isa.Hints := _decH #[
  "K6131041F0G0H01180C37073703080C3707370308300100011000000046C066HF55IGJH136XR1130604905",
  "102332308B22800kkWddWWmm30eWWaWWWWWX00aWWYWWaebW40csWZhWWWW00Z/p//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : x64Isa.Hints := _decH #[
  "M6131041G0C0C370306011F0H080C3F080C3H0H3H0F08300100011000000047C066HG55N7P6O31F7R11306",
  "04905102332308H22800XvuXuWXumm30XWWWmWWWWWX00mWWeXWmWbW40uuWueWwWW00l+l//dy+//r/N00013",
  "45200"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : x64Isa.Hints := _decH #[
  "X851311301002H0C3C02020C011G3707370G073G0G3G0G073G0G3G0G073G0G3G0F02081C3707370F085001",
  "00011000000041B00110005B065F356KH1F5R1126B065F356KHSC1F6XR111060590410230ZpmWddXvukkZp",
  "mWWyuam30YWWWqWWWWWWWWWWYeWXWX00XWWWgWWWWWWWWWWnaWWnW40XrmWZhWwucsXrmWWieWW00/y///X///",
  "//////+zt/+z/N0000345200"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : x64Isa.Hints := _decH #[
  "Y3610101314104041506310300003H012B0F3701000H180C0F0F3C080F0F3C020F0F3C1D3F332106080608",
  "08060B08182C3C210608011104000030192321021633210D08D001900110000000084A8Q9P6C6L567D7O08",
  "dU0098P5J96L9P8Q4A7D7O168cU112E4ARRP5J9X1SX5J9P636L7D7O8QVLSN2B6Eh+Q222E4ARRP5J9X1SX5J",
  "9P6L7D7O8QVLSNX860Ej+Q001I4ARRP5J9X9BXGKX1SXHTX5J9P6L7O8QVLX8MSNXE7XEE16IdtpA110J4ARRP",
  "5J9X9BXGKX1SXHTX5J9P6L7O8QVLX8MSNXI6XE7XEE1CJltpA11A1J90110015J96L4AP59P1B5J1109P5J96L",
  "9P8B8Q4A7D7O2609jU2345J96L4AP5ZDB105J1116J96L4AP5ZDBZME1D6XJ11E083780B8041023063AC3873",
  "19N200AD239A322810232A963373BA318E835734A301364422ABS22A2H22B702210XG2281A230A0nuWnnuW",
  "WWfuWWWWWWnxnuXuXuWWdWWkXWeXWWim00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWWbWWWfXa",
  "mWeYXYWfWWWWeWeWaWmWXWYWYgWWmY90uWWmwWWWWuWWmWWWWvmwWwWwWWZWWcmWWWWWWW00X//b//r///jzo/",
  "/lxyv/b////l/l/t+//z/x/xh/+/v5000C64520B600"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 8),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_shl : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_shl : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_ushr : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_ashr : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_mul : x64Isa.Hints := _decH #[
  "YI614104163D011A303C2105081431072D022H37010102001G3G0G3G0G3G0G3H02081G3H08180G02021G30",
  "00300G003G0G3G0G003G0G3G0G003G0G3G0H02081G3B0B3B0H08310H2C0H211H3G3C0G210B081A08D001K0",
  "010000000058DK4F4L737EI6596Q1B8cP110AD0DK4F4L737EI6MD596Q15AzJ115CXGD737EI6XA54F4LX9OX",
  "DKDK596Q2BACZqN231DXGD737EI6XA54F4LX9OXDKDK596QXJA1BDdqN111E4F4LX9OI6XDKXOJDKXA5737E59",
  "XJAXGD6Q1HEl/4110EXGD737EXJAI6XA54F4LX9OXDKXOJDK596Q1HElfF112FXGD737EXJAI6XA5XS04F4LX9",
  "OXDKXOJDK596Q1HF+pF113E4F4LX9OI66QDK737EXJAXOJXGDXA5XDK590Eh/K000E4F4LX9OI6XDKXOJDKXA5",
  "737E59XJA6QXGD1HEl/4112E4F4LX9OI6XDKXOJDKXA5737E59XJAXGD6Q1HEl/4115F4F4LX9OI66QDK7EXJA",
  "aSMXOJaTTXGDXA5XDK591BFt/K11X202001223130430838912231322313223112280622981234AE2231222",
  "807237A0205A022311221422280423410229882331a2236A12231522840235A022841223142214322A5523",
  "2702272122312228024280231E234A441AZ/////V34A0ekyXXnWXvuWZpmyyddXvuWWWyWZnuykWWdWcaWWnx",
  "mdeeW30eWeWWWWWWXWWWgWWWWWWWWWWYaeWbWWWWWYfWWWWWmWWWWWWn00aWamWWYWYWmWWbWWWWWWWWWWfYaW",
  "YmWWWWXamWmeefWWWmYmW40ciWWmWWwuWXrmjiZhWwuWmWiWXqwjcWWZWYWWWWvmZWWW00X//p/o///x/x+l//",
  "m//////////ixp/ul////ys/+/llb//+/w//N000964520B600"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_clz : x64Isa.Hints := _decH #[
  "XT51310416020F100008000C300C0C080C00300C0C080C00300C0C080C00330208100008000C33081F0A2H",
  "012037010F0C03211C0C080C0D332109081D088001A00110000000454BG65JBA65135S1105BA65G64B5J13",
  "5J1116BA65G6IF4B5J136XB1138YAT4BG6Y7AY6K5JBA6529D8dG2319YAT4BG6Y7AY6K5JBA65YDD199lG111",
  "BYAT4BG6Y7AY6K5JBA65YDNYIEYKL19BX/G11A04059063323314202AYG435734302213722A424313301623",
  "2B122A1G22B20akWWmWyXmXuWWkWkWkWkWWmm30eaWWWWWaWWWmWWqWWWWWWWWaWX00aYeWWXWYWaWeWWgWWWW",
  "WWWWYbW40cWWWWiWmWuWWcWcWcWcWWWW00Z/pvl/lz/x/t/dz/X/l/l/l/lxr/N000664520B600"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_into : x64Isa.Hints := _decH #[
  "B814501103C0033210F3608400100010000000000000004799H58L4A5E7B6D167ZL1130800C0680B902334",
  "317301V22710yfvuYWW30eWWWWWen00aWmWWeWW40iWuuWWW00Z/p+///l//N000264520B600"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_slice : x64Isa.Hints := _decH #[
  "27171200100011000000060204338351319338307A234A3232A0208A222A20XWYYY3080aWW4000//t//N00",
  "061400"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : x64Isa.Hints := _decH #[
  "F714A013039003F31210F51212105083001000110000000468K46GA7J6N5L2E56XP22A0204338347338329",
  "311H41A130A0221142292520BA0206A622835206AF230A0YafunZpmYWW30YWWWWWWWWWen00XaemXYWWWeWW",
  "40uWXnmWWW00l/ytk/zx///l//N000564520B600"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_udiv_umod : x64Isa.Hints := _decH #[
  "YS7151043121212116020H1G3G300G30300G30300G303902081G3G3908210G052D23090C011H0H3H01173G",
  "0G3G070G370737070G370737070G3707370002081H370737000821111H3C3C0G011H080102133303330333",
  "033A0208133A08F0010001100000009E4F4EERQ5TKNA7B6MX165TFPJSKD8U0EltS000E4F4EER7BKDQ56MX1",
  "6NA5TFPJS8UTK19ElxS111F4F4EER7BKDQ56MX16NAX3H5TFPJS8UTK19F/xS114DFP4EJSERYMV5TNA7BQ5KD",
  "X16Z198U0Dc/T000O4F4EERYPGYPJQ5TKNA7B6MX16Z19Z2CZ2QZ03Z0OYQ55TFPJSYMV8UYTDKD1HOhyY/S11",
  "1M4F4EERYPJZ19Z2QZ0OX16YQ55TFPJSYMVNA7B8UZ4LYTDKDQ5TK6M0MZx/mS000M4F4EERYPJQ5TKNA7B6MX",
  "16Z19Z2QZ0OYQ55TFPJSYMV8UZ4LYTDKD10MY/nlS112M4F4EERYPJQ5TKNA7B6MX16Z19Z2QZ0OYQ55TFPJSY",
  "MV8UZ4LYTDKD10MY/nlS116M4EERYPJQ5TKNA7B6MX16Z19Z2QZ0OYQ55TFPJSYMVKD8UZ4LYTDb800MY/utU0",
  "00NZ19Z2QZ0OX16YQ55TYPJFP4F4EJSERYMVNA7B8UZ4LYTDb80KDQ5TK6M1GNdx/d11149FP4F4EJSERYMVQ5",
  "KD7B09lP000AFP4F4EJSERYMVQ5KD7BX161AAlP111BFP4F4EJSERYMVQ5KD7BX16Z191ABXlP11T020682230",
  "3063D736935112230322302239A12230323AA023BA020BA022302202A022302205A02230322304234AY722",
  "30023CAB638937833C22317YN22301232A0207A422A2042302A2L223062230022300yWZnuykWWWWdkWWmXv",
  "uWZpmyyddXvuWZmWxXWddWWyykkddZpmYenYWmW30eWbWWWWWWWmaWWWeXWWWgWWWWWWWWWWYmWWWWYWWXeWWW",
  "WWWWWWWWWWWWn00aWYmWWWWYmeYWWYXWmWWbWWWWWWWWWWeWWeWYXWWWqWWWWWWWWWenYabWW40iWXqwjcWWWW",
  "ZcWWWWwuWXrmjiZhWwuWXqWfWWZZWWiiccZZXnmWWWWWWW00l/////p/ul////w/dv//xz+l//m//////////l",
  "//l/xy//+Z/////////kzxtr//N000E64520B600"]
@[expose] def ext_bv_blast_udiv_umod : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 224),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_udiv : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_udiv : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_blast_umod : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_blast_add_into : x64Isa.Hints := _decH #[
  "H714A01203D003B21210H3F0821212116085001000100000000000000046458LGA7K6J5N2966XQ2337458L",
  "GA7K6J5NJ6197ZQ1190205338317348339321H2212422938230A0203A222849200A7200A0enWkafvuYWW30",
  "aWWWWWWWWWWen00YWnYYWemWWeWW40XcWWuuWWW00Z/v+zxv/k///l//N000564520B600"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_cpop_layer : x64Isa.Hints := _decH #[
  "XO5B0A0C0F0F062102020C16260D050C0G05012H0707070003030H081G3C3C0G0C3G3G0G0C3G3G0G0C3G3G",
  "0002081H3G3G00080H0H0H190008700100010000000000000005C4N8AQDAATKSJ9BRLDFDEP6U5209CYW222",
  "1D4N8AQDAATKSJ9BRLDFDEP6U5X190DcW2001F4N8AQDAATKSJ9BRLDFDEX19P6X57X83U510FnW2112F4N8AQ",
  "DAATKSJ9BRLDFDEX19P6X57X83U510FnW211B080270680590B122323422A26230312232422322223242315",
  "022302434C339YN22300kyWXxmzukydkWWWWWmWWc00YXWeWWbWWWWWWWWWbWWWWYYWW00XWWaWWYmWWWWWWWW",
  "WeWYWWWbe00cWciWWvmiuciZcWXsWWWWWW80d/yl/p//ul/////////d/xl//rlV000564520B600"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224)]

@[expose] def hint_bv_blast_cpop : x64Isa.Hints := _decH #[
  "Y8514104160409050000000202152107210700050H0G0113033C3C1C3C0C3C0C3C0C3G02081H3G0800084D",
  "0D0D0D0212133C3C030C3333030C3333030C33330G0218133C3C0G080A50C001A001100000009BSBX0T694",
  "F4LBKCAQJH6X55X370Bt7000EX7NX6EX37H65DSB69X0TX554F4LBKCAQJ10EklG111FX7NX6EX37H65DSB69X",
  "0TX554F4LBKCAQJX900F+lG000GX7NX6EX37H65DSB69X0TX90XB3X554F4LBKCAQJ1GGXv/G112GX7NX6EX37",
  "H65DSB69X0TX90XB3X554F4LBKCAQJ1GGXv/G1156CA4LQJ69H6X551B6XD1108694F4LBKCAQJH6X5537BD8b",
  "P3338CA4F4LQDQJ69H6YTB1G8bP1118CA4F4LQDQJ69H6YTB1G8bP1109CA4F4LQDQJ69H6YTBX551G9jP11I0",
  "40090B122313222312234A0202A02231G230A1233A0206A02231122A0222312235A6432C307Y32301A4210",
  "23122231022310X+WWWZtWWZtXxmzukyWWWWWXuWdZnuyWZtWWYYWWXXW30YWWXYWWWWWWWWWWmYWmmWgWWWWW",
  "YmWWWWWWWWWX00XWWWnWWWWWWWWWaeWWeeWbWWWWWWWWWmaaYmagW40wWWWXpWWXpWvmiuciWXmWWWuWZfqwiW",
  "XpeWWWWYWWW00/////y//+y/////////tl//dd/m////////+/ttw/nh/N000664520B600"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : x64Isa.Hints := _decH #[
  "aL300000001D0D0D0606061F1F071F071F062B0404040404040404040404040F0507070737312F05070707",
  "37062C312F0507070737062C312F050707071F060707073723312027312027062C312027062C312027062C",
  "312027062C312F060707073731511D03030303000301340F070707233C0C0C0608511G130C2C0102071H33",
  "030H033H0H0H033H0H0H033H0H0F0208133H0H0F0890010001000000000000000N3cA9VB5E0350007cLL4A",
  "cA9VB5EN5cFD2067XK2318cLL4AcA9VB5EN5cO6cFD108ZK1133dC0VB5E0350006dC0VB5EN5dHGdNC1F6XD1",
  "127dC0VB5EN5dHGdNCdQ71F7ZD11X102023D23010200A2205A4231A0204AR22A1E2210322A1I2210322A1I",
  "2210322A14200AI2210222A1A2210222A1E2210222A1E2210222A1E2210222A1E22108209A922103200A92",
  "2A142318P2210B2291Y022100cWdWWdWyZmkWXopXmWyWYWWpXpcWZciuivpXpcicivmvpXpcuWWcivmWvpcWZ",
  "ciWWWWWWmWaX10eWXeWWWWWWYeWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW",
  "00aWWqWWWWWWXaWaWXWWWaaWaWaWWWeWWXWWWaWWWmWWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00YWhWWhXibm",
  "sWWmWWmWiaWXiWWmYiXWaeaWnWmYaYWemeXWmYfmuYWepWeXYiXWauWWWWWWWXaC0l/p/+Z//////yt/t/y///",
  "tt/t/t///l//z///t//+///x//t////+////x////l//WWWWZ////V000264520B600"]
@[expose] def ext_bv_eval_ops_core : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 240),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_eval_ops_shift_mul : x64Isa.Hints := _decH #[
  "YI300000001D0D0D0505051F1F071F071F0525040404040404040404040927032C312F0A07070719272331",
  "2F0A070707192723312F0A070707192723312F090707073731292731292731292731292731292731300100",
  "01000000000000000H02043D23110202A2206A2200AX82211M2211M2211M22117230A0209A92211D2211D2",
  "211D2211D2211D22110vpXpcZciciuivmvpWXpcuWcixWWvpiWZciuWWWWmWaX1000YWWaWWeWWmWXWWYWWWaW",
  "WWWmWWWYWWWWeWWrgrgWWWW00eXWmYXWaYWeaWmeXcWmYeuYWfZWeXaiXWaeWWWWWWXaC0X/x//t//l/+//z//",
  "x///t///+////x////l/+WWWZ////V000264520B600"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 72),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : x64Isa.Hints := _decH #[
  "X2300000001303000905051F1F071F071F05250404040327312327002C312327002C313001000100000000",
  "0000000704001043E202A4230A2231A922A1D2281H22810vpcZciuivmWmWaX10YWWWWW00YWWWeWWXWXgWWW",
  "W00eXYXWaeaWmWWWXaC0X/x///l//z/yZ////V00024452000"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 432),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 416)]

@[expose] def hint_bv_eval_node : x64Isa.Hints := _decH #[
  "Y0300000001303000905051F1F071F071F052504040404040404080404040404040404AD27032C0023312D",
  "27002C312D27002C312D27002C312D27002C314D2F3D30010001000000000000000904001043E202A220BA",
  "4230AXQ2280L22A0H22A0H22A0H22A00cZiivpXpcicivmvpcZcivmWWWWWWWWWWmWaX10aWWWW00XWWWaWWWm",
  "WWYWWWeWWWWWWYrgrgrgWWWW00YXaaWnWmYaYWemeXYXWaemWWWWWWWWWWWWXaC0l///z///t//+///x///l//",
  "////uWWWWWZ////V000154520B00"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 496),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 352),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_eval_program : x64Isa.Hints := _decH #[
  "52A0112260840010001000000000000000226A45162111102053010aeY80YWe4000dv/lN0000345200"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 560)]

@[expose] def hint_bv_init_workspace : x64Isa.Hints := _decH #[
  "XQ48540000090G0G0G030303030707020F0803020303020305021H0602081605080703060F050502052F1G",
  "95210C0H0H12062527071605080C0H0H700100010000000000000005E997A4BGJX0NCQBOAKKG5D6LX33Q7S",
  "F1HEd1100F997A4BGJX0NCQBOAKKG5D6LX33Q7SFX451HFd110464BXFTXGMGJXBEX0N06000094BXFTXGMGJX",
  "BEX0N997A5D2659Y023K060280B1063123190200A0234A0237A0238A822947228152328222722233AI2291",
  "O22A4122A7122A892292563683513070204AH2292022701YM6cWWWqrgrfbWWWWWWWWWWW00XWWYWWWWWWWWW",
  "WWoWWWWWWW00mWXWYWWWWWWWWmfWnWoWWa10mWoWWmWWWWWWXWeWmWmWtkm00Z//+l/z/x//////t+lj+zsf//",
  "tT000964520B600"]
@[expose] def ext_bv_init_workspace : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_read_u32, hint_bv_count_atoms,
    hint_bv_validate_node, hint_bv_validate, hint_bv_hash_pair, hint_bv_aig_init,
    hint_bv_mk_and, hint_bv_aig_not, hint_bv_aig_or, hint_bv_aig_xor, hint_bv_aig_beq,
    hint_bv_aig_ite, hint_bv_lits_mark, hint_bv_lits_release, hint_bv_lits_alloc,
    hint_bv_coi_mark, hint_bv_dec_len, hint_bv_lit_bytes, hint_bv_write_dec, hint_bv_write_lit,
    hint_bv_write_dimacs_hdr, hint_bv_write_clause_end, hint_bv_dimacs_write, hint_bv_slice_ok,
    hint_bv_blast_extract, hint_bv_blast_append, hint_bv_blast_not, hint_bv_blast_bin_bitwise,
    hint_bv_blast_and, hint_bv_blast_or, hint_bv_blast_xor, hint_bv_full_adder_carry,
    hint_bv_blast_add, hint_bv_blast_eq, hint_bv_blast_ult, hint_bv_blast_get_lsb_d,
    hint_bv_copy_lits, hint_bv_blast_replicate, hint_bv_blast_rotl, hint_bv_blast_rotr,
    hint_bv_blast_ashrc, hint_bv_blast_reverse, hint_bv_blast_shift_var, hint_bv_blast_shl,
    hint_bv_blast_ushr, hint_bv_blast_ashr, hint_bv_blast_mul, hint_bv_blast_clz,
    hint_bv_blast_ite_into, hint_bv_blast_ite_slice, hint_bv_blast_sub_with_borrow,
    hint_bv_blast_udiv_umod, hint_bv_blast_udiv, hint_bv_blast_umod, hint_bv_blast_add_into,
    hint_bv_blast_cpop_layer, hint_bv_blast_cpop, hint_bv_eval_ops_core,
    hint_bv_eval_ops_shift_mul, hint_bv_eval_ops_div_cpop, hint_bv_eval_node,
    hint_bv_eval_program, hint_bv_init_workspace]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592),
   (("bv_eval_node", [i64, i32], [.bool]), 560),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 496),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 352),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 432),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 224),
   (("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 72),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 8),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 240),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_dec", [i64, i32], [i64]), 32),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0),
   (("bv_hash_pair", [i32, i32], [i32]), 0),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_read_u32", [i64, i64], [i32]), 0)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
