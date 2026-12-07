module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH2

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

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
  (.gpr (Reg64.r8)), (.slot 3 .w64), (.slot 7 .w64), (.slot 1 .w64), (.slot 8 .w64),
  (.slot 9 .w64), (.slot 10 .w64), (.slot 2 .w64), (.slot 4 .w64), (.slot 11 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 12 .w64)]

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
  "DBG2H0H01020002A00C020830083000000012JH7310201002JH7310201000ZWWrgrmWWggL0XWYmWWWWaeWW",
  "00mXeWWWXYaWW00XWaWWWmmXWW00klyd///yxp//V0000000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : x64Isa.Hints := _decH #[
  "XF5104040404040004080F0C161H02000200020F0C0G0G1A17151730043808003400030C0C083004160022",
  "1202200C205001000110000000A649NHX2AX0GX47L61C6X2110849NHX2AX0GX47L6X8IX6530C38d2371B49",
  "NHX2AX0GX47L6X8FX8IX65XFCXG30BX/200502003X9630731C32162331062702C1212062702C12120uiauX",
  "uWZmWZngWWbWWW30YWWYeWWWWWWWWW00XfWaXWaXaeWWXamXbgK0iaWYWueWuWXmWuWWWWW00l/////zb/tzdt",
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
  "YH3C041H04020113007300020813130807083D15060810310827030307070F110A0F08083G3F0A0A0G0G0B",
  "0B0F0F0B040F0404090A0F0G0G0B0A0G0G0B410307082808280A0G0B0828280828030708280828C0000000",
  "247C4FAH570490004AH7C574F13461104AH7C574F134611537CAH4F0310015AH7CX85X6DX96105Q1138AH7",
  "CXC0X85X6DX96XO7XM34FAGB8XM4D08XC0X85X6DX96AH7CXO7XM308XD0077XC0X85X6DX96AHZ577C07ZD00",
  "48XC0X85X6DX96AHZGB7CZFG08dD0017XC0X85X6DX96AHZGB7C07ZD0047XC0X85X6DX96AHZT77C07ZD001Z",
  "S230C0uWuWcWcXmWcWcWWWWWWWdkWWmcWyWquWaWXgreWWH0aXWYXWeWmaXWeWmWWWWWWWWoYWWeWWWYYWbWWW",
  "WWW00YWqXWmbWeYWmbWemWWgeWWWfXWWbWaWXXWYmWWWXg40eWeWYWYWmWYWYWWWWWWWZcWWWYWWWWeWYWeWWX",
  "WW00dx+tz+/r/lx+/r/k//+ed///bz//r/t/zy/ul///yhN000164520B600"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : x64Isa.Hints := _decH #[
  "A1800030301200C03030130010001000000001023000210000aW00YWH000dx+T0000000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : x64Isa.Hints := _decH #["616060F0F1000000000000X00dV00001400"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : x64Isa.Hints := _decH #[
  "K300407030C0C0306060601270F03030F0C0C0C0120010001011702C710211040410532A6B600XWWWW00mW",
  "aW40ZmWy00X+//t/N000024500"]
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
  "bK241510021A04190B0B02100F084F210F08230B0B03030H11060H08083G3H06060G0G0H0H0H0H0H040H04",
  "040H060H0G060H060G0G0H460807010H0H0G0G080H080G02020C131H0H00100000030B1B03100000083G0B",
  "0F0F030308070807080702020C13001B0B100B100000087010001503021F0803080F1826210608200B0B00",
  "0G001100030808303H070700000C0C0H0H0C040H040403070H00070C0700000H4300017B1726080B0H0GG6",
  "0840A0001608000806E0010001000000000000000114D01000374DMJG9AK5L85DA3B6M7XQ3307G9AKMJ854",
  "DDA5L47C0F7YE4B3E4DG9AKMJ85DA5LQ0PCX83X8EX6BO7RF4HG6IEigS45714D01000314D01000314D01000",
  "344Db0MbAN5L1F481008G9AK4Db0MbAN5L85DA26F8Z2213CG9AK4Db0MbAN5L85DAbD6bEFbRGbPB4H70CCXh",
  "24D914D01000XI020B3H431A38112281123730239A9239A82308341703374417033724170337C233714347",
  "273123572233762357043672751439C2C302337123374233702344H636933C32A1435834A0207A122A2023",
  "2A5434832A0206A022806239AC223414303283C835934133832A0208A022A20232A0206AA239AC230AF43A",
  "339A0203AY8235A1433A3280230CB203A7837C307369341F203A5203A1223A022A90rXeWegmrbeamWWWWWW",
  "WWWWWWWWXxmWaXmZWWYYWgmWWWWWWXgWWWWWWWWWWWWWWZtWWeZWcWWaeK0mWWWXWWWWWWWWWWWammWYWWWWWW",
  "WWmWWWWWWWYWWWWWWWWWWWWWWWfXWWaWWWWW00fWWWWWWWWeWWWWmWWmWWYoWWWYeeWXaXYemWWWeWWbWWWWXW",
  "WWWgWYWWWbaWWWammWYeYYXY10aWWWWWWWWWWWWWWWWWWWWWWWvmWWWmWWXWamWWZaoWWWWWWiWvmWWWWWWWWW",
  "XpWWWXWWWWWW00////b////////d///+l/+///oX///vll/ytzvk////l//rg///z////gtwl//aZ///o+//vl",
  "xvzxT000C64520B600"]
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
  "M31F6B1130804700902105332308J22800ddWdWWamcW30aWWYWWWWWmn00YWWXWaYXWee40ZpmZnWWWWW00/v",
  "//y/pxz/llN00014452000"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : x64Isa.Hints := _decH #[
  "XV71290A070207211F0102011337370307333303073333030733330G030208133C3C0G080A010201173G3G",
  "070G3737070G3737070G3737030702081C37370308700100011000000055J069NF568A05R0006J0698ANF7",
  "5561G6XN1106J0698ANF75561G6XN1165J069NF56YJA135R1105J069NF56YJA135R1110A0270580090410B",
  "30ZtWWdkZtXxmzuWWWkyWWzukydkZtWWamWW30YWWXeWWWWWWWWWWeeWWbWWWWWWWWWWXWWWn00XWWWqWWWWWW",
  "WWWbaaWWYmWWWWWWWWWqnXWW40XxmYZtXxmzukyWWWdkWekydkZtXxmWWWeW00X/y//+Z/////////mtp//ul/",
  "///////+Yzy//N000054520B00"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : x64Isa.Hints := _decH #[
  "C51311501095F121A333F1608300190011000000044B96DF55B164B112060B90610438200A0dkWduam30eW",
  "WWWXWX00aWWYWWnW40ZtWZiWW00X/p//x/+z/N000064520B600"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : x64Isa.Hints := _decH #[
  "H510101314115000H011F370F3C510F36085001300110000000054A79866B5D05U007A4AOON0NKM56B5DI3",
  "IE7916A/011194AOONKM56B5DIE79Q6109lG1140A0470080690B1023O430A08A9432731AL22800XumWyyWf",
  "WWim00mWWWWWWWYaWaI0eXWWWWaYWWmY90yWWkkWWWWWW00d/dz////rx/+/v5000364520B600"]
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
  "E61411A012F3D0F3B21210F3906213001P0010000000046DP457IHA6O5K2E96XL2290205336338329311E2",
  "34A141803080221142292C2284G230A741AZ/////V34A0aWkafvuYeW30XWeWWWWWWWn00eWWemWWemW40dWW",
  "yyWWW00X//lz/k///k//N000564520B600"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_eq : x64Isa.Hints := _decH #[
  "B613A012F370F3C212105083001900110000000357E46EA6B5D2955P233060690B104332308S200A0eppma",
  "W30eWWWWWn00anWWWmW40XvuWW00Z/oz//+//N000164520B600"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_ult : x64Isa.Hints := _decH #[
  "E613A014F472102303F1F372106083001000110000000357B45EA5D6E2965P236060680B105332309G2290",
  "6200A82290B200A0pnuWfvuaW30mWWWWWWWWn00fWWWYmWWmW40XuyWWuuWW00d/b///w//+//N000164520B6",
  "00"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_get_lsb_d : x64Isa.Hints := _decH #[
  "561281007302001000110000000548321338303319222301429128332230022120XdaY3080m40ZmW00//+/",
  "N0004000"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : x64Isa.Hints := _decH #[
  "U50016F020F021H3G3G0H0G3H3H0H0G3H3H0H0G3H3H0F0H02081H3G3G0F08300000001473906C571F4D110",
  "473906C571F4D1100XxmWZtXxmzukyWX/10XWWWqWWWWWWWWWWmW80mWWgWWWWWWWWWaeW40zuXXxmzukydkYW",
  "x00kl//X/////////pl/N0000000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : x64Isa.Hints := _decH #[
  "E61150907020721010102170706084001D0011000000041HD0110025HD794A5B65165R1120800805906102",
  "3E20BA0XWW30mWamWX00eXYgYW40mWWWm00//dzxhx/N000064520B600"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : x64Isa.Hints := _decH #[
  "K6131041F0H0G01180C37073703080C3707370308300100011000000046C066HF55JGIH136XR1130604905",
  "102332308B22800kkWddWWmm30eWWaWWWWWX00aWWYWWaebW40dtWZxmWWW00Z/p//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : x64Isa.Hints := _decH #[
  "K6131041F0G0H01180C37073703080C3707370308300100011000000046C066HF55IGJH136XR1130604905",
  "102332308B22800kkWddWWmm30eWWaWWWWWX00aWWYWWaebW40dtWZxmWWW00Z/p//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : x64Isa.Hints := _decH #[
  "M6131041G0C0C370306011F0H080C3F080C3H0H3H0F08300100011000000047C066HG55N7P6O31F7R11306",
  "04905102332308H22800XvuXuWXumm30XWWWmWWWWWX00mWWeXWmWbW40yyWyeW+WW00l+l//dy+//r/N00013",
  "45200"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : x64Isa.Hints := _decH #[
  "X751311301002H0C3C02021G3707370G073G0G3G0G073G0G3G0G073G0G3G0F0G02081C3707370F08400100",
  "011000000045B065F356KH1F5R1105B065F356KH1F5R111060590410230kkWWkkZpmyyddWWyuam30eWWYmW",
  "WWWWWWWWWeWXWX00aWWXeWWWWWWWWWXaWWnW40dtWadtXzulkZxmWkiWW00X/p//yd/////////zt/+z/N0000",
  "345200"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : x64Isa.Hints := _decH #[
  "Y3610101314104041506310300003C012B0F3701000H180C0F0F3C080F0F3C020F0F3C1D3F332106080608",
  "08060B08182C3C210608011104000030192321021633210D08D001900110000000084A8L9N6C6K567D7J08",
  "dU0098P5J96K9N8L4A7D7J168cU112E4ARMP5J9X1QX5I9N636K7D7J8LVKSO2B6Eh+Q222E4ARMP5J9X1QX5I",
  "9N6K7D7J8LVKSOX860Ej+Q001I4ARMP5J9X9BXGPX1QXHRX5I9N6K7J8LVKX8SSOXE7XEE16IdtpA110J4ARMP",
  "5J9X9BXGPX1QXHRX5I9N6K7J8LVKX8SSOXI6XE7XEE1CJltpA11A1J90110015J96K4AP59N1B5J1109P5J96K",
  "9N8B8L4A7D7J2609jU2345J96K4AP5ZDB105J1116J96K4AP5ZDBZME1D6XJ11F083780B8041023063AC3873",
  "19N200AD239A322810232A963393BA318923014635734A364422ABS22A2H22B702210XG2281A230A0nuWnn",
  "uWWWfuWWWWWWnxnuXuXuWWdWWkXWeXWWim00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWWbWWWf",
  "XamWeYXYWfWWWWeWeWaWmWXWYWYgWWmY90yWWu+WWWWyWWmWWWWzu+W+W+WWZmWcmWWWWWWW00X//b//r///jz",
  "o//lxyv/b////l/l/t+//z/x/xh/+/v5000C64520B600"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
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
  "YI614104163B011A303C210508143107222337010102011G3G0G3G0G3G0G3H0G0208133H081803021G3000",
  "300G003G0G3G0G003G0G3G0G003G0G3G0H0G0208133G0G3G0H0831032C03211H333C03210B081A08D001I0",
  "010000000057DI4F4E7DI6596J1B7Z91109D0DI4F4E7DI6MB596J159kJ115A7DI6XA54F4EX9SXDIDI596J2",
  "BAAz5231B7DI6XA54F4EX9SXDIDI596JXIA1BBXz5111C4F4EX9SI6XDIXNODIXA57D59XIA6J1HCZ/4110C7D",
  "XIAI6XA54F4EX9SXDIXNODI596J1HCZwB110C7DXIAI6XA54F4EX9SXDIXNODI596J1HCZwB116C4F4EX9SI66",
  "JDI7DXIAXNOXA5XDI590CY/K000C4F4EX9SI6XDIXNODIXA57D59XIA6J1HCZ/4110C4F4EX9SI6XDIXNODIXA",
  "57D59XIA6J1HCZ/4116E4F4EX9SI66JDI7DXIAaSRXNOaTPXA5XDI591BEh/K11T063030B800132379122303",
  "223032230822971233AE2230A236A0205A0223012213623310229782321a3235A12230522130234A022831",
  "223042213322A452317022711223052230E233A441AZ/////V33A0ekyXXnWXvuWXvukkZpmyyWWZmWdZnuyW",
  "WZmcaWWnxmdeeW30eWeWWWWWWXWWWgWWWWWWWWWWWnWWqWWWWWWamWWWWmWWWWWWn00aWamWWYWYWmWWbWWWWW",
  "WWWWWaemWgWWWWWYoeWeeefWWWmYmW40dkWWuWW+yWm+ydtXzulkYWXuXZvy+kWWXuYWWWWzuZWWW00X//p/o/",
  "//x/x+l//m//////////pkl/X/////uhl/lllb//+/w//N000864520B600"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_clz : x64Isa.Hints := _decH #[
  "Y2513104150201100008000C300C0C080C00300C0C080C00300C0C080C0033000208100008000C33081F0A",
  "2H0120370100080F0C032100081C0C080C0D3321090800087001A0011000000045BA664BG55D135J1105BA",
  "66G54B5D135J1105BA66G54B5D135J1158BA66YBR4BG5Y8AY7P5D2908c3233BBA66YBR4BG5Y8AY7P5IYEOY",
  "JEYNK19BX+311A060490B10638202AYJ43573430232A42301642A428222313A233B122A1K22B30eyWWYWWd",
  "WiWkWWXuXuXuXuWWmm30YeWWWaWWeWWWaWWbWWWWWWWWWWWX00XamWWYaWamXWYWWYmWWWWWWWWgbW40kWWWWW",
  "ZmaWdWWeyWyWyWyWWWW00Z/yY/+/vt/o/z/v/lulz/z/z/z/Zr/N000664520B600"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_into : x64Isa.Hints := _decH #[
  "B814501103C0033210F3608400100010000000000000004799H58K4A5E7B6D167ZL1130800C0680B902334",
  "317301V22710yfvuYWW30eWWWWWen00aWmWWeWW40kWyyWWW00Z/p+///l//N000264520B600"]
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
  "F714A013039003F31210F51212105083001000110000000468P46GA7I6O5K2E56XP22A0204338347338329",
  "311H41A130A0221142292520BA0206A622835206AF230A0YafunZpmYWW30YWWWWWWWWWen00XaemXYWWWeWW",
  "40yWXvuWWW00l/ytk/zx///l//N000564520B600"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_udiv_umod : x64Isa.Hints := _decH #[
  "YU715104312121211602011H3H3H003H3H003H3H003H3G0H02081F3F3G08210G052D230C011F0F3F173G0G",
  "3G070G370737070G370737070G370737000702081H370737000821111H3C3C0G011F080102011333033303",
  "33033G030208133G08F0010001100000009D4BELQ5TINA796RX165PFMJNKD8T0DdxU000D4BEL79KDQ56RX1",
  "6NA5PFMJN8TTI1GDdzU110D4BEL79KDQ56RX16NA5PFMJN8TTI1GDdzU116CFM4BJNELYNQ5PNA79Q5KDX168T",
  "0CY/T000M4BELYQGYQOQ5TINA796RX16Z2CZ2JZ13Z1SYR55PFMJNYNQ8TYUDKD1FMY/WlU111K4BELYQOZ2JZ",
  "1SX16YR55PFMJNYNQNA798TZ4EYUDKDQ5TI6R0K+/y6000K4BELYQOQ5TINA796RX16Z2JZ1SYR55PFMJNYNQ8",
  "TZ4EYUDKD10KtydU110K4BELYQOQ5TINA796RX16Z2JZ1SYR55PFMJNYNQ8TZ4EYUDKD10KtydU117L4BELYQO",
  "Q5TINA796RX16Z2JZ1SYR55PFMJNYNQKD8TZ4EYUDb870LXlydU000LZ2JZ1SX16YR55PYQOFM4BJNELYNQNA7",
  "98TZ4EYUDb87KDQ5TI6R1GLX+/xG1148FM4BJNELYNQQ5KD7908dT0009FM4BJNELYNQQ5KD79X161G9dT1109",
  "FM4BJNELYNQQ5KD79X161G9dT11G04008063363C73593418238A5239A023AA020BA3202A3205A9233AYB23",
  "BAA637936832C22303YK201A2231152211022110kWWykdZmWWWWdkWWmXvuWXvukkZpmyyWkWcueXvuWZpnvu",
  "yykkWYenYWmW30aWYmWWWWWWWmaWWWeXWWWgWWWWWWWWWWYWWWWWmWWgWWWWWWWWWWWWWWWWn00YWXeWWWWWgm",
  "eYWWYXWmWWbWWWWWWWWWWWWXWWmeWWbWWWWWWWWWXenYabWW40dWaldpvuWWWWZsWWWW+yWm+ydtXzulkWdmYe",
  "WWyyWnvuyykkddWWWWWWWW00d/////v/yd/////Y/dv//xz+l//m////////////z/+/d//m/////////ykzxt",
  "r//N000D64520B600"]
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
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_blast_umod : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_blast_add_into : x64Isa.Hints := _decH #[
  "F714A012F3D0F3B21210F39052121214001000100000000000000046468PGA7R6I5O2K96XQ22B020433834",
  "7358339321G41A031A02212422935201A2230132285E230A0209A8231A0XYaWkafvuYWW30eWWeWWWWWWen0",
  "0YaeWWemWWeWW40dWWyyWWW00X//xtlz/k///l//N000664520B600"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_cpop_layer : x64Isa.Hints := _decH #[
  "XP5D050C0B0B062102020C1626090F0C012H0707070003030H0802011G3C3C0G0C3G3G0G0C3G3G0G0C3G3G",
  "000G02081H3G3G00080H0H0H1A0008700100010000000000000005A4K85Q9A5SO9DRFREDBP620AA2221B4K",
  "85Q9A5SO9DRFREDBP6VA0BXW2001D4K85Q9A5SO9DRFREDBVAP6X37X6310Dm2110D4K85Q9A5SO9DRFREDBVA",
  "P6X37X6310Dm2118080570B8029001E23131223142231222312230332329YS22300ZtWWdkZtXxmzuWWWWWm",
  "WWc00meYWWXeWWWWWWWWWWeWWWYYWW00eWXWWWqWWWWWWWWWbYWWmWWbe00XmXxmYZtXxmzukyWWjmWWWWW80X",
  "//Z/y//+Z/////////nv/+///rlV000364520B600"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 240)]

@[expose] def hint_bv_blast_cpop : x64Isa.Hints := _decH #[
  "YC5141041604050D00000002021D2107210D00000113033H3H0C081H3H0H3H0H3H0H3G0H02080C081H3G08",
  "0C084909090902121C3H3H0C0H3C3C0C0H3C3C0C0H3C3C030C02181C3H3H03080A50B001A001100000009A",
  "SBX07654F4EBOCAQKH6X3D0Ad7000CX50SBX0765X3DH6594F4EBOCAQK1CCZoE111EX50SBX0765X3DH659X7",
  "CX934F4EBOCAQK1GEkkE110EX50SBX0765X3DH659X7CX934F4EBOCAQK1GEkkE1185CA4EQK65H61D5D11076",
  "54F4EBOCAQKH63BD97XP3338CA4F4EQ9QK65H6Z0D138bP1108CA4F4EQ9QK65H6Z0D138bP1108CA4F4EQ9QK",
  "65H6Z0D138bP11F06303059001522302232A0202A02230G233A1231A0206A02230122A31201A02230YS223",
  "022230022300X+WWWZtWWXxmzukydkWWWWWXuWWdZnuyWWzuWYYWWXXW30YWWXYWWWWWWWWWWeXWamWaaWWWWW",
  "XWWWWWWWWWWX00XWWWnWWWWWWWWWYaWWYeWYgWWWWWWmWWaaaYmagW40xWWWXxmWmzukydkZtWWuWWWyWXZvy+",
  "kWWkwXWWWYWWW00/////y//+y/////////xt//ud/uX/////+l//rttw/nh/N000464520B600"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : x64Isa.Hints := _decH #[
  "aM300000001303000B05051F1F071F071F05290404040404040404040404040F0607070737312F06070707",
  "37052C312F0607070737052C312F060707071F050707073723312027312027052C312027052C312027052C",
  "312027052C312F050707073731511G030303030D0D01340F070707233C0C0C0508511G130C2C0102011H33",
  "030H033H0H0H033H0H0H033H0H0F0H0208133H0H0F0890010001000000000000000N4cAHcAEV95B04B0009",
  "cLD4AcAHcAEV95BN6cFGcFK2059ZC231AcLD4AcAHcAEV95BN6cO5cFGcFK10AdC1133dC0V95B0350006dC0V",
  "95BN6dHGdNC1F6XD1106dC0V95BN6dHGdNC1F6XD11M04061023D230A020BA2204A4232A0205AR22A2I22A2",
  "M22A2M22A2420BAL22A2D22A2H22A2H22A2H22A2N209AD430A07A5231C322A2E42702C1R22920XmXuWWyZm",
  "kXuWXopXmWyWYWWpXpcWZciuivpXpcicivmvpXpcuWWcivmWvpcWZciWWWWWWmWaX10YWWgWWWWWWWWeWWWYWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWWbaWaWXWWWaaWaWaWWWe",
  "WWXWWWaWWWmWWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmWkaWXiWWmYiXWciaWvmmZcYW",
  "iueXmmYfmuYWipWeXoiXWauWWWWWWWXaC0Z/y//m///////mt/t/y///tt/t/t///l//z///t//+///x//t///",
  "/+////x////l//WWWWZ////V000364520B600"]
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
  "WWWmWWWYWWWWeWWrgrgWWWW00eXmmZXWcYWiaWueXcWmYiuYWfpWeXciXWciWWWWWWXaC0X/x//t//l/+//z//",
  "x///t///+////x////l/+WWWZ////V000264520B600"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : x64Isa.Hints := _decH #[
  "X2300000001303000905051F1F071F071F05250404040327312327002C312327002C313001000100000000",
  "0000000704001043E202A4230A2231A922A1D2281H22810vpcZciuivmWmWaX10YWWWWW00YWWWeWWXWXgWWW",
  "W00eXpXWciaWuWWWXaC0X/x///l//z/yZ////V00024452000"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 416),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_eval_node : x64Isa.Hints := _decH #[
  "Y0300000001303000905051F1F071F071F052504040404040404080404040404040404AD27032C0023312D",
  "27002C312D27002C312D27002C312D27002C314D2F3D30010001000000000000000904001043E202A220BA",
  "4230AXQ2280L22A0H22A0H22A0H22A00cZiivpXpcicivmvpcZcivmWWWWWWWWWWmWaX10aWWWW00XWWWaWWWm",
  "WWYWWWeWWWWWWYrgrgrgWWWW00YXqaWvmmZcYWiueXpXWciuWWWWWWWWWWWWXaC0l///z///t//+///x///l//",
  "////uWWWWWZ////V000154520B00"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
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
  [(("bv_eval_node", [i64, i32], [.bool]), 544)]

@[expose] def hint_bv_init_workspace : x64Isa.Hints := _decH #[
  "XQ48540000090G0G0G030303030707020F0803020303020305021H0602081605080703060F050502052F1G",
  "95210C0H0H12062527071605080C0H0H700100010000000000000005E997A4BGIX0OCLBJAPKG5D6KX33Q7S",
  "F1HEd1100F997A4BGIX0OCLBJAPKG5D6KX33Q7SFX451HFd110464BXFRXGSGIXBEX0O06000094BXFRXGSGIX",
  "BEX0O997A5D2659Y023K060280B1063123190200A0234A0237A0238A822947228152328222722233AI2291",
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
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_eval_node", [i64, i32], [.bool]), 544),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 352),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 416),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 240),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384),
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
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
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
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]), 30928),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 816),
   (("ar_check_main", [i64, i64, i64, i64, i64], [.bool]), 800),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 768),
   (("ar_setup_dynamic", [i64], [.bool]), 64),
   (("ar_do_cone", [i64], [.bool]), 720),
   (("ar_do_gate", [i64], [.bool]), 312),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_install_rule", [i64, i32, i32], [.bool]), 112),
   (("ar_dcanon", [i64, i64], [i32]), 96),
   (("ar_daxpy", [i64, i64, i64], []), 0),
   (("ar_dmul", [i64, i64, i64], []), 32),
   (("ar_dlit", [i64, i32, i32], []), 32),
   (("ar_dzero", [i64], []), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [.bool, i64]), 152),
   (("ar_build_R", [i64, i32], [.bool]), 160),
   (("ar_store_rule", [i64, i32], [.bool]), 72),
   (("ar_load_rule", [i64, i32], [.bool]), 144),
   (("ar_build_sp0", [i64], [.bool]), 528),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_apply", [i64, i32], [.bool]), 672),
   (("ar_merge_products", [i64, i32], []), 448),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_sort_combine", [i64], [i32]), 160),
   (("ar_compact", [i64], []), 40),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48),
   (("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [.bool]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("ar_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("ar_pch", [i64, i64, i64, .bits 8], [.bool, i64]), 0),
   (("ar_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_csub", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("u64_mul128", [i64, i64], [i64, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720)]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH2
