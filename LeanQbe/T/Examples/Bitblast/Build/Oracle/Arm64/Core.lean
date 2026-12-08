module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X23))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X29))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X28)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X26)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.slot 0 .w64), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X15)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X27)))), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 7 .w64), (.slot 8 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_read_u32 : armIsa.Hints := _decH #["14000030000010F0000000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : armIsa.Hints := _decH #[
  "H2110020304050226030310020708050608300150010000000032594A25621221040010236762666462606",
  "00eWWWW20afWYf10aZWa00Z/pb/xbT00004452000"]
@[expose] def ext_bv_count_atoms : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate_node : armIsa.Hints := _decH #[
  "aV590B0B1313131B120404040C0C04040C010C0404040C0D0D0D0505051E0E0E1B0B0A10070207000D0D05",
  "05051E0E0A1002000D05050A120C0D05050A1C0D0D0505050E0E0A152A10070407000D0D0505050E0E0A15",
  "23000400000D05050A1A1C000E000F041D0D0505050E0E0A152A1C0C0500050F041D05050A1A1004000D0D",
  "0505050E0E0A152A1C0C04041D0E0E0A1C0F0F0F0105030C03080D0505051460010001000000000000000R",
  "01000104010001060100010T060060210432430731802093120A312053120B3120C3X720533200332013G2",
  "05332013X4200312053020B312013J200312053E2053P200312053020B3O205312013F200312053020B3X1",
  "227082281X42616161616X763636G636B6A6A6261626G62616E616K626162696C616C6261626L656869600",
  "YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWW00efXWWeYfaWWgWWeYWoWWbWmaWmWWWqW",
  "WWWqWeWaWWYmWWWYrgrgrgqW00ZWaWiZWWWWWxWWZWXeWWjmWgWcWWXsWWWXsWZWXmWiuWWciuWWWWWWWW30X+",
  "/lbz+/lvjt//Zt/lu+x//n+/t+/l/+dz//+c/hltt/u/t//uaWbWWWd/V000284520B9AC00"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : armIsa.Hints := _decH #[
  "R240C1100082101440D090E0G0E0E0A0303030114122508030303124001200100000000A346QEJH0340006",
  "46QEJHHAG9IG156XS11804051043A2023520030202302093F2303H2230G1676J60626G666G0XYWmWWWWWW0",
  "0mYYeWbWqf50uWWWdsmWWaG0l/t+lxxl/n+tbL000164520B900"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : armIsa.Hints := _decH #[
  "B2000030300030000030000000000000xD0Z/V0000000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : armIsa.Hints := _decH #[
  "EBI2J070102020J0120730208330840000000100000002J77K13201023J77KNJ13301005A6G656F6A6iWbg",
  "raWWWggL0aWgWWWWXaeWW00YWbWWWWeoaWW00aWWWWaWWWWW00Zv/m////kxp//V0000000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : armIsa.Hints := _decH #[
  "XG4K0104040404040K04080J031L1K02070D070D0J030M0M1N1O1P1Q33043C083I0403070J0J0C33041L07",
  "1302120223335001300110000000A640NKX2NX0MX4OLL1Q6X2110840NKX2NX0MX4OLLX8QX6P33J78d2371A",
  "40NKX2NX0MX4OLLX8QX6PXFJXG70A/2005XAE30D31E32333734F35G36H040I32D0322E12A2322732F42G52",
  "H60A2322732F42G52H67XB6N60606B606C6yiaeXuWXuWZngWWbWWW10YWWYeWWWWWWWWW00XfWaXWaXaeWWXa",
  "mXbgK0iaWYWueWuWXmWuoWWmW00l/////zb/tzdtytl//zs/WXgN0007000"]
@[expose] def ext_bv_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_bv_aig_not : armIsa.Hints := _decH #["1100000000000030000000"]
@[expose] def ext_bv_aig_not : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_or : armIsa.Hints := _decH #["333071000000000000V0000000"]
@[expose] def ext_bv_aig_or : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_xor : armIsa.Hints := _decH #[
  "449050A10020602805104302003000000000dV00004452000"]
@[expose] def ext_bv_aig_xor : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_beq : armIsa.Hints := _decH #["1400000000000070000000"]
@[expose] def ext_bv_aig_beq : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112)]

@[expose] def hint_bv_aig_ite : armIsa.Hints := _decH #[
  "7440404100610101001000112060270410538230300000L000d/+H0001345200"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_lits_mark : armIsa.Hints := _decH #["1200001000000070000000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : armIsa.Hints := _decH #["2370D100000000010804000dN0000000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : armIsa.Hints := _decH #[
  "C370117071K0K08030K080303200100011000000003D62606aH000nW40YeW00Z/+j/N0000000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : armIsa.Hints := _decH #[
  "YG3L041J04020I1K077K02083K0803083Q1M0308102701082K07070K0K0I110I0N0C0C3P3O0I0I0P0P0N0N",
  "0O0O0N040O0404040I0O0P0I0N0I0P0P0N41070K082808280I0P0N0828280828070K08280828C000000024",
  "7L40AJ530490004AJ7L53401K461115AJ7L53DI401K5E11337LAJ400310016AJ7LX7MX5QX832Y01R106Q11",
  "39AJ7LXB0X7MX5QX83XNKXL72Y01R4OIPN9dM4F09XB0X7MX5QX83AJ7LXNKXL72Y01R09dD0078XB0X7MX5QX",
  "83AJZ4K7L2Y01R08ZD0049XB0X7MX5QX83AJZFN7LZEP2Y01R09dD0018XB0X7MX5QX83AJZFN7L2Y01R08ZD0",
  "048XB0X7MX5QX83AJZSK7L2Y01R08ZD000AB626F6A6G646C636K636ZWZWWuWucWWuWuWWWWWWWzuWYWuXmYp",
  "WWuWgrgWWH0maWeaXWYWmaXWYWWWWWWWWYeeWXWWWWeeWqWWWWm00eYmaYWqXWeYWqXYWWXfWWWXaaWWqWmWaa",
  "WgWWWWg40XWXWWeWeYWWeWeWWWWWbgiuWZgeWWWXWWeWWWWeW00/lw/tx+tz/lx+tzx/uXW///ytt/+t+//tp/",
  "X////hN0000000"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : armIsa.Hints := _decH #[
  "A1C0003030120070303013001000100000000102300021018600aW00YWH000dx+T0m400000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : armIsa.Hints := _decH #[
  "616060000100000406261606000000X50dV00001400"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : armIsa.Hints := _decH #[
  "K30040K03070703060606012K0J03030J07070701200100010117027K10211040410539162636060656360",
  "60600XWWWW00mWaW40ZmWy00X+//t/N0aWX00024500"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : armIsa.Hints := _decH #[
  "531001303101015310111003562626104020a10d/R0000000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : armIsa.Hints := _decH #[
  "380101001020483B62626rA0000000l//V00001400"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : armIsa.Hints := _decH #["1200013620000000V0000000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : armIsa.Hints := _decH #[
  "bH24151E0D19041G0A0A021S0T086K010A082B0F0F0B0B0K110K0I0C0C3J3P0K0K0J0J0I0I0P0P0I040P04",
  "04040K0L0J0K0I0K0J0J0I4A0C030100000K0K0C00080K0202071310000S10000S070F1F0B1F0F0S083K0F",
  "0J0B0I0I0C03080308030202072S2S2S2S0S087F1F0F0305030210080308001847010A082T0B0B0T0T0311",
  "030K0C0C373I030307070K0K0I0I0K040I040404030J07030K0307070I4S03017B1T2A080B0T0JGA084FA3",
  "031508030C05E00100010000000000000001146010003746MTGGAE5U85D93ABS7XQ3307GGAEMT8546D95U4",
  "37SA7YE4B3D46GGAEMT85D95UQSP7X8BX6FO3RA4LKJIDdwS4F7146010003146010003146010003446b0FbA",
  "V5U10481008GGAE46b0FbAV5U85D92A08Z2213CGGAE46b0FbAV5U85D9bDAbE0bRTbPB4J7KICZh24F914601",
  "000I040J1043I20K3YN23073231814323331022133428221342328040A3232642302E1O430L31132328D42",
  "312E2C20A3G2313YB2301K832833734L356N2231XIF63606967636K636P656168616160606160606062626",
  "0606E61616A62626262606E61606266626A67636K636X96N686U64626rXeWegmrbeamWWWWWWWWWWWWWWXxm",
  "WaXmXmWYWWgmXaoWWWXgWWWWWWWWWWWWWWZtWWeZWZWWaeK0YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWa",
  "WWWWW00fWWWWWWWWeWWWWmWWmWWYoWWWYeeWXaXYemWWWeWWbWWWWXWWWWgWYWWWbaWWWammWYeYYXY10aWWWW",
  "WWWWWWWWWWWWWWWWWgqvmWcqmWWXWamWWZaoWWbeWWiWvmWXeWWWWWrfpWWjfWWWWmW00////b////////d///",
  "+l/+//mYX///vll/ytzvk////l//rg///z////gtwl/WaZ///o+//vlxvzxT0006B4520B9ACJMK00"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : armIsa.Hints := _decH #[
  "D4K0K1J080110040300070K0D003001000100000000149K67538K04E0001J6XW90e00ab00mWW00Xy/trV00",
  "00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : armIsa.Hints := _decH #[
  "N600111100413011J0K09011I0L0C0L3I080P3L0L3L0I08400100011000000025855A697H4605F0036H085",
  "LJ5AN9MK1I6B1130805600802104332307J22706V62646464656ddWdWWaWYW10aWWYWWWWWmn00YWWXWaYXW",
  "ee40ZxmZnWWWWW00/v//y/pxz/llN00014452000"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : armIsa.Hints := _decH #[
  "XV6001290A0302031001100102071J33330J033J3J0J033J3J0J033J3J0I02081337370I080A0102071335",
  "350503353505033535050335350I02081337370I088001L0011000000055JL69N0568A05R0006698AJLN07",
  "5561I6XN1127698AJLN075Q7561I7ZN1131JL0110005JL69N056YIA1I5R1126JL69N056YIAYL71I6XR1120",
  "A0260570080410B3I20F3X2E6F616365606365606365606365676365646661636560636560636560636567",
  "63656XxmWdkZtXxmzuWWXxmWdkZtXxmzuWaWWW10XWWWqWWWWWWWWWfXWWWqWWWWWWWWWfWWWn00mWWgWWWWWW",
  "WWWammWWgWWWWWWWWWanXWW40zuWZtXxmzukyWWWzuWZtXxmzukyWWWeW00X/+l//X/////////o+l//X/////",
  "////ozy//N000054520B00"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : armIsa.Hints := _decH #[
  "D40012001150160121E303016083001A0011000000044BA69F55G164B11206008091043820233U63666dkW",
  "dyaW10eWWWWXWX00aWWYWWnW40ZtWZiWW00X/p//x/+z/N000064520B900"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : armIsa.Hints := _decH #[
  "K510101200130011A0B0U011033003740010035085001F00110000000054679856G5E05U007846OUNBMA6G",
  "5EIF79158dG111946OUNBMA6G5EIF79Q5179lG1150A0560070980B1043O20A3N208312083120834X4646F6",
  "46XuWWyyWeWWam00mWWWWWWWYaWaI0eXWWWWaYWWmY90yWWkkWWWWWW00d/dz////rx/+/v5000094520B9ACJ",
  "00"]
@[expose] def ext_bv_blast_bin_bitwise : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_and : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_and : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_or : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_or : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_xor : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_xor : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_full_adder_carry : armIsa.Hints := _decH #[
  "B50011J01170113011301002001000110000000306028051043323077230301000nY4000Z/kzxN00013452",
  "00"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_add : armIsa.Hints := _decH #[
  "J500130011A01293E093G1901100100350913013001B0011000000046DB467FHA6T5U2S56XL234080A70M8",
  "0J1043C20C3N2003E20K34M646C646kWXvuYWW10eWWWWWWWn00eWWemWWemW40dWWyyWWW00X//lz/k///k//",
  "N0000B4520B9ACJMK00"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_eq : armIsa.Hints := _decH #[
  "E50013A01203300371701100105083001900110000000357E46EA6F5G2955P232080B70A8091043X020033",
  "I646C6ZpmaW10eWWWWWn00anWWWmW40XvuWW00Z/oz//+//N000074520B9A00"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_ult : armIsa.Hints := _decH #[
  "H50013A01404313010230301333100105083001000110000000357946EA5G6F2E55P232080070A8091043X",
  "G20B33X565686ZnuWXvuaW10mWWWWWWWWn00fWWWYmWWmW40XuyWWuuWW00d/b///w//+//N000074520B9A00"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_get_lsb_d : armIsa.Hints := _decH #[
  "65J0128100330200100011000000064830131332733802063122311427228332231022101E6XdaY1080m40",
  "ZmW00//+/N0004000"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : armIsa.Hints := _decH #[
  "V50016J020J020P011I3L3L0I0L3I3I0I0L3I3I0I0L3I3I0J02081I3L3L0J08400000001000000047K9067",
  "531J4D11257K906753LP1J5T110HG636463656063656063656063656763656kyWXxmzukydkWWX/10eWWbWW",
  "WWWWWWWWemW80aWWYmWWWWWWWWYaeW40dkWWzukydkZtWYWx00dp//ul////////xpl/N0000000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : armIsa.Hints := _decH #[
  "G50011509030203100101010213030A084001E0011000000041HE0110025HE79465G651A5R112080070580",
  "91043E20B32U61610mWamWX00eXYgYW40mWWWm00//dzxhx/N000064520B900"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : armIsa.Hints := _decH #[
  "M5001230104170J0L0118033I0I3I0K08033I0I3I0K08300100011000000046C066H75AJLIJ1K6XR113060",
  "4802105332307B22709H66636065646360656kkWddWWmW10eWWaWWWWWX00aWWYWWaebW40dtWZxmWWW00Z/p",
  "//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : armIsa.Hints := _decH #[
  "M5001230104170L0J0118033I0I3I0K08033I0I3I0K08300100011000000046C066H75AILJJ1K6XR113060",
  "4802105332307B22709H66636065646360656kkWddWWmW10eWWaWWWWWX00aWWYWWaebW40dtWZxmWWW00Z/p",
  "//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : armIsa.Hints := _decH #[
  "O50012301041I0303330K06011J070C073J080L3707370J08300100011000000047C066HI5AN3P6OK1J7R1",
  "130604802105332307H22708G606B62646464656XvuXuWXumW10XWWWmWWWWWX00mWWeXWmWbW40+yWyeW+WW",
  "00l+l//dy+//r/N0001345200"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : armIsa.Hints := _decH #[
  "X940012001100133073702020P011I3L0L3L0I0L3I0I3I0I0L3I0I3I0I0L3I0I3I0K0208173I0I3I0K0850",
  "01J0011000000041BJ0110005BJ65F056K31K5R1126BJ65F056K3SP1K6XR1120605804102382063NK606B6",
  "4636065606360656063606560636065676360656ZpmWddXvukkZpmWWyyaW10YWWWqWWWWWWWWWWYeWXWX00X",
  "WWWgWWWWWWWWWWnaWWnW40XzuWZxm+ydtXzuWWkiWW00/y///X/////////+zt/+z/N0000345200"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : armIsa.Hints := _decH #[
  "Y96101012001300104041A0620010G00003T012F003B010S031C070000370C0E0E370D0E0E371E303K1001",
  "060806080C060F0C1820371701060801110400003B4K100102163K10010E08D00190011000000008458E8X",
  "09H6G567S7V08dU0099PAJ96G9H8E8X0457S7V169jU112F45RX1PAJ9X1X2X5T9I9H6G7S7V8E8X0VGSU2F6F",
  "t+Q222F45RX1PAJ9X1X2X5T9H6G7S7V8E8X0VGSUX860Fx+Q001H45RX1PAJ9X9FXGSX1X2XHX3X5T9H6G7V8X",
  "0VGX8X4SUXEB16HZtpQ110I45RX1PAJ9X9FXGSX1X2XHX3X5T9H6G7V8X0VGX8X4SUXI6XEB17IdtpQ11A1J90",
  "110015J96G45PA9H1F5J1109PAJ96G9H8E8X0457S7V2639jU2345J96G45PAZDF1B5J1116J96G45PAZDFZMB",
  "1E6XJ11D0E3173260B60K70980410530230LN2003D2353020J3822L042363E43313441223322216XE42K12",
  "B2V2013E22L0KXC606D67686068606860656369676L686E606J696XuWXvuWWWXuWWWWWWXxnuXuXuWWdWWkW",
  "WeWWWam00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWWbWWWfXamWeYXYWfWWWWeWeWaWmWXWYWY",
  "gWWmY90yWWu+WWWWyWWmWWWWzu+W+W+WWZmWcmWWWWWWW00X//b//r///jzo//lxyv/b////l/l/t+//z/x/xh",
  "/+/v50007B4520B9ACJMK00"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_shl : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_shl : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ushr : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ashr : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_mul : armIsa.Hints := _decH #[
  "YN5001300104163E011A3037100105081420013E02203S0101020L1I3I0I3I0I3I0I3J02081I3J08180002",
  "021I3L0L3L0I0L3I0I3I0I0L3I0I3I0I0L3I0I3I0J02081I3L0L3L0J082001370K1K011U3J370K10010B08",
  "1A08D001T0011000000057DT4G7FI6596U6X31B7ZL1108DT4G7FI6ME596U6X3158dL115AXGE7FI6XA54GX9",
  "VDT596U6X32BAA/B231AXGE7FI6XA54GX9VDT596X3XJA1BA/B111C4GX9VI6DTXOSXA57F59XJAXGE6U6X31J",
  "CZ/Q110CXGE7FXJAI6XA54GX9VDTXOS596U6X31JCZ+N112DXGE7FXJAI6XA5XSL4GX9VDTXOS596U6X31JDdz",
  "N113C4GX9VI66U6X3DT7FXJAXOSXGEXA5590CZ/Q000C4GX9VI6DTXOSXA57F59XJA6U6X3XGE1JCZ/Q112C4G",
  "X9VI6DTXOSXA57F59XJAXGE6U6X31JCZ/Q115D4GX9VI66X3DT7FXJAaSX0XOSaTHXGEXA5591BDd/Q1190A33",
  "80A70J8001093C20M3X5231302053aN23230230352230D2230P22J3X9S63696F656D616460646064606467",
  "646767636065606360656063606560636065676360656M636A696kyWXuWXvuWZpmyyddXvuWWWyWZnuykWWd",
  "WdWWWXxmdeWW10eWeWWWWWWXWWWgWWWWWWWWWWYaeWbWWWWWYfWWWWWmWWWWWWn00aWamWWYWYWmWWbWWWWWWW",
  "WWWfYaWYmWWWWXamWmeefWWWmYmW40dkWWuWW+yWXzulkZxm+yWmWkWXy+ldWWZmZWWWWzuZWWW00X//p/o///",
  "x/x+l//m//////////ixp/ul////ys/+/llb//+/w//N0004B4520B9ACJMK00"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_clz : armIsa.Hints := _decH #[
  "Y4400120010416020E17070C07093709090C09073709090C09073709090C09073K020810000C00073K081S",
  "3E01203F010U080B070K10010U0817070C070E3K100109080U087001A0011000000045BA654GG65T1K5J11",
  "05BA65G64G5T1K5J1116BA65G6IE4G5T1K6XB1138BA65YAEYAH4GG6Y6S5T29U8c3233ABA65YAH4GG6Y6S5T",
  "YDUYIFYMB19A/3114060580M109382023YG230BXH22B0QJ626264616264616264616264686264646866646",
  "067676269626ZmWWWWWyXuXuWWkWkWkWkWWmW10fWWWWmWXWWWWmWWqWWWWWWWWaWX00aoWWWemWoWaWeWWgWW",
  "WWWWWWYbW40XumWWWWkWuWyeWdYdYdYdYWWW00l/mh/x/c/+h/t/dz/X/l/l/l/lxr/N0001B4520B9ACJMK00"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_into : armIsa.Hints := _decH #[
  "D70014A011037003K1001003508400100010000000000000004799HA8B465F7G6E157ZL1120C00L0C60970",
  "B80A1043X020834M6468646yXvuYWW10eWWWWWen00aWmWWeWW40kWyyWWW00Z/p+///l//N000084520B9AC0", "0"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_slice : armIsa.Hints := _decH #[
  "460016I01200100011000000060204338307311326338A23533234302013222340XWWYY1080aWW4000//t/",
  "/N00061400"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : armIsa.Hints := _decH #[
  "L60014A0139390E30200110010040011J011J0105083001000110000000468B46GA7S6T5U2F56XP2360A0C",
  "60K70M80J1043X120B302093320L382093720A34N646D6G6XuWZpmYWW10YWWWWWWWWWen00XaemXYWWWeWW4",
  "0yWXvuWWW00l/ytk/zx///l//N0000B4520B9ACJMK00"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_udiv_umod : armIsa.Hints := _decH #[
  "Z260014001042K011K01130113011602091P3P3P0N3P3P0N3P3P0N3P3L02081P3P3L081I010T630907011L",
  "0L3L011P3N0N3N0P0N3P0P3P0P0N3P0P3P0P0N3P0P3P0L02081P3N0N3N0L081L01111L3N3N0P011S080102",
  "1P3P0P3P0P3P0P3L02081P3L08F0010001100000009E4FEUQ5TX1NA7G6X3X165B5HFSJX5KE8X40ElxU000E",
  "4FEU7G6X3KEX16NAQ55B5HFSJX58X4TX11LEl+U111F4FEU7G6X3KEX16NAX39Q55B5HFSJX58X4TX11LF/+U1",
  "14DFX24FJX5EUYMX65HNA7GQ5KEX16Z198X40Dc/T000L4FEUYPTQ5TX1NA7G6X3X16Z19Z27Z2VZ03Z0X05B5",
  "HFX2JX5YMX68X4KE1SLX/mtU111J4FEUYPTZ19Z2VZ0X0X16Q55HFX2JX5YMX6NA7G8X4Z4SKETX16X30Jl/yE",
  "000K4FEUYPTQ5TX1NA7G6X3X16Z19Z2VZ0X05B5HFX2JX5YMX68X4Z4SKE1LK/ytU112K4FEUYPTQ5TX1NA7G6",
  "X3X16Z19Z2VZ0X05B5HFX2JX5YMX68X4Z4SKE1LK/ytU116K4FEUYPTQ5TX1NA7G6X3X16Z19Z2VZ0X05HFX2J",
  "X5YMX6KE8X4Z4Sb8B0K/ytU000KZ19Z2VZ0X0X16Q55HYPTFX24FJX5EUYMX6NA7G8X4Z4SKEb8BTX16X31PK/",
  "/tH1148FS4FJX5EUYMX6Q5KE7G08dT0009FS4FJX5EUYMX6Q5KE7GX161L9dT111AFS4FJX5EUYMX6Q5KE7GX1",
  "6Z191LAtT11J083010970C10A334338346820J3020K352373020B3320233205392353Y82383B4318321023",
  "6K0236KYN20C3V22C022264322K6022K6XK22K6XLX9616464606464606464606464676464686765606D636",
  "065606360656063606560636065676360656G636C6C6460646064606467646yWZnuykWWWWdkWWWXvuWZpmy",
  "yddXvuWZmW/mWddWWyykkddZpmYWWWWWW10eWbWWWWWWWmaWWWeXWWWgWWWWWWWWWWYmWWWWYWWXeWWWWWWWWW",
  "WWWWWWn00aWYmWWWWYmeYWWYXWmWWbWWWWWWWWWWeWWeWYXWWWqWWWWWWWWWenYabWW40kWXy+ldWWWWZsWWWW",
  "+yWXzulkZxm+yWXyWjmWZpmWkkddZpnvuWWWWWWW00l/////p/ul////w/dv//xz+l//m//////////l//l/xy",
  "//+Z/////////kzxtr//N0009B4520B9ACJMK00"]
@[expose] def ext_bv_blast_udiv_umod : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_udiv : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_udiv : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_blast_umod : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_blast_add_into : armIsa.Hints := _decH #[
  "L60014A01293E093G19011J010J35091701130110014001000100000000000000046468BGA7H6T5U2S56XQ",
  "236080C60M80J104332307S20A362270B20A3720K34M646C646kWXvuYWW10eWWWWWWen00YaeWWemWWeWW40",
  "dWWyyWWW00X//xtlz/k///l//N0001B4520B9ACJMK00"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_cpop_layer : armIsa.Hints := _decH #[
  "XP5G0A070F0F06100102020716260B0U0T0S0501200303030I0K0K00081L30300L003L3L0L003L3L0L003L",
  "3L0I0208103L3L0I080000001E0I08700100010000000000000005B498AQBAATSST9GRUDFP6U52IEBXW222",
  "1C498AQBAATSST9GRUDFP6U5X1E0CZW2001E498AQBAATSST9GRUDFX1EP6X53X8KU51IEkm2112E498AQBAAT",
  "SST9GRUDFX1EP6X53X8KU51IEkm21110A0260970J80C1003M36Q6662616763656063656063656063656763",
  "6565656kyWXxmzukydkWWWWWmWWY00YWWeWWbWWWWWWWWWbWWWWYYWW00XWWaWWYmWWWWWWWWWeWYWWWbe00cW",
  "dkWWzukydkZtWXsWWWWWW80d/yl/p//ul/////////d/xl//rlV0000B4520B9ACJMK00"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224)]

@[expose] def hint_bv_blast_cpop : armIsa.Hints := _decH #[
  "YF40013001041604050A0F0F0F02021A10010F130107000A0P0N011I0I30300J08103L0L3L0L3L0L3K0208",
  "0J08103K080J084G0G0G0G0212103J3J0J003J3J0J003J3J0J003J3J0K0218103J3J0K0860B00190011000",
  "00009ASBX0F654EBUC9QTH6X5AX370AhN000DX7NX6PSBX0F65X37H65GX5A4EBUC9QT1JDdiS111FX7NX6PSB",
  "X0F65X37H65GX9JXBIX5A4EBUC9QT1KFzyS113FX7NX6PSBX0F65X37H65GX9JXBIX5A4EBUC9QT1KFzyS1166",
  "C94EQT65H6X5A1F6XD1107654EBUC9QTH6X5A3BFG7YT3736C94EQT65H6Z1F1K6XD1116C94EQT65H6Z1F1K6",
  "XD1107C94EQT65H6Z1FX5A1K7ZD116060580910B3820J302003I20M3120C3420A3X2L6I606763666964606",
  "460646064646664626D6A63656063656063656063656963656dyWWWkyWWkydkZtXxmWWWWWkWWZnuykWWZtW",
  "WWWWWXWW10eWWaeWWWWWWWWWYWeXaWXXWWWWWXaWWWWWWWWWWX00aWWYaWWWWWWWWWnWWWoWWomWWWWWYWWWma",
  "aYmagW40ZiWWWdkWWdkZtXxmzuWkWWWdWWXy+ldWWXxeWWWWcWWW00Z/////p//xp////////+z//+X/+Wl///",
  "//v//+/ttw/nh/N0000A4520B9ACJM00"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : armIsa.Hints := _decH #[
  "aL3000001303030F0E05051010031003100525040404040404040404040404070903030333230127090303",
  "033337230127090303033337230127090303031703030303332K2301532301533723015337230153372301",
  "53372301270303030333230140011F00000009090901340003030323370707090843011317370102061L3P",
  "0P0L0P3L0L0L0P3L0L0L0P3L0L0I02081L3P0P0I0890010001000000000000000N3cAGV55E0350007cLH46",
  "cAGV55ENAcFF2097XK2318cLH46cAGV55ENAcO9cFF108ZK1133dC0V55E0350006dC0V55ENAdH3dN71I6XD1",
  "127dC0V55ENAdH3dN7dQ61I7ZD11N040B1043E20932202322003X2230302083H23030207352230F2303020",
  "7352230F230302023022304206342230Z523030208312230B2093E230072280X9760626462626V606H606L",
  "606L6064606ZA606P606B626361616S6163626063626063626063626763626cWdWWdWyZmkWXwnXmWyWYWWn",
  "XncWZYkyifxnndkcazuupnncuWWcazmWupsWZYiWWWWWWmWaWH0eWXeWWWWWWYeWWWYWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00aWWqWWWWWWXaWaWXWWWaaWaWaWWWeWWXWWWaWWWmWWYWWaW",
  "WWWWmWWWYWWWWeWWgrgrgWWWW00YWhmWhnkbutWWuWWmZkcYXqWWmYiXWciaWvmmZcYWiueXmmYfmuYWipWeXo",
  "iXWauWWWWWWWXc40l/p/+Z//////yt/t/y///tt/t/t///l//z///t//+///x//t////+////x////l//WWWWZ",
  "////V000174520B9A00"]
@[expose] def ext_bv_eval_ops_core : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_eval_ops_shift_mul : armIsa.Hints := _decH #[
  "YI3000001303030F090505101003100310052504040404040404040404333723012703030303432K230127",
  "03030303432K23012703030303432K2301270A030303332301532301532301532301532301532301300100",
  "01000000000000000F04001043E20B32209322023XG23030206352230F23030206352230F2303020635223",
  "0F230302083E760626462626XD606L606L606L606upnndZYkcayifuupWXncyWcaxmWupkWZYkyWWWWmWaWH0",
  "00YWWaWWeWWmWXWWYWWWaWWWWmWWWYWWWWeWWrgrgWWWW00eXmmZXWcYWiaWueXcWmYiuYWfpWeXciXWciWWWW",
  "WWXc40X/x//t//l/+//z//x///t///+////x////l/+WWWZ////V000174520B9A00"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 224),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : armIsa.Hints := _decH #[
  "X0300000130303030A05051010031003100525040404332301533723015337230130010001000000000000",
  "000704021043E20032230322313E4280231D4270211H42702116760626462626uptZYkyifuWmWaWH0YWWWW",
  "W00YWWWeWWXWXgWWWW00eXpXWciaWuWWWXc40X/x///l//z/yZ////V00024452000"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 416),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_eval_node : armIsa.Hints := _decH #[
  "XP30000013030303050G0G1010031003100G2J040404040404040C0404040404040404D3373K2301533723",
  "01533723015337230153372301703930010001000000000000000G04051043E202322003220B3Y42306622",
  "60A230662260A230662260A230662260A23066226082306022607760626462626b06cZyifxnndkcazuuptZ",
  "YkzuWWWWWWWWWWmWaWH0aWWWW00XWWWaWWWmWWYWWWeWWWWWWYrgrgrgWWWW00YXqaWvmmZcYWiueXpXWciuWW",
  "WWWWWWWWWWXc40l///z///t//+///x///l//////uWWWWWZ////V000164520B900"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_eval_program : armIsa.Hints := _decH #[
  "52A0112260840010001000000000000000226A451621111020531F610aeY80YWe4000dv/lN0000345200"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 544)]

@[expose] def hint_bv_init_workspace : armIsa.Hints := _decH #[
  "XQ4C540U0U0E070707090303030T0T0D0N0C0F020F0U0D0S0P021B0L020C130S0C0T0S030A0K0K020K2G17",
  "9K210F0B0B120A2923031A09080F0B0B700100010000000000000005E9E7546GUX0FCVBHA9K75G6AQTSNX3",
  "S1BEd9100G9E7546GUX0FCVBHA9K75G6AQTSNX3SX4P2Y0XWWWWW0R1BGd9104646XFTXGSGUXBBX0F0680009",
  "46XFTXGSGUXBBX0F9E75XPG2A99Y823808057028091043220B3020030230302313020J3Y94230211I2023N",
  "9636062606060626O626060606068626I6768666160656cWWWqrgrfbWWWWWWWWWWW00XWWYWWWWWWWWWWWoW",
  "WWWWWW00mWXWYWWWWWWWWmfWnWoWWa10mWoWWmWWWWWWXWeWmWmWtkm00Z//+l/z/x//////t+lj+zsf//tT00",
  "02B4520B9ACJMK00"]
@[expose] def ext_bv_init_workspace : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_bv_read_u32, hint_bv_count_atoms,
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
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_eval_node", [i64, i32], [.bool]), 544),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 416),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 320),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 384),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), 256),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 224),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_dimacs_write", [i64, i32], [.bool]), 192),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_dec", [i64, i32], [i64]), 32),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_coi_mark", [i64, i32], []), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0),
   (("bv_hash_pair", [i32, i32], [i32]), 0),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_read_u32", [i64, i64], [i32]), 0)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
