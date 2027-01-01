module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X23))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X5)))]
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
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X27)))), (.slot 7 .w64),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 6 .w64),
  (.slot 4 .w64), (.slot 8 .w64)]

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
  "YC3I041J04020L1K077K02083K0803083O1P0Q0810230127030307070K110K0L0C0C373M030307070N0N0M",
  "0M0N040M0404040307030N081817030N0828282307070M0307082853070M08282828F0000000247I40AJ53",
  "0490004AJ7I53401K461115AJ7I53DL401K5E11337IAJ400310016AJ7IX7PX5OX8Q2Y01R106Q1117XB0AJ7",
  "IX7PX5OX8Q2Y01R07XL0019XB0AJ7IX7PX5OX8QXM7XK32Y01R09dL0007XB0AJ7IX7PX5OX8Q2Y01R337M7XL",
  "3778XB0AJ7IX7PX5OX8QXRL2Y01R08ZL0029XB0AJ7IX7PX5OX8QYUNYT32Y01R09dL0018XB0AJ7IX7PX5OX8",
  "QYUN2Y01R08ZL0028XB0AJ7IX7PX5OX8QZD72Y01R08ZL0029XB0AJ7IX7PX5OX8QZPMZO72Y01R09dL0018XB",
  "0AJ7IX7PX5OX8QZPM2Y01R08ZL000AB626F6A6G6469636K636XmiZWZWuWWiZWuWmeWWWWZtWWeZXmYpWWuWg",
  "rgWWH0maXWeWeYWWXWeYWaYWWWWWWfXWWeWWWeeWqWWWWm00eYWmaWaXWWWmaXWYXWbaWWWammWaWmWaaWgWWW",
  "Wg40maXWXWeWWaXWeWWWWWWrfYWWffWWWXWWeWWWWeW00/lx+/t/tz//+/tz/xzWaZ///o+//t+//tp/X////h",
  "N0000000"]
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
  "bK241F1G0D1S041A0T0T0210090863012E09090E0E0311030B0C0C3U3J0B0B0U0U07070J0J07040J040404",
  "0B0I0U0K0J0K0K0K0J430C0U010T0T07070C0T080T0202001U1000031U0U0U0B091B0E1B0B0U3B0B0K090J",
  "0E0C0U080U080T02020U232B2B2B0B65084B1B00030F030210080308001843012E09090E0E0311030U0C0C",
  "3B3T03030B0B0U0U0T0T0U040T04040403070T030U030B0B0T4B0U01791E290E07GB0U791E590E0U0603H5",
  "0840A3031508030C05I00100010000000000000001146010003846M9GAAGDSDV558F3TEX08cA330846GAAG",
  "DSDVMX18F5X24T0X058d44B19GAAGDSDVMX18F465X2R53T0B9jI331E46GAAGDSDVMX18F5X2R5QX0P0X6EX4",
  "9OT4IBKJEll44F7146010002146010003146010003446b1X3bBX45510481009GAAGDSDV4Hb1X3bBX45X28F",
  "2509i2211AGAAGDSDV4Hb1X3bBX45X28FbE510Ay2101DGAAGDSDV4Hb1X3bBX45X28FbE5bF0bQEbO947T3KD",
  "cy24F0DGAAGDSDV4Hb1X3bBX45X28FbE5bQEbO9bF00DZy2000AGAAGDV4Hb1X3bBX45X28FbE5bF03TBSAk23",
  "7814601000P04051043H237J4233306315320333YI2343020C3322130233122233X622130233112213K633",
  "C2512020233C120C32223362353322852236334304315YK6328331347X42331F22J73424025144215236XF",
  "F63606D636K636P6561686161606061606060626260606B61616A62626262606A6561606266626E636K636",
  "Z36X764626rXeWegmrbeamWWWWWWWWWWWWWWWWWWWWWZtWWeZXmWYWWWgmfamWWWgmWWWWWWWWWWWWWdkWWmcZ",
  "WWaeK0mWWWWWWWWWWWWWWWWWWWWWWfXWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWoYWWmWWWW00fWWWWWWWWe",
  "WWWWWWWWWWWWWXWWWbaWWWammWaXYemWaWWWWXeWWWWWWWWqWaWWWgeWWWfXWWeYYXY10aWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWrfpWWffWWXWamWWWvamWXgWWuXpWWYmWWWWXgpcWWooWWWmW00////b////////d//////////",
  "///z//WaZ///o+//tzvk//p////zgt//////+rlq/+Wed///bz//lxvzxT0008B4520B9ACKLJ00"]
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
  "ee40ZhWZXWWWWW00/v//y/pxz/llN00014452000"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : armIsa.Hints := _decH #[
  "XV6001290A0302031001100102071J33330J033J3J0J033J3J0J033J3J0I02081337370I080A0102071335",
  "350503353505033535050335350I02081337370I088001L0011000000055JL69N0568A05R0006698AJLN07",
  "5561I6XN1127698AJLN075Q7561I7ZN1131JL0110005JL69N056YIA1I5R1126JL69N056YIAYL71I6XR1120",
  "A0260570080410B3I20F3X2E6F616365606365606365606365676365646661636560636560636560636567",
  "63656XxmWdkZtXxmzuWWXxmWdkZtXxmzuWaWWW10XWWWqWWWWWWWWWfXWWWqWWWWWWWWWfWWWn00mWWgWWWWWW",
  "WWWammWWgWWWWWWWWWanXWW40vmWZcXpWvmiuWWWvmWZcXpWvmiuWWWeW00X/+l//X/////////o+l//X/////",
  "////ozy//N000054520B00"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : armIsa.Hints := _decH #[
  "D40012001150160121E303016083001A0011000000044BA69F55G164B11206008091043820233U63666dkW",
  "dyaW10eWWWWXWX00aWWYWWnW40ZcWZiWW00X/p//x/+z/N000064520B900"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : armIsa.Hints := _decH #[
  "K510101200130011A0B0U011033003740010035085001F00110000000054679856G5E05U007846OUNBMA6G",
  "5EIF79158dG111946OUNBMA6G5EIF79Q5179lG1150A0560070980B1043O20A3N208312083120834X4646F6",
  "46XuWWyyWeWWam00mWWWWWWWYaWaI0eXWWWWaYWWmY90uWWiiWWWWWW00d/dz////rx/+/v5000094520B9ACK",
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
  "L5001300119012K3G0K3F1K011K010K3K08130115084001T0011000000046467AH9DT6U5B2E56XQ2337467",
  "AH9DT6U5BK51E7ZQ113080270K80C1043C20L3X420B35M646C64696kWXvuYWW10aWWWWWWWWWn00YYYWemWW",
  "emW40XcWWuuWWW00Z/vxv/k///k//N0000A4520B9ACKL00"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_eq : armIsa.Hints := _decH #[
  "E50013A01203300371701100105083001900110000000357E46EA6F5G2955P232080B70A8091043X020033",
  "I646C6ZpmaW10eWWWWWn00anWWWmW40XnmWW00Z/oz//+//N000074520B9A00"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_ult : armIsa.Hints := _decH #[
  "H50013A01404313010230301333100105083001000110000000357946EA5G6F2E55P232080070A8091043X",
  "G20B33X565686ZnuWXvuaW10mWWWWWWWWn00fWWWYmWWmW40XmuWWuuWW00d/b///w//+//N000074520B9A00"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_get_lsb_d : armIsa.Hints := _decH #[
  "65J0128100330200100011000000064830131332733802063122311427228332231022101E6XdaY1080m40",
  "ZWW00//+/N0004000"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : armIsa.Hints := _decH #[
  "V50016J020J020P011I3L3L0I0L3I3I0I0L3I3I0I0L3I3I0J02081I3L3L0J08400000001000000047K9067",
  "531J4D11257K906753LP1J5T110HG636463656063656063656063656763656kyWXxmzukydkWWX/10eWWbWW",
  "WWWWWWWWemW80aWWYmWWWWWWWWYaeW40ciWWvmiuciZcWYWx00dp//ul////////xpl/N0000000"]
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
  "4802105332307B22709H66636065646360656kkWddWWmW10eWWaWWWWWX00aWWYWWaebW40csWZhWWWW00Z/p",
  "//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : armIsa.Hints := _decH #[
  "M5001230104170L0J0118033I0I3I0K08033I0I3I0K08300100011000000046C066H75AILJJ1K6XR113060",
  "4802105332307B22709H66636065646360656kkWddWWmW10eWWaWWWWWX00aWWYWWaebW40csWZhWWWW00Z/p",
  "//v//tlr/N0001345200"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : armIsa.Hints := _decH #[
  "O50012301041I0303330K06011J070C073J080L3707370J08300100011000000047C066HI5AN3P6OK1J7R1",
  "130604802105332307H22708G606B62646464656XvuXuWXumW10XWWWmWWWWWX00mWWeXWmWbW40wuWueWwWW",
  "00l+l//dy+//r/N0001345200"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : armIsa.Hints := _decH #[
  "X940012001100133073702020P011I3L0L3L0I0L3I0I3I0I0L3I0I3I0I0L3I0I3I0K0208173I0I3I0K0850",
  "01J0011000000041BJ0110005BJ65F056K31K5R1126BJ65F056K3SP1K6XR1120605804102382063NK606B6",
  "4636065606360656063606560636065676360656ZpmWddXvukkZpmWWyyaW10YWWWqWWWWWWWWWWYeWXWX00X",
  "WWWgWWWWWWWWWWnaWWnW40XrmWZhWwucsXrmWWiiWW00/y///X/////////+zt/+z/N0000345200"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : armIsa.Hints := _decH #[
  "Y96101012001300104041A0620010G00003T012F003B010S031C070000370C0E0E370D0E0E371E303K1001",
  "060806080C060F0C1820371701060801110400003B4K100102163K10010E08D00190011000000008458E8X",
  "19H6G567S7X208dU0099PAJ96G9H8E8X1457S7X2169jU112F45RX3PAJ9X1X4X5T9I9H6G7S7X28E8X1VGSU2",
  "F6Ft+Q222F45RX3PAJ9X1X4X5T9H6G7S7X28E8X1VGSUX860Fx+Q001H45RX3PAJ9X9FXGSX1X4XHX0X5T9H6G",
  "7X28X1VGX8X5SUXEB16HZtpQ110I45RX3PAJ9X9FXGSX1X4XHX0X5T9H6G7X28X1VGX8X5SUXI6XEB17IdtpQ1",
  "1A1J90110015J96G45PA9H1F5J1109PAJ96G9H8E8X1457S7X22639jU2345J96G45PAZDF1B5J1116J96G45P",
  "AZDFZMB1E6XJ11D0E3173260B60J70980410530230MN2003D2353020K3822M042363E43313441223322216",
  "XE42J12B2V2013E22M0KXC606D67686068606860656369676L686E606J696XuWXvuWWWXuWWWWWWXxnuXuXu",
  "WWdWWkWWeWWWam00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWWbWWWfXamWeYXYWfWWWWeWeWaW",
  "mWXWYWYgWWmY90uWWuwWWWWuWWmWWWWvmwWwWwWWZWWcmWWWWWWW00X//b//r///jzo//lxyv/b////l/l/t+/",
  "/z/x/xh/+/v50007B4520B9ACKLJ00"]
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
  "1A08D001T0011000000057DT4G7FI6596U6X01B7ZL1108DT4G7FI6ME596U6X0158dL115AXGE7FI6XA54GX9",
  "X2DT596U6X02BAA/B231AXGE7FI6XA54GX9X2DT596X0XJA1BA/B111C4GX9X2I6DTXOSXA57F59XJAXGE6U6X",
  "01JCZ/Q110CXGE7FXJAI6XA54GX9X2DTXOS596U6X01JCZ+N112DXGE7FXJAI6XA5XSL4GX9X2DTXOS596U6X0",
  "1JDdzN113C4GX9X2I66U6X0DT7FXJAXOSXGEXA5590CZ/Q000C4GX9X2I6DTXOSXA57F59XJA6U6X0XGE1JCZ/",
  "Q112C4GX9X2I6DTXOSXA57F59XJAXGE6U6X01JCZ/Q115D4GX9X2I66X0DT7FXJAaSX1XOSaTHXGEXA5591BDd",
  "/Q1190A3380A70K8001093C20L3X5231302053aN23230230352230D2230P22K3X9S63696F656D616460646",
  "064606467646767636065606360656063606560636065676360656M636A696kyWXuWXvuWZpmyyddXvuWWWy",
  "WZnuykWWdWdWWWXxmdeWW10eWeWWWWWWXWWWgWWWWWWWWWWYaeWbWWWWWYfWWWWWmWWWWWWn00aWamWWYWYWmW",
  "WbWWWWWWWWWWfYaWYmWWWWXamWmeefWWWmYmW40ciWWuWWwuWXrmjiZhWwuWmWiWXqwjcWWZWZWWWWvmZWWW00",
  "X//p/o///x/x+l//m//////////ixp/ul////ys/+/llb//+/w//N0004B4520B9ACKLJ00"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_clz : armIsa.Hints := _decH #[
  "Y0400120010416020019090C090E390E0E0C0E09390E0E0C0E09390E0E0C0E093K020810000C00073K081S",
  "3301203F010B070K100117070C070E3K100109081U088001A00110000000454GG6BA5T651K5S1105BA65G6",
  "4G5T1K5J1116BA65G6I04G5T1K6XB1137YAH4GG6BAY6S5T6529U7ZO2318YAH4GG6BAY6S5T65YDU198dO111",
  "AYAH4GG6BAY6S5T65YDUYIFYKB19A/O114060580L109382023YG2301G2230OJ62626461626461626461626",
  "4686264646867606B6269656kWWWWyXuXuWWkWkWkWkWWmW10eaWWWWWaWWWmWWqWWWWWWWWaWX00aYeWWXWYW",
  "aWeWWgWWWWWWWWYbW40cYWWWiWuWueWcYcYcYcYWWW00Z/pvl/lz/x/t/dz/X/l/l/l/lxr/N0001B4520B9AC",
  "KLJ00"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_into : armIsa.Hints := _decH #[
  "D70014A011037003K1001003508400100010000000000000004799HA8B465F7G6E157ZL1120C00M0C60970",
  "B80A1043X020834M6468646yXvuYWW10eWWWWWen00aWmWWeWW40iWuuWWW00Z/p+///l//N000084520B9AC0", "0"]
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
  "60J70L80K1043X120B302093320M382093720A34N646D6G6XuWZpmYWW10YWWWWWWWWWen00XaemXYWWWeWW4",
  "0uWXnmWWW00l/ytk/zx///l//N0000B4520B9ACKLJ00"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_udiv_umod : armIsa.Hints := _decH #[
  "Z260014001042K011K01130113011602091P3P3P0N3P3P0N3P3P0N3P3L02081P3P3L081I010T630907011L",
  "0L3L011P3N0N3N0P0N3P0P3P0P0N3P0P3P0P0N3P0P3P0L02081P3N0N3N0L081L01111L3N3N0P011S080102",
  "1P3P0P3P0P3P0P3L02081P3L08F0010001100000009E4FEUQ5TX3NA7G6X0X165B5HFSJVKE8X50ElxU000E4",
  "FEU7G6X0KEX16NAQ55B5HFSJV8X5TX31LEl+U111F4FEU7G6X0KEX16NAX39Q55B5HFSJV8X5TX31LF/+U114D",
  "FX44FJVEUYMX65HNA7GQ5KEX16Z198X50Dc/T000L4FEUYPTQ5TX3NA7G6X0X16Z19Z27Z2X2Z03Z0X15B5HFX",
  "4JVYMX68X5KE1SLX/mtU111J4FEUYPTZ19Z2X2Z0X1X16Q55HFX4JVYMX6NA7G8X5Z4SKETX36X00Jl/yE000K",
  "4FEUYPTQ5TX3NA7G6X0X16Z19Z2X2Z0X15B5HFX4JVYMX68X5Z4SKE1LK/ytU112K4FEUYPTQ5TX3NA7G6X0X1",
  "6Z19Z2X2Z0X15B5HFX4JVYMX68X5Z4SKE1LK/ytU116K4FEUYPTQ5TX3NA7G6X0X16Z19Z2X2Z0X15HFX4JVYM",
  "X6KE8X5Z4Sb8B0K/ytU000KZ19Z2X2Z0X1X16Q55HYPTFX44FJVEUYMX6NA7G8X5Z4SKEb8BTX36X01PK//tH1",
  "148FS4FJVEUYMX6Q5KE7G08dT0009FS4FJVEUYMX6Q5KE7GX161L9dT111AFS4FJVEUYMX6Q5KE7GX16Z191LA",
  "tT11J083010970C10A334338346820K3020J352373020B3320233205392353Y82383B43183210236J0236J",
  "YN20C3V22C022264322J6022J6XK22J6XLX9616464606464606464606464676464686765606D6360656063",
  "60656063606560636065676360656G636C6C6460646064606467646yWZnuykWWWWdkWWWXvuWZpmyyddXvuW",
  "ZmW/mWddWWyykkddZpmYWWWWWW10eWbWWWWWWWmaWWWeXWWWgWWWWWWWWWWYmWWWWYWWXeWWWWWWWWWWWWWWWn",
  "00aWYmWWWWYmeYWWYXWmWWbWWWWWWWWWWeWWeWYXWWWqWWWWWWWWWenYabWW40iWXqwjcWWWWZcWWWWwuWXrmj",
  "iZhWwuWXqWjmWZZWWiiccZZXnmWWWWWWW00l/////p/ul////w/dv//xz+l//m//////////l//l/xy//+Z///",
  "//////kzxtr//N0009B4520B9ACKLJ00"]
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
  "N600149012G3G0F3F10011J010J300817011301100115085001000100000000000000046468AG97S6T5U2E",
  "56XQ2337468AG97S6T5UJ51E7ZQ1140A0260J70L80K1043X020C3G20B3720B35M646C646J6kWXvuYWW10aW",
  "WWWWWWWWWen00YWnYYWemWWeWW40XcWWuuWWW00Z/v+zxv/k///l//N0000B4520B9ACKLJ00"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_cpop_layer : armIsa.Hints := _decH #[
  "XP5G0A070F0F06100102020716260B0U0T0S0501200303030I0K0K00081L30300L003L3L0L003L3L0L003L",
  "3L0I0208103L3L0I080000001E0I08700100010000000000000005B498AQBAATSST9GRUDFP6U52IEBXW222",
  "1C498AQBAATSST9GRUDFP6U5X1E0CZW2001E498AQBAATSST9GRUDFX1EP6X53X8KU51IEkm2112E498AQBAAT",
  "SST9GRUDFX1EP6X53X8KU51IEkm21110A0260970K80C1003M36Q6662616763656063656063656063656763",
  "6565656kyWXxmzukydkWWWWWmWWY00YWWeWWbWWWWWWWWWbWWWWYYWW00XWWaWWYmWWWWWWWWWeWYWWWbe00cW",
  "ciWWvmiuciZcWXsWWWWWW80d/yl/p//ul/////////d/xl//rlV0000B4520B9ACKLJ00"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208)]

@[expose] def hint_bv_blast_cpop : armIsa.Hints := _decH #[
  "YB4001300104160409050F0F0F02021510010F13010J00050P0N011I0I3030103L0L3L0L3L0L3K0208103K",
  "0807084G0G0G0G0212103I3I0I003I3I0I003I3I0I003I3I0K0218103I3I0K0860C001A001100000009ASB",
  "X0F694EBUCAQTH6X55X3J0AhN000DX7NX6PX3JH65GSB69X0FX554EBUCAQT17DdlG111EX7NX6PX3JH65GSB6",
  "9X0FX554EBUCAQTX970EllG000FX7NX6PX3JH65GSB69X0FX97XBIX554EBUCAQT1KFz/G112FX7NX6PX3JH65",
  "GSB69X0FX97XBIX554EBUCAQT1KFz/G1156CA4EQT69H6X551F6XD1107694EBUCAQTH6X553BFG7YT3736CA4",
  "EQT69H6YTF1K6XD1116CA4EQT69H6YTF1K6XD1107CA4EQT69H6YTFX551K7ZD116060080910B3820K302023",
  "I20L3120C3420A3X0L6I6067636C646064606460646764646C6A63656063656063656063656963656X/WWW",
  "ZtWWZtXxmzukyWWWWWXuWdZnuyWZtWWWWWWXWW10YWWXYWWWWWWWWWWmYWmmWgWWWWWYmWWWWWWWWWX00XWWWn",
  "WWWWWWWWWaeWWeeWbWWWWWWWWWmaaYmagW40xWWWXpWWXpWvmiuciWZmWWWuWZfqwiWXpeWWWWcWWW00/////y",
  "//+y/////////tl//dd/m////////+/ttw/nh/N0000A4520B9ACKL00"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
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
  "WWWWmWWWYWWWWeWWgrgrgWWWW00YWhWWhXibmsWWuWWmZicYXqWWmYiXWciaWvmmZcYWiueXmmYfmuYWipWeXo",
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
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 400),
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
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 464),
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
  [(("bv_eval_node", [i64, i32], [.bool]), 528)]

@[expose] def hint_bv_init_workspace : armIsa.Hints := _decH #[
  "XQ4C540U0U0E070707090303030T0T0D0N0C0F020F0U0D0S0P021B0L020C130S0C0T0S030A0K0K020K2G17",
  "9K210F0B0B120A2923031A09080F0B0B700100010000000000000005E9E7546GUX0FCX2BHA9K75G6AQTSNX",
  "3S1BEd9100G9E7546GUX0FCX2BHA9K75G6AQTSNX3SX4P2Y0XWWWWW0R1BGd9104646XFTXGSGUXBBX0F06800",
  "0946XFTXGSGUXBBX0F9E75XPG2A99Y823808057028091043220B3020030230302313020K3Y94230211I202",
  "3N9636062606060626O626060606068626I6768666160656cWWWqrgrfbWWWWWWWWWWW00XWWYWWWWWWWWWWW",
  "oWWWWWWW00mWXWYWWWWWWWWmfWnWoWWa10mWoWWmWWWWWWXWeWmWmWtkm00Z//+l/z/x//////t+lj+zsf//tT",
  "0002B4520B9ACKLJ00"]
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
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_eval_node", [i64, i32], [.bool]), 528),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 400),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208),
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
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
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
