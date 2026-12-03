module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X11))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X28)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X23)))), (.slot 0 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.slot 2 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 5 .w64), (.slot 1 .w64), (.slot 6 .w64), (.slot 7 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_read_u32 : armIsa.Hints := _decH #[
  "G2000010112021303100002010301000001040010120XaG00000beW10///V00000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : armIsa.Hints := _decH #[
  "H2410050106070528010110050209070809200170010325A4B2782122104032041000eWWWW20afWYf10aZW",
  "a00X/pb/xbT000045643"]
@[expose] def ext_bv_count_atoms : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate_node : armIsa.Hints := _decH #[
  "aV57070711111117150606060C0C06060C040C0606060C0D0D0D0A0A0A11010117070710020502000D0D0A",
  "0A0A1101011005000D0A0A0A150C0D0A0A0A1C0D0D0A0A070B0B0B172B10020602000D0D0A0A0701010B17",
  "20020602000D0A0A07171C00010001061D0D0A0A070B0B0B172B1C0C07000700061D0A0A07171006000D0D",
  "0A0A070B0B0B172B1C0C06061D0101011C000000040A010C01090D0A0A0A16400100010R01000104010001",
  "060100010YA02051283273483503120204122301020312233102061H2210B2272122135222114041213122",
  "11120311222112021822721221332221140612131221112021522723222162272322214227212213322214",
  "20311206112301020210220072272122133222122211120311206102021122205227232221120415222312",
  "22062272122133222142031120611231132221522107227232221120411202102200322721221332221420",
  "3112061123113222122220942722133221142210622848220552220000YWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWaWW00efXWWeYfaWWgWWeYWoWWbWmaWmWWWqWWWWqWeWaWWYmWWWYrgrgrgqW00ZW",
  "aWiXWWWWWfWWXWXeWWamWgWYWWWoWWWWoWXWWmWaeWWYaeWWWWWWWW10k/lbz+/lvjt//Zt/lu+x//n+/t+/l/",
  "+dz//+c/hltt/u/t//uaWbWWWd/V000645643"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : armIsa.Hints := _decH #[
  "R260C1400092404460D0B0A0A0E0A0F010101041615280901010115300150010A347QAJG030000647QAJGH",
  "FGBIE186011J04052061A20415204102091020A1F2301416152210510101010101010101010G0XYWmWWWWW",
  "W00mYYeWbWqf50eWWWcrmWWa00d+hwxl/n+tbL0001656439A"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : armIsa.Hints := _decH #[
  "B2000010100010000010000000000000f50Z/V00000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : armIsa.Hints := _decH #[
  "FBH2I0I0405000510007100051931094000000012JI7311201002JI7311201002JI7311201000cWWrgqWWW",
  "ggL0YWemWWWWaeWW00XWaeWWWXYaWW00YWaWWWmmXWW00y/td///yxp//V00000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : armIsa.Hints := _decH #[
  "XE4004060606060600060900011J1I05020D020D00010K0K1H1L1M1N50060C093306000102020C1J011005",
  "15052030400100011A64ONIX2HX0KX4LLJ126X211084ONIX2HX0KX4LLJX8NX6M2218d2231A4ONIX2HX0KX4",
  "LLJX8NX6MX92XA10A/2004020B1X9E36B30731C34D35E32F33G040H12G30C2B62702C12D42E52F20dZXYWW",
  "WyWdXgWWbWWW10XWWXaWWWWWWWWW00geWmYWomWWXamXbgK0ZXWWmaWiWZWWuoWWWW00X//////fl+px+g///z",
  "s/WXgN00070"]
@[expose] def ext_bv_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_bv_aig_not : armIsa.Hints := _decH #["11000000000000300000"]
@[expose] def ext_bv_aig_not : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_or : armIsa.Hints := _decH #["331021000000000000V00000"]
@[expose] def ext_bv_aig_or : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_xor : armIsa.Hints := _decH #[
  "4400102100406051310302122200220102321000000000dV000315"]
@[expose] def ext_bv_aig_xor : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_beq : armIsa.Hints := _decH #["14000000000000700000"]
@[expose] def ext_bv_aig_beq : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112)]

@[expose] def hint_bv_aig_ite : armIsa.Hints := _decH #[
  "746060612011210100100011602311543283020200102220023300200100000L000d/+H00040"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_lits_mark : armIsa.Hints := _decH #["12000010000000700000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : armIsa.Hints := _decH #["2320D100000000010804000dN00000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : armIsa.Hints := _decH #[
  "C32041202130309010309010110010001101H6aH000nW40YeW00X/+j/N00000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : armIsa.Hints := _decH #[
  "Y73I061H060504130272030509320901093L130N0910210422010102020J140J0M0C0C3O3M0J0J0O0O0K0K",
  "0M0M0K060M0606060J0M0O0J0K0J0O0O0K44010209292J0O0K09292929B0000000247I40AH510490004AH7",
  "I514012461104AH7I5140134611537IAH400310015AH7IX83X6LX9N105Q1116XC0AH7IX83X6LX9N06XL001",
  "8AH7IXC0X83X6LX9NXN2XL14MJOK8dM4F77XC0X83X6LAHX9NZ427I07ZL0028XC0X83X6LAHX9NZDK7IZCO08",
  "dL0017XC0X83X6LAHX9NZDK7I07ZL0000XmiZWZWuWWWWWWWzuWYWuiWquWcWXgreWWH0maXWeWeYWWWWWWWWY",
  "eeWYWWWYYWaWWWWWW00eYWmaWaXYWWXfWWWXaaWXWaWXXWYmWWWXg40maXWXWeWWWWWaeiuWWeeWWWeWYWeWWX",
  "WW00/lx+/t/tzx/uXW///ytt/z/t/zy/ul///yhN00000"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : armIsa.Hints := _decH #[
  "A1C0001010420020101042001000101021000210000aW00YWH000Zx+T0m4000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : armIsa.Hints := _decH #[
  "61101000010000242302022200000000X40dV00010"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : armIsa.Hints := _decH #[
  "K3006030I02020I01010104230I01010I020202042001000101170223102130600131030202201022202A6",
  "B600XWWWW00mWaW40ZWWu00X+//t/N0aWX0020"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : armIsa.Hints := _decH #[
  "534001101101015110111000104020a00d/R00000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : armIsa.Hints := _decH #[
  "380101001C23000rA0000000l//V00010"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : armIsa.Hints := _decH #["12000020000000V00000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : armIsa.Hints := _decH #[
  "bK26171P0D1B061A0Q0Q051R0009630400092S0E0E0S0S0314030I0C0C3J3I03030J0J0H0H0I0I0H060I06",
  "0606030I0J030H030J0J0H480C01040Q0Q03030C0Q090Q05050230000R10000R0T0E1T0S1T0T0R09330E0J",
  "0S0H0Q0C01090T090T050502100R100R100R100R0R0978180R02070205100902090019420408092S0E0E0S",
  "0S021402030C0C323H0T0T02020I0I0H0H03060H0606060T0I020T030T02020H4R0Q047E1S28090E0S01G8",
  "0940A1011009010C08C00100010114F01000374FMUGAAP5V87DB3QER7XQ3307GAAPMU874FDB5V412R07YE4",
  "B3D4FGAAPMU87DB5VQRP2X8SX6EO1R04I3JHDdwS4F714F01000314F01000314F01000344Fb0X0bAX15V104",
  "81008GAAP4Fb0X0bAX15V87DB2808Z2213CGAAP4Fb0X0bAX15V87DBbD8bE0bRSbPE4IT2HCZh24F914F0100",
  "0B02091H233232321YO2310020I1XF2300XB435134J02222YV632231C300N2215022J40rXeWegmrbeamWWW",
  "WWWWWWWWWWWXxmWaXmXmWYWWgmWWWWWWXgWWWWaWWWWWWWWWZtWWeZWZWWaeK0mWWWXWWWWWWWWWWWammWYWWW",
  "WWWWWmWWWWWWWYWWWWWWWWWWWWWWWfXWWaWWWWW00fWWWWWWWWeWWWWmWWmWWYoWWWYeeWXaXYemWWWeWWbWWW",
  "WXWWWWgWYWWWbaWWWammWYeYYXY10aWWWWWWWWWWWWWWWWWWWWWemvmWWmmWWXWamWWZaoWWbeWWiWvmWXeWWW",
  "WWnXpWWXXWWWWmW00d///b////////d///+l/+//mYX///vll/ytzvk////l//rg///z////gtwl/WaZ///o+/",
  "/vlxvzxT0006B56439AKLJMI"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : armIsa.Hints := _decH #[
  "D43031I09041006010002030D00200100010149362518304E0000XW90e00ab00mWW00y/trV00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : armIsa.Hints := _decH #[
  "XT600414100611041J030204051H0M0C01313M0M3I0M0M0K0C0M3M3K0K310M0M0K0C0M3M3K0K310M0M0K0C",
  "0M3M3K0K310H0M05191H010C013I3101310H09A001000102558876G7X24B05F0036LJ58H0N2M3871H6X211",
  "06LJ58H0N2M3871H6X21106LJ58H0N2M3871H6X21127LJ58H0N2M387QH07Z20017LJ58H0N2M387QH07Z200",
  "17LJ58H0N2M387QH07Z20017LJ58H0N2M387QH07Z20037LJ58H0N2M387Z7H07Z2004060670520413431830",
  "0J2281022000ddZmWWXvuyWddZmWyykWZpnuWWaWYW10eWWWWYaWWWWWWWWWWWWWWWWWWWaWWmn00aWWWYXYWW",
  "WWmWWWYWWWWeWWWXWoXWee40ZpnumXWyykaZpnumkkdYXvuyeWWWWW00/p///xzv///+////x////l///z+hz/",
  "llN00023564"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : armIsa.Hints := _decH #[
  "Y060042A0B01050111041H0405041133330103313101033131010331310J0105091132320J090I0405113J",
  "3J010J3131010J3131010J313103010519113232030970010001055J06ANH588B05Q00066AJ08BNH77581J",
  "6XL11066AJ08BNH77581J6XL1165J06ANH58YJI135Q1105J06ANH58YJI135Q1105J06ANH58YJI135Q1110A",
  "0470680300520910zuWWzukydkZtWWWkyWWzukydkZtWWaWWW10mWWnWWWWWWWWWWeeWWaWWWWWWWWWWXWWWn0",
  "0eWWemWWWWWWWWXaaWWYmWWWWWWWWWqnXWW40kyWekydkZtXxmWWdkWekydkZtXxmWWWeW00d/d//kl///////",
  "/ytp//ul////////+Yzy//N0000556439"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : armIsa.Hints := _decH #[
  "D40042004170460151B333018092001A001044BA6FF75E184A112060900A2051820310dkWdyaW10eWWWWXW",
  "X00aWWYWWnW40ZtWZiWW00/p//x/+z/N0000656439A"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : armIsa.Hints := _decH #[
  "K54040420043004170P0R041I310I324I040I38094001S0010054B7A886E5F05U00784BORNPM76E5FIS7A1",
  "88bG11194BORNPM76E5FIS7AQ8109jG1020A0570380A0092041O20K10XuWWyyWeWWam00mWWWWWWWYaWaI0e",
  "XWWWWaYWWmY90yWWkkWWWWWW00Z/dz////rx/+/v50000956439AKLJ"]
@[expose] def ext_bv_blast_bin_bitwise : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_and : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_and : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_or : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_or : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_xor : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_xor : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_full_adder_carry : armIsa.Hints := _decH #[
  "B50041I0413041104110400100100011302051363103023287232101000nY4000X/kzxN000315"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_add : armIsa.Hints := _decH #[
  "L500430041B042I3F0I3E1I041304033309110418093001Q001046477SHBDQ6R5P2A86XI2237477SHBDQ6R",
  "5PK81A7ZI103080K80J00L2061C20M1X420310kWXvuYWW10aWWWWWWWWWn00YYYWemWWemW40XdWWyyWWW00X",
  "/vxv/k///k//N0000A56439AKLJM"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_eq : armIsa.Hints := _decH #[
  "E50043B042I310I321I041I0407092001A0010357S48EB6E5F2A75P222080K80A0092051X020310ZpmaW10",
  "eWWWWWn00anWWWmW40XvuWW00X/oz//+//N0000756439AK"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_ult : armIsa.Hints := _decH #[
  "H50043B04404111040530301I311I040809200100010357E47EB5F6S2A85P222080A80K0092061XG20310Z",
  "nuWXvuaW10mWWWWWWWWn00fWWWYmWWmW40XuyWWuuWW00Z/b///w//+//N0000756439AK"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_get_lsb_d : armIsa.Hints := _decH #[
  "65I042910013010010001164832233830131002071122101420128332210022220XdaY1080m40ZmW00l/+/",
  "N00040"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : armIsa.Hints := _decH #[
  "U50046I050I051H3J3J0H0J3H3H0H0J3H3H0H0J3H3H0I0H05191H3J3J0I094000000014739062511I4D110",
  "4739062511I4D1104739062511I4D1100ZtWWZtXxmzukyWX/10YWWYaWWWWWWWWWWmW80XWWXYWWWWWWWWWae",
  "W40XxmXXxmzukydkYWx00y//zv/////////pl/N00000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : armIsa.Hints := _decH #[
  "G5004170A0105011004040405110108093001F001041HF0100025HF7A4B5E67185Q112080380600A2041E2",
  "091010mWamWX00eXYgYW40m00l/dzxhx/N0000656439A"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : armIsa.Hints := _decH #[
  "XV50042104061I0H0M051901320232013202320J09013J0J32013J0J320J09013J0J32013J0J320J09013J",
  "0J32013J0J32030J0519190132023201320232030990010001046HI58JMC0IH67136XM1106HI58JMC0IH67",
  "136XM1106HI58JMC0IH67136XM1117HI58JMC0IH67L307ZM0017HI58JMC0IH67L307ZM0017HI58JMC0IH67",
  "L307ZM0017HI58JMC0IH67L307ZM0037HI58JMC0IH67ZI307ZM0030606005204132308B22800ZpmyyWWXvu",
  "kkWkkZpmZpmyyWyyddWWmW10aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWW",
  "WWaebW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013564"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : armIsa.Hints := _decH #[
  "XV50042104061I0M0H051901320232013202320J09013J0J32013J0J320J09013J0J32013J0J320J09013J",
  "0J32013J0J32030J0519190132023201320232030990010001046HI58IMC0JH67136XM1106HI58IMC0JH67",
  "136XM1106HI58IMC0JH67136XM1117HI58IMC0JH67L307ZM0017HI58IMC0JH67L307ZM0017HI58IMC0JH67",
  "L307ZM0017HI58IMC0JH67L307ZM0037HI58IMC0JH67ZI307ZM0030606005204132308B22800ZpmyyWWXvu",
  "kkWkkZpmZpmyyWyyddWWmW10aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWW",
  "WWaebW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013564"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : armIsa.Hints := _decH #[
  "XT50042104061H01013K0302051I0J0C01313J0J3J0J0J0M0C0J3J3M0M310J0J0M0C0J3J3M0M310J0J0M0C",
  "0J3J3M0M310I0J05191I010C013J3101310I0990010001047HH58C0NKP2O3671I7YA1107HH58C0NKP2O367",
  "1I7YA1107HH58C0NKP2O3671I7YA1118HH58C0NKP2O367RI08cA0018HH58C0NKP2O367RI08cA0018HH58C0",
  "NKP2O367RI08cA0018HH58C0NKP2O367RI08cA0038HH58C0NKP2O367Z8I08cA0030606005204132308H228",
  "00ddZmWWXvuyWddZmWyykWZpnuWXumW10eWWWWYaWWWWWWWWWWWWWWWWWWWWWWX00aWWWYXYWWWWmWWWYWWWWe",
  "WWWXWmWbW40ZpnumXWyykaZpnumkkdYXvuyeW+WW00X/p///xzv///+////x////l///z+//r/N00013564"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : armIsa.Hints := _decH #[
  "X84004210413043H013105051J3M0M3M0J0M3J0J3J0J0M3J0J3J0J0M3J0J3J0I0J0519113202320I094001",
  "0001045B067F358KH1I5Q1105B067F358KH1I5Q1105B067F358KH1I5Q111060600520410yyWWkkZpmyyddW",
  "WyyaW10mWWemWWWWWWWWWWeWXWX00eWWaeWWWWWWWWWXaWWnW40lkWadtXzulkZxmWkiWW00X/d//td///////",
  "//zt/+z/N00003564"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : armIsa.Hints := _decH #[
  "Y9640404200430040606170820040P00003Q042E023S040T001C020J0J320C0J0J320D0J0J321F3J331J04",
  "080908090C080E0C1921321104080904140600003S43100405183313040F09C001A0010084B8T8V9X16P58",
  "7F7U08dU0099P7JA6P9X18T8V4B7F7U189jS112F4BRX0P7JAX1X3X5Q9H9X16P7F7U8T8VVPSR2E8Fd+G222F",
  "4BRX0P7JAX1X3X5Q9X16P7F7U8T8VVPSRX880Fp+G001H4BRX0P7JAX9EXGTX1X3XHGX5Q9X16P7U8VVPX8X2S",
  "RXES18HYtpG110I4BRX0P7JAX9EXGTX1X3XHGX5Q9X16P7U8VVPX8X2SRXI8XES12IctpG11A1JA0100015JA6",
  "P4BP79X11E5I1009P7JA6P9X18T8V4B7F7U2809jS2145JA6P4BP7ZDE1S521116JA6P4BP7ZDEZMS1F6X211C",
  "0E3373280I70980L00520410235CN2031D2341020J1822C542361E43013151221022226XE42922I3XE22C5",
  "0XuWXvuWWWXuWWWWWWXxnuXuXuWWdWWkWWeWWWam00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fW",
  "WbWWWfXamWeYXYWfWWWWeWeWaWmWXWYWYgWWmY90yWWu+WWWWyWWmWWWWzu+W+W+WWZmWcmWWWWWWW00//b//r",
  "///jzo//lxyv/b////l/l/t+//z/x/xh/+/v50007B56439AKLJMI"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_shl : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_shl : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ushr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ashr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_mul : armIsa.Hints := _decH #[
  "YN5004300406183E041B30321004070916200435233Q04040504133303330333033I030509133I09190305",
  "133H0H3H0H033H0H3H0H033H0H3H0H033H0H3H0I030509133H0H3H0I092304320313041P33320313040E09",
  "1B09C001R001056DR4S7FI85A6U1E6XK1107DR4S7FI8ME5A6U177ZK11587FI8XA74SX9X2DR5A6U2EB8c123",
  "197FI8XA74SX9X2DR5A6UXIB1E9k1111A4SX9X2I8DRXNQXA77F5AXIB6U1IA+G110A7FXIBI8XA74SX9X2DRX",
  "NQ5A6U1IAy3110A7FXIBI8XA74SX9X2DRXNQ5A6U1IAy3116A4SX9X2I86UDR7FXIBXNQXA75A0At8000A4SX9",
  "X2I8DRXNQXA77F5AXIB6U1IA+G110A4SX9X2I8DRXNQXA77F5AXIB6U1IA+G116C4SX9X2I86UDR7FXIBaSGXN",
  "QaTTXA75A1ECYh8119060980320K132320820J192202R231102061A2202aC2301020I10kyWXuWXvuWXvukk",
  "ZpmyyWWZmWdZnuyWWZmdWWWXxmdeWW10eWeWWWWWWXWWWeWWWWWWWWWWWnWWmWWWWWWamWWWWmWWWWWWn00aWa",
  "mWWYWYWmWWbWWWWWWWWWWaemWgWWWWWYoeWeeefWWWmYmW40dkWWuWW+yWm+ydtXzulkYWXuXZvy+kWWXuZWWW",
  "WzuZWWW00//p/o///x/x+l//m//////////pkl/X/////uhl/lllb//+/w//N0003B56439AKLJMI"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_clz : armIsa.Hints := _decH #[
  "Y140042004061705041C0202020I320C0I0I0I02320C0I0I0I02320C0I0I0I02330205091C000000023309",
  "1T3004203S040P020310041C0202020F3310040A091R097001B0010454EG7BB5Q68135O1105BB68G74E5Q1",
  "35I1105BB68G74E5Q135I1157YBG4EG7BBY7T5Q682AR7ZG2318YBG4EG7BBY7T5Q68YER1A8dG111AYBG4EG7",
  "BBY7T5Q68YERYJSYLP1AA/G114060500M20A182041YJ2301G22106P6969696H6XA6ZmWWWdWkWkWWXuXuXuX",
  "uWWmW10YXWWWWWXWWWaWWaWWWWWWWWWWWX00XWoWWWeWmXWYWWYmWWWWWWWWgbW40XvWWWZmcWdaWeymymymym",
  "WWW00ly+h/u/l+/z/v/ZulydydydylZr/N0001B56439AKLJMI"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_into : armIsa.Hints := _decH #[
  "D70044704103200331J040J3809200100010479AH78P4B5S7E6F187ZL1110C03C0L70A80900K20410yXvuY",
  "WW10eWWWWWen00aWmWWeWW40kWyyWWW00/p+///l//N0000856439AKL"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_slice : armIsa.Hints := _decH #[
  "46J046J04100100010A4A301362320348317020F112210220C11221022351040C12102233C02021222C30X",
  "WWYY1080aWW4000l/t//N00070"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : armIsa.Hints := _decH #[
  "L60044B04303A003020041H040H4H041H041H040709200100010468T48GB7Q6R5P2S76XP2250A0I70M80J0",
  "0L2051X12091020A1C20A1720K10XuWZpmYWW10YWWWWWWWWWen00XaemXYWWWeWW40yWXvuWWW00d/ytk/zx/",
  "//l//N0000B56439AKLJMI"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_udiv_umod : armIsa.Hints := _decH #[
  "Z4600443040623041304130413041805041J3J3J0M3J3J0M3J3J0M3J3H0J05091J3J3H0913040R6102041H",
  "0H3H1H3M0M3M0M0H3M0M3M0M0H3M0M3M0M0H3M0M3M0J0H05091M3K0K3K0J091H04141J3M3M0H041S090405",
  "04123202320232023H020509123H09E001000109D4EEVQ7TQNB7A6GX185TFX0JX1KF8X40Dah0000D4EEV7A",
  "6GKFX18NBQ75TFX0JX18X4TQ1HDYeC110D4EEV7A6GKFX18NBQ75TFX0JX18X4TQ1HDYeC116CFX04EJX1EVYN",
  "X35TNB7AQ7KFX188X40CYb0000J4EEVYQRQ7TQNB7A6GX18Z22Z2UZ11Z1X25TFX0JX1YNX38X4KF1SJaec411",
  "1I4EEVYQRZ2UZ1X2X18Q75TFX0JX1YNX3NB7A8X4Z4SKFTQ6G0Iaya4000I4EEVYQRQ7TQNB7A6GX18Z2UZ1X2",
  "5TFX0JX1YNX38X4Z4SKF1JIZYc4110I4EEVYQRQ7TQNB7A6GX18Z2UZ1X25TFX0JX1YNX38X4Z4SKF1JIZYc41",
  "17J4EEVYQRQ7TQNB7A6GX18Z2UZ1X25TFX0JX1YNX3KF8X4Z4Sb8P0JcYc4000JZ2UZ1X2X18Q75TYQRFX04EJ",
  "X1EVYNX3NB7A8X4Z4SKFb8PTQ6G1HJeyXG1148FX04EJX1EVYNX3Q7KF7A08a00009FX04EJX1EVYNX3Q7KF7A",
  "X181H9a01109FX04EJX1EVYNX3Q7KF7AX181H9a011D060380I20A134377300823315234102351020913204",
  "132061320M1YH2361A4320312YN20L1X222770kWWykdZmWWWWdkWWWXvuWXvukkZpmyyWkWdyWXvuWZpnvuyy",
  "kkWYWWWWWW10aWYWWWWWWWWmaWWWeXWWWeWWWWWWWWWWYWWWWWmWWeWWWWWWWWWWWWWWWWn00YWXeWWWWWgmeY",
  "WWYXWmWWbWWWWWWWWWWWWXWWmeWWbWWWWWWWWWXenYabWW40dWaldpvuWWWWZsWWWW+yWm+ydtXzulkWdmZiWW",
  "yyWnvuyykkddWWWWWWWW00Z/////v/yd/////Y/dv//xz+l//m////////////z/+/d//m/////////ykzxtr/",
  "/N0008B56439AKLJMI"]
@[expose] def ext_bv_blast_udiv_umod : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_udiv : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_udiv : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368)]

@[expose] def hint_bv_blast_umod : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368)]

@[expose] def hint_bv_blast_add_into : armIsa.Hints := _decH #[
  "N60044B04203F003E1H041I040I3009120411041104180930010001046478PGB7T6Q5R2A86XQ2237478PGB",
  "7T6Q5RJ81A7ZQ1040A0L70I80M00J2061X020K1G2031720310kWXvuYWW10aWWWWWWWWWWen00YWnYYWemWWe",
  "WW40XdWWyyWWW00/v+zxv/k///l//N0000B56439AKLJMI"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_cpop_layer : armIsa.Hints := _decH #[
  "XQ5F07020E0E08100405050218280A0S0R042H0101010I03030H0905041I3J3J0J0I3J3J0J0I3J3J0J0I3J",
  "3J0H0I05091I3J3J0H090H0H0H1H0I09500100010594P87QAA7SR9FRSDEP82IB92221A4P87QAA7SR9FRSDE",
  "P8VB0Am2001C4P87QAA7SR9FRSDEVBP8X31X631HCZe2110C4P87QAA7SR9FRSDEVBP8X31X631HCZe21110A0",
  "670980K00320L10ZtWWdkZtXxmzuWWWWWmWWY00meYWWXWWWWWWWWWWWeWWWYYWW00eWXWWWqWWWWWWWWWbYWW",
  "mWWbe00XWXxmYZtXxmzukyWWfWWWWWW80l/Z/y//+Z/////////nv/+///rlV0000956439AKLJ"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208)]

@[expose] def hint_bv_blast_cpop : armIsa.Hints := _decH #[
  "YF40043004061806070F00000005051F10040112040M000K041J0J323203091I3I0I3I0I3I0I3H0I050903",
  "091I3H0903094A0A0A0A0515123I3I020I3232020I3232020I323203020519123I3I030960A001B001099S",
  "EX0F674SBX2CBQGH8X3M094000BX5KSEX0F67X3MH85A4SBX2CBQG13BY8111DX5KSEX0F67X3MH85AX73X9J4",
  "SBX2CBQG1HDk8110DX5KSEX0F67X3MH85AX73X9J4SBX2CBQG1HDk81185CB4SQG67H811581006674SBX2CBQ",
  "GH83EFA613437CB4SQAQG67H8Z01137G1107CB4SQAQG67H8Z01137G1107CB4SQAQG67H8Z01137G11806060",
  "0320K18231102041H232112301020A122212120910X/WWWZtWWXxmzukydkWWWWWXuWWdZnuyWWzuWWWWWXWW",
  "10YWWXYWWWWWWWWWWeXWaWWaWWWWWWXWWWWWWWWWWX00XWWWnWWWWWWWWWYaWWYeWYgWWWWWWmWWaaaYmagW40",
  "xWWWXxmWmzukydkZtWXuWWWyWXZvy+kWWkuXWWWcWWW00l////y//+y/////////xt//ud/uX/////+l//rttw",
  "/nh/N0003756439AK"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 288),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : armIsa.Hints := _decH #[
  "aM300000001202000A0B0B1010011001100B2B060606060606060606060606020801010131210422080101",
  "01313221042208010101313221042208010101120F01010131232104512104513221045132210451322104",
  "51322104220F01010131210441041J010101010F0F043600010101233I0I0I020941041J113M0405041233",
  "030K023K0K0K023K0K0K023K0K0H0205091233030H09700100010N4cAHcAX2VBFA0400009cLF47cAHcAX2V",
  "BFAN8cFJcFU20290221AcLF47cAHcAX2VBFAN8cO2cFJcFU10Aa01033dC0VBFA0300006dC0VBFAN8dHJdNM1",
  "H6X01106dC0VBFAN8dHJdNM1H6X011X604032061C2301120912205122331U2223122801231102001D22231",
  "2280123110208152211B222312280123110208152211B22231228012311143212111221022071I2213D222",
  "3H2223H2223H2223H221022001D43110C15232F32213D2300062C12002F2U22030XmXuWWyZmkXuWXwnXmWy",
  "WYWWnXncWZYkyifxnndkcazuupnncuWWcazmWupsWZYiWWWWWWmWaX10YWWeWWWWWWWWeWWWYWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWWbaWaWXWWWaaWaWaWWWeWWXWWWaWWWm",
  "WWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmYkcWXiWWmYeXWciaWvmmZcYWiueXmmYfWmY",
  "WioWeXoeXWamWWWWWWWWaC0/y//m///////mt/t/y///tt/t/t///l//z///t//+///x//t////+////x////l",
  "//WWWWZ////V0004556439"]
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
  "YI300000001202000A0707101001100113072706060606060606060606313221042I0B010101412321042I",
  "0B010101412321042I0B01010141232104220B010101312104512104512104512104512104512104100100",
  "010O04032051C231112041223212230122081P2210H22112207122210G22112207122210G2211220712221",
  "0E22101221112338G2210D2210D2210D2210D22100upnndZYkcayifuupWXncyWcaxmWupkWZYkyWWWWmWaX1",
  "000YWWaWWeWWmWXWWYWWWaWWWWmWWWYWWWWeWWrgrgWWWW00eXmmZXWcYWiaWueXaWmYimYWfoWeXceXWciWWW",
  "WWWWaC0lx//t//l/+//z//x///t///+////x////l/+WWWZ////V000445643"]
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
  "X03000000012020001070710100110011007270606063122045132220451322204100100010C02051D2302",
  "02311223212233142221922137222052223B222052223B22200uptZYkyifuWmWaX10YWWWWW00YWWWeWWXWX",
  "gWWWW00eXpXWciaWuWWWWaC0lx///l//z/yZ////V0004256"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 384),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_eval_node : armIsa.Hints := _decH #[
  "XP300000001202000B07071010011001100727060606060606060C0606060606060606D132332104513221",
  "045132210451322104513221047030100100010G04042051E20312230122311XR222032201H221032211D2",
  "21032211D221032211D221032211F2210522100cZyifxnndkcazuuptZYkzuWWWWWWWWWWmWaX10aWWWW00XW",
  "WWaWWWmWWYWWWeWWWWWWYrgrgrgWWWW00YXqaWvmmZcYWiueXpXWciuWWWWWWWWWWWWWaC0Z///z///t//+///",
  "x///l//////uWWWWWZ////V000245643"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 448),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_eval_program : armIsa.Hints := _decH #[
  "52B04152809200100010226B47182111102061010aeY80YWe4000Xv/lN00003564"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 528)]

@[expose] def hint_bv_init_workspace : armIsa.Hints := _decH #[
  "XQ4C5600000A0202020101010103010D0K0C070507030D030M051I0J050C1J0I0C01030J080I0I050M2I12",
  "9M24070S0S1005272101180709070S0S5001000105E9A7B4EGX2X07CX3BX1AUK25F68X33Q1SK1SE8100F9A",
  "7B4EGX2X07CX3BX1AUK25F68X33Q1SKX4M1IF810464EXFVXGX0GX2XBSX0706800094EXFVXGX0GX2XBSX0G9",
  "A7B5F2879823D080480500920A12203102321023510236182282J2311XB22121221512216F434833242306",
  "B22601YM6cWWWqrgrfbWWWWWWWWWWW00XWWWWWWWWWWWWWWoWWWWWWW00mWYWYWWWWWWWWmfWnWoWWa10mWoWW",
  "mWWWWWWXWeWmWmWtkm00//+l/x/x//////t+lj+zsf//tT0007756439AK"]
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
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_eval_node", [i64, i32], [.bool]), 528),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 448),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 384),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 288),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368),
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
