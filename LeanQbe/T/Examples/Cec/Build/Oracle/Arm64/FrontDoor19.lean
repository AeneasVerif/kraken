module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))), (.slot 3 .w64),
  (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : armIsa.Hints := _decH #["1100000000000030000000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : armIsa.Hints := _decH #[
  "A2101110101110101120200706063606360636ee800000nnH0d//V0000000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : armIsa.Hints := _decH #[
  "433020300200202002200000001720012262600009040Z/50000000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : armIsa.Hints := _decH #["444100501100201002001664000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : armIsa.Hints := _decH #[
  "G36470803090707070901020808063A09300302900340032910034035B402Y0aWWWWW0C329130341040200",
  "034E6160606G0mWXa00mgmWo10mW00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : armIsa.Hints := _decH #[
  "G3441020109090B0B090D1A070304080D200302D0034045E402Y0aWWWWW0C2Y07F32D74034104040003366",
  "1686mWG0mWW00XYfWW10te00Xzxb//T0000000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : armIsa.Hints := _decH #[
  "7BA0GBA0G0H050I300302G0034324J5K2LG2022034J5K7M4LHIG344E308056073080091540A3070A20701P",
  "600eamY80aWWW0000l/o//lV00007987BAC500"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_hdr_field : armIsa.Hints := _decH #[
  "010030210034106303080091000aofaofaI00000Z///////V000129800"]
@[expose] def ext_fd19_hdr_field : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_parse_hdr : armIsa.Hints := _decH #[
  "G2A1K0K1A1L1LX35080I0007000700050A50010001000000000000000024J5G1K2210134J5GAK1L3210A04",
  "0A0091R20B37231352323523035233302063642312D222233442602112Y0616rgorgWWWWWWWWWWWam40aof",
  "aofaoWW00qWqWWWWWWWWWa10ZeWWWWWWWWWWW00d/////+mWt/////////tT00045987BA00"]
@[expose] def ext_fd19_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_skip_lits : armIsa.Hints := _decH #[
  "6553328532L062002020020447G4J5K8I22L48201080BD0A60800911N600XYYWmI0meYY1000X+llxxT0000",
  "5987BA00"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : armIsa.Hints := _decH #[
  "7455L088L0G0I06200302G0030337H4J5K32IG31323060C608009132073A20732L60600mfWaI0eWXW10XWW",
  "W00dd/z/T00006987BAC00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_skip_props : armIsa.Hints := _decH #[
  "H2A1K0K1A1L1L1A1H1H1A1G1G1G0G31D12A70010001000000000000000024J5I1K2210134J5IAK1L321014",
  "4J5IAKGL1H4210154J5IAKGLMH1G52113040B0091X520C0820C01X06YeWWWWWfXaam40naoemWWWWW00YWWW",
  "WWWeXWa10YWWWWW00Z/x//////lz/tT00006987BAC00"]
@[expose] def ext_fd19_skip_props : List (SigEntry × Nat) :=
  [(("fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64)]

@[expose] def hint_fd_remap_gold_lit : armIsa.Hints := _decH #[
  "M210217190A04070410000701000000100730010A001020010001101721011110716864606060666keWeWK",
  "000Yg00cWkWW00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : armIsa.Hints := _decH #[
  "R210217190A040904170710000901000010070130100730010A001020010001101721011110A1686462606",
  "0606460676kfumYeWK000Yg00cWwZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : armIsa.Hints := _decH #[
  "X72A1G0G1A1I1I1A11111A10101A1N1N1A1O1O1O0O0A1P1P1005630410010A0555050202055H061AD00100",
  "01000000000000000024J5K1G221013AG4J5K1I341014AGGI4J5K11481015M1AGGI4J5K105G1116M1AGGI4",
  "J5KS01N6XG1117M1AGGI4J5KX2NS01O7ZG1118M1AGGIXAO4J5KX2NS01P8d810124J5K11221008XHQAGGIXA",
  "O4J5KX2NXGP31HM8Z9364AXHQAGGIXAO4J5KX2NXKHXOLXGP21MAl922604080091XS230114073030F205322",
  "030722105XG686D6I696amWkWWWWWmWWoWoYefXaam40aWWWWWWWeWWWWWWWWWWW00aYWaamWqbWeWmWmYWeXW",
  "a10cZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT0001A987BAC5EFG00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : armIsa.Hints := _decH #[
  "P2A1G0G1A1H1H1A11111A1O1O1A1M1M1M0M0A1N1N15535I061AB0010001000000000000000024J5L1G2210",
  "134J5LAG1H3210144J5LAGGH11421015M14J5LAGGH1O541116M14J5LSOAGGH1M6C1117M14J5LSOAGGHX4M1",
  "N7YC10124J5L112210074J5LSOXANAGGHX4M21I7Y622304070091XL2083420302X86O6YeWkWWYeYefXaam4",
  "0aWmmWWWWWWWWW00YYWYWmYWYWeXWa10cWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT00009987BAC5EF00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : armIsa.Hints := _decH #[
  "X82A1I0I1A1G1G1A1M1M1A1P1P1A10101A1R1R29090A170707190P0P0H052K0K3A030K33028K0K0L06E001",
  "0001000000000000000024J521I2210134JAI521G3410144JAIGG521M481015MM4JAIGG521P5G1116MM4JA",
  "IGG52SP106XG1117MM4JAIGG52SPX201R7ZG1119MM4JAIGGX8R52SPX20XB9179dG10124JXLH1M2010074JX",
  "LHAIGGXKPX8RXIQ2ML7XG226AY2M4JXLHAIGGXKPX8RXOLXIQY0K1OAt0111AY2M4JXLHAIGGXKPX8RXOLY8OX",
  "IQ1NAl011802091Y0230DB2050620E1120E1220F1120F122210AXH6860606568656C61616XaWWiWWWWWWWa",
  "aoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWWWWW00X//+l//+/Z/t",
  "/z/+/x/lz/tT0001B987BAC5EFGH00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : armIsa.Hints := _decH #[
  "XN200A1G0315001500220500120000010M070707050H153K00001A0A0A0002080I0I0I0L2K00035G0G153I",
  "0L0L1L10080805080I0642100590010001000000000000000634JMM9G30QS3231044JX0HMM9G3LIK443715",
  "4JX0HMM9GX5K2LI5K2354MM4JXRSXQQ04100054JXVGMMXRSXQQ3IHO543737Y8K4JXVGMMXRSXQQY2I07Y900",
  "702091M2051D6100300310S430731BE208112071J42702B1HB6365676062676B62616161676067616D6rYm",
  "YqWWWWWauWWWWWWmWWaWWH0aWmWWWXWWWWWWWWWWWW00eWWWYYgmWeWmWYbeXYWWmeo40iXuWWWWXmXzWWWW00",
  "X//l///vxg//l+d/xmlzv/+/kuN00028987BAC5E00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : armIsa.Hints := _decH #[
  "XV220219090D11010D17071101071B0B1101010A01080E0E080E0E0T0E0T0T02020U120202020209090V0B",
  "09090B0B0B0B0B0B1X0030X1060T0D17113U1U1V191220010001000000000X1663666B6063616060616064",
  "6061606160606060606060646260626266626262626ofaramXWWWaWWWYeoa9000XaWWWWWYaWWWW00mlsxnr",
  "fmeYWm00d//////yt/////vq////V0000000"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : armIsa.Hints := _decH #[
  "XV2G1K05400K032L100A121H10052K00001A0A0A120201020200023002000000000I1K00034H0H00051040",
  "081L0K0K1K4L020310050K0K0008400000000K000380000000024J6G1K2011034J6G2Y0Z/////VC1030113",
  "34J6GO210301105JL4JQH6GOQ2IK502316JL4JQH6GOQVK1I6X011434J6GY2H1L3011324JJL1K2011402091",
  "U2300XM2081E20B1LC6E686961616C606062616860656C61656A6B60626kWWeXuWXuWkWWXamWmWWgneXu50",
  "aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG0ZcWeWWuiWuWoWXuWXiWWmWWWWu00",
  "Xu//tz+d//l/t/n/////mlz/t+d+V00016987BAC00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : armIsa.Hints := _decH #[
  "U2K00001200120K121G1H0I002I0I1005021K0210081K0L0L221L121K020320000000044JKHIGQI1K40113",
  "02091XI200142001A36163636B60686A65646eiWWWauqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXuWWW0",
  "0kd//z/+/////V00006987BAC00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : armIsa.Hints := _decH #[
  "X6291B101220001202010017020A12220105220A0K00001L150A0A01321L0L4230000I1K02030050000000",
  "15US4JLX28Q6X32KI502317US4JX1KX2ILX28Q6X31L7C1116US4JLX28Q6X3X1K1I6X011174J6X3USX1KX2I",
  "LX28Q1L7O11B02091K23319630231032D5220112071D221292210343512030234102214A2213BA6064696A",
  "6H6B616161666ZdWdWWWWXqaawL0YWWWWWWWWmWWWWW00XWWWWWbaWeeXWWW00ZZXZWWZWWWnnu00lyl////nt",
  "/lly///V00064987B00"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd19_latch_rst : armIsa.Hints := _decH #[
  "C930410020A055A0A0707070A1003021003450A30231D32609008122220D230322230342D1262396E606a0",
  "0fWW20abWbX80ZmWWW00d/tn/nzF000329800"]
@[expose] def ext_fd19_latch_rst : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_scan_gold_resets : armIsa.Hints := _decH #[
  "D1K1L111H1I1G0G0G1M05388J064001000100000000000000026BHJM5K7LDIHG22J6XH2202C6K6ZmWWerA0",
  "XWaWoWW00mWaXWW00XmWWYW00X+l/tz//V00007987BAC500"]
@[expose] def ext_fd19_scan_gold_resets : List (SigEntry × Nat) :=
  [(("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48)]

@[expose] def hint_fd19_check_resets : armIsa.Hints := _decH #[
  "X03I1G111O1H1M0M0M1N101005500A0K0000101A0A0502320808000L0505050K0660010001000000000000",
  "00018PS4J7I9GFHJMDOLN21K8ZG222BU1PS4J7I9GFHJMDOSKVLLN10B/0111AU1LNPS4J7I9GFHJMDOSK0A+0",
  "00602091P2311140730306220102303022305G656C6K6F6XuWWWWYqgr80mWWWWXWWaeWWWW20eemeqWrWYWe",
  "WWW00cWuWWuWWXWW00/dk/at+X/x/l///V00029987BAC5EF00"]
@[expose] def ext_fd19_check_resets : List (SigEntry × Nat) :=
  [(("fd19_scan_gold_resets", [i64], [.bool]), 112),
   (("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48),
   (("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd19_init_ctx : armIsa.Hints := _decH #[
  "X91A12110A15030J080J0703070A190A1B0B081B090819051B0A0B080K0727173720601205101205083030",
  "01000100000000A5GJ917240J70500003F606V6qgWgrgogWWmnYaWWeK0oWWWWWWWaWWWWWW00gXWWWWWWWWY",
  "YWWnaYo10YWe00l////Zz////////hxtkzngxT000029800"]
@[expose] def ext_fd19_init_ctx : List (SigEntry × Nat) :=
  [(("fd19_parse_hdr", [i64, i32], [.bool]), 144),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 0),
   (("fd19_check_resets", [i64], [.bool]), 208)]

@[expose] def hint_cec_build_aiger19_step_miter : armIsa.Hints := _decH #[
  "22A9020010001000000001120910XWWWWW00Yfaof002000X//////R00001900"]
@[expose] def ext_cec_build_aiger19_step_miter : List (SigEntry × Nat) :=
  [(("fd19_init_ctx", [i64], [i64]), 240),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd19_skip_props", [i64, i32], [.bool]), 160),
   (("fd_emit_ands", [i64, i32], [.bool]), 112),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger19_pair : armIsa.Hints := _decH #[
  "93A1K1J1A0D0D04090J2001000100000000164300313496062606K000Ya10m00Z/vtT000229800"]
@[expose] def ext_cec_check_aiger19_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger19_step_miter", [i64], [i64]), 256),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

@[expose] def hints : List armIsa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd19_hdr_tail, hint_fd19_hdr_field,
    hint_fd19_parse_hdr, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_fd19_skip_props,
    hint_fd_remap_gold_lit, hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs,
    hint_fd_emit_ands, hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables,
    hint_fd_emit_po_pairs, hint_fd_emit_latch_pairs, hint_fd19_latch_rst,
    hint_fd19_scan_gold_resets, hint_fd19_check_resets, hint_fd19_init_ctx,
    hint_cec_build_aiger19_step_miter, hint_cec_check_aiger19_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19
