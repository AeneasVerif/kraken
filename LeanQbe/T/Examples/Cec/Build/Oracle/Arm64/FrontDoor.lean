module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X26)),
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
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X25))),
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

@[expose] def hint_fd_parse_aig_hdr : armIsa.Hints := _decH #[
  "F2A1G0G1A1H1HX280I0007000700050A50010001000000000000000024J5K1G2210134J5KAG1H321090405",
  "0061R2073723135232352303523335423128222233442902112XU616bgqrgmWWWWWWWWWWam40aofaofaoWW",
  "00bWaWWWWWWWWWa10wWWWWWWWWWWW00//////qWd/////////tT000456AB7500"]
@[expose] def ext_fd_parse_aig_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd_remap_gold_lit : armIsa.Hints := _decH #[
  "M210217190A04070410000701000000100730010A001020010001101721011110716864606060666keWeWK",
  "000Yg00cWkWW00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : armIsa.Hints := _decH #[
  "R210217190A040904170710000901000010070130100730010A001020010001101721011110A1686462606",
  "0606460676kfumYeWK000Yg00cWwZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : armIsa.Hints := _decH #[
  "X72A1K0K1A1I1I1A11111A10101A1L1L1A1M1M1M0M0A1N1N1005630410010A0555050202055O061AD00100",
  "01000000000000000024J5G1K221013AK4J5G1I341014AKGI4J5G11481015M1AKGI4J5G105G1116M1AKGI4",
  "J5GS01L6XG1117M1AKGI4J5GX2LS01M7ZG1118M1AKGIXAM4J5GX2LS01N8d810124J5G11221008XHPAKGIXA",
  "M4J5GX2LXGN31OQ8Z9364AXHPAKGIXAM4J5GX2LXKOXOHXGN21QAl9226040A0061XS2301140B3030F20C322",
  "030722105XG686D6I696amWkWWWWWmWWoWoYefXaam40aWWWWWWWeWWWWWWWWWWW00aYWaamWqbWeWmWmYWeXW",
  "a10cZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT0001A6AB75DCEFG00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : armIsa.Hints := _decH #[
  "P2A1K0K1A1O1O1A11111A1M1M1A1Q1Q1Q0Q0A1L1L15535I061AB0010001000000000000000024J5H1K2210",
  "134J5HAK1O3210144J5HAKGO11421015M14J5HAKGO1M541116M14J5HSMAKGO1Q6C1117M14J5HSMAKGOX4Q1",
  "L7YC10124J5H112210074J5HSMXALAKGOX4Q21I7Y6223040B0061XL20A3420302X86O6YeWkWWYeYefXaam4",
  "0aWmmWWWWWWWWW00YYWYWmYWYWeXWa10cWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT000096AB75DCEF00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : armIsa.Hints := _decH #[
  "X82A1I0I1A1K1K1A1Q1Q1A1N1N1A10101A1R1R29090A170707190N0N0O052G0G3A030G33028G0G0H06E001",
  "0001000000000000000024J521I2210134JAI521K3410144JAIGK521Q481015MQ4JAIGK521N5G1116MQ4JA",
  "IGK52SN106XG1117MQ4JAIGK52SNX201R7ZG1119MQ4JAIGKX8R52SNX20XB9179dG10124JXLO1Q2010074JX",
  "LOAIGKXKNX8RXIP2QH7XG226AY2Q4JXLOAIGKXKNX8RXOHXIPY0G1MAt0111AY2Q4JXLOAIGKXKNX8RXOHY8MX",
  "IP1LAl011802061Y02308B20C0620E1120E1220F1120F122210AXH6860606568656C61616XaWWiWWWWWWWa",
  "aoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWWWWW00X//+l//+/Z/t",
  "/z/+/x/lz/tT0001B6AB75DCEFGH00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : armIsa.Hints := _decH #[
  "XN200A1K0315001500220500120000010Q070707050O153G00001A0A0A0002080I0I0I0H2G00035K0K153I",
  "0H0H1H10080805080I0642100590010001000000000000000634JMQ9K30PS3231044JX0OMQ9K3HIG443715",
  "4JX0OMQ9KX5G2HI5K2354MQ4JXRSXQP04100054JXVKMQXRSXQP3IOM543737Y8G4JXVKMQXRSXQPY2I07Y900",
  "702061M20C1D6100300310S430B317E20A1120B1J42B0271HB6365676062676B62616161676067616D6rYm",
  "YqWWWWWauWWWWWWmWWaWWH0aWmWWWXWWWWWWWWWWWW00eWWWYYgmWeWmWYbeXYWWmeo40iXuWWWWXmXzWWWW00",
  "X//l///vxg//l+d/xmlzv/+/kuN000286AB75DCE00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : armIsa.Hints := _decH #[
  "XV220219090D11010D17071101071B0B1101010A01080E0E080E0E0T0E0T0T02020U120202020209090V0B",
  "09090B0B0B0B0B0B1X0030X1060T0D17113U1U1V191220010001000000000X1663666B6063616060616064",
  "6061606160606060606060646260626266626262626ofaramXWWWaWWWYeoa9000XaWWWWWYaWWWW00mlsxnr",
  "fmeYWm00d//////yt/////vq////V0000000"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : armIsa.Hints := _decH #[
  "XV2K1G05400G032H100A121O10052G00001A0A0A120201020200023002000000000I1G00034O0O00051040",
  "081H0G0G1G4H020310050G0G0008400000000G000380000000024J6K1G2011034J6K2Y0Z/////VC1030113",
  "34J6KO210301105JH4JQO6KOP2IG502316JH4JQO6KOPVG1I6X011434J6KY2O1H3011324JJH1G2011402061",
  "U2300XM20A1E2071LC6E686961616C606062616860656C61656A6B60626kWWeXuWXuWkWWXamWmWWgneXu50",
  "aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG0ZcWeWWuiWuWoWXuWXiWWmWWWWu00",
  "Xu//tz+d//l/t/n/////mlz/t+d+V000166AB75D00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : armIsa.Hints := _decH #[
  "U2G00001200120G121K1O0I002I0I1005021G0210081G0H0H221H121G020320000000044JKOIKQI1G40113",
  "02061XI200142001A36163636B60686A65646eiWWWauqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXuWWW0",
  "0kd//z/+/////V000066AB75D00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : armIsa.Hints := _decH #[
  "X6291B101220001202010017020A12220105220A0G00001H150A0A01321H0H4230000I1G02030050000000",
  "15US4JLX28P6X32GI502317US4JX1GX2ILX28P6X31H7C1116US4JLX28P6X3X1G1I6X011174J6X3USX1GX2I",
  "LX28P1H7O11B02061K23319630231032852201120B1D221292210343512030234102214A2213BA6064696A",
  "6H6B616161666ZdWdWWWWXqaawL0YWWWWWWWWmWWWWW00XWWWWWbaWeeXWWW00ZZXZWWZWWWnnu00lyl////nt",
  "/lly///V000646AB700"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_init_ctx : armIsa.Hints := _decH #[
  "X91A12110A15030J080J0703070A190A1B0B081B090819051B0A0B080G0727173720601205101205082030",
  "01000100000000A5GJ917240J70500003F606V6qgWgrgogWWmnYaWWeK0oWWWWWWWaWWWWWW00gXWWWWWWWWY",
  "YWWnaYo10YWe00X////Zz////////hxtkzngxT000026A00"]
@[expose] def ext_fd_init_ctx : List (SigEntry × Nat) :=
  [(("fd_parse_aig_hdr", [i64, i32], [.bool]), 80),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 0)]

@[expose] def hint_cec_build_aiger_step_miter : armIsa.Hints := _decH #[
  "22A7020010001000000001120610mWWW00Xaof002000/////R00001600"]
@[expose] def ext_cec_build_aiger_step_miter : List (SigEntry × Nat) :=
  [(("fd_init_ctx", [i64], [i64]), 128),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd_emit_ands", [i64, i32], [.bool]), 112),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger_pair : armIsa.Hints := _decH #[
  "C3A1G1J1A030D0D0J0J08090J20010001000000001643003136B60606062606K000XWq10gW00Z/ystT0002",
  "26A00"]
@[expose] def ext_cec_check_aiger_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger_step_miter", [i64], [i64]), 144),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

@[expose] def hints : List armIsa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd_parse_aig_hdr, hint_fd_remap_gold_lit,
    hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs, hint_fd_emit_ands,
    hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables, hint_fd_emit_po_pairs,
    hint_fd_emit_latch_pairs, hint_fd_init_ctx, hint_cec_build_aiger_step_miter,
    hint_cec_check_aiger_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor
