module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X29)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 3 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : armIsa.Hints := _decH #[
  "E1000110112021303010002000303000f400000XgW00d//V0000000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : armIsa.Hints := _decH #[
  "A2101110101110101100000706063606360636ee800000mmG0d//V0000000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : armIsa.Hints := _decH #[
  "434000403200230002200000001720012262600009040Z/50000000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : armIsa.Hints := _decH #["445130601100231002001664000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : armIsa.Hints := _decH #[
  "G37420804090202020901000808073A09300330900340030910034025B43309120341040200034E6160606",
  "G0mWXa00mgmWo10mW00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : armIsa.Hints := _decH #[
  "G354100010B0B0C0C0B091A020405080920033090034025D43309220341040400033661686mWG0mWW00XYf",
  "WW10dW00Xzxb//T0000000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : armIsa.Hints := _decH #[
  "7BA0EBA0E0F0G06300330E0034324H5I2JE2022034H5I7K4JGFE344E308056073080091540A3070A20701L",
  "600mamY80eWWW0000l/c//lV00007987BAC500"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_hdr_field : armIsa.Hints := _decH #[
  "010033010034106303080091000aofaofaI00000Z///////V000129800"]
@[expose] def ext_fd19_hdr_field : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_parse_hdr : armIsa.Hints := _decH #[
  "G2A1H0H1A1I1IX360802090B090B09060A500130010000000000000000243501H2210134L5MAH1I3210G84",
  "301310L232352333523435235352363020633223222213022D41223632261242622E052215642622E05221",
  "52Y0616rgorgWWWWWWWWWWWam40aofaofaoWW00qWqWWWWWWWWWa10ZeWWWWWWWWWWW00d/////+mWt///////",
  "//tT000729800"]
@[expose] def ext_fd19_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_skip_lits : armIsa.Hints := _decH #[
  "6563428542J072002300020447E4H5I8F20J48201080BE0A60800911N600XYYWmI0meYY1000X+llxxT0000",
  "5987BA00"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : armIsa.Hints := _decH #[
  "7465F088E0F0J07200331F0030337G4H5I31JF31325060C6080091340B303022030740A3030220302L6060",
  "0mfWaI0eWXW10XWWW00dd/z/T00006987BAC00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_skip_props : armIsa.Hints := _decH #[
  "H2A1H0H1A1I1I1A11111A1E1E1E0E32D12A70013001000000000000000024J5F1H2210134J5FAH1I321014",
  "4J5FAHGI114210154J5FAHGIM11E52115040B0071X023030206352300823001X06YeWWWWWfXaam40naoemW",
  "WWWW00YWWWWWWeXWa10YWWWWW00Z/x//////lz/tT00015987BA00"]
@[expose] def ext_fd19_skip_props : List (SigEntry × Nat) :=
  [(("fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64)]

@[expose] def hint_fd_remap_gold_lit : armIsa.Hints := _decH #[
  "M210012190A05020513030201030303130233010A031320013001101701311110716864606060666keWeWK",
  "000Yg00dWkWW00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : armIsa.Hints := _decH #[
  "R210012190A050905120213030901030313020133130233010A031320013001101701311110A1686462606",
  "0606460676kfumYeWK000Yg00dW+ZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : armIsa.Hints := _decH #[
  "X72A1F0F1A1J1J1A11111A13131A1K1K1A1G1G1G0G0A1N1N1306640512010A0656060303065I071AD00130",
  "01000000000000000024O5P1F221013AF4O5P1J341014AFGJ4O5P11481015M1AFGJ4O5P135G1116M1AFGJ4",
  "O5PS31K6XG1117M1AFGJ4O5PX2KS31G7ZG1118M1AFGJXAG4O5PX2KS31N8d810124O5P11221008XHLAFGJXA",
  "G4O5PX2KXGN31IE8Z9364AXHLAFGJXAG4O5PX2KXKIXOHXGN21EAl9226040F00G1XQ230134093030F20A322",
  "030722005XG686D6I696amWkWWWWWmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYWaamWqbWeWmWmYWeXW",
  "a10cZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT0001A987BAC5HGF00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : armIsa.Hints := _decH #[
  "P2A1J0J1A1F1F1A11111A1G1G1A1E1E1E0E0A1K1K16545I071AB0013001000000000000000024N5O1J2210",
  "134N5OAJ1F3210144N5OAJGF11421015M14N5OAJGF1G541116M14N5OSGAJGF1E6C1117M14N5OSGAJGFX4E1",
  "K7YC10124N5O112210074N5OSGXAKAJGFX4E21I7Y6223040G00H1XL2093420302X86O6YeWkWWYeYefXaam4",
  "0aWmmWWWWWWWWW00YYWYWmYWYWeXWa10cWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT00009987BAC5HG00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : armIsa.Hints := _decH #[
  "X82A1F0F1A1E1E1A1O1O1A1P1P1A13131A1Q1Q29090A120202190P0P0G062I0I3A040I34008I0I0H07E001",
  "3001000000000000000024J501F2210134JAF501E3410144JAFGE501O481015MO4JAFGE501P5G1116MO4JA",
  "FGE50SP136XG1117MO4JAFGE50SPX231Q7ZG1119MO4JAFGEX8Q50SPX23XB9129dG10124JXLG1O2010074JX",
  "LGAFGEXKPX8QXIL2OH7XG226AY2O4JXLGAFGEXKPX8QXOHXILY0I1KAt0111AY2O4JXLGAFGEXKPX8QXOHY8KX",
  "IL1NAl011802071XU230ED20G06205112051220H1120H122210AXH6860606568656C61616XaWWiWWWWWWWa",
  "aoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWWWWW00X//+l//+/Z/t",
  "/z/+/x/lz/tT0001B987BAC5HGFI00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : armIsa.Hints := _decH #[
  "XN230A1E0416031603200603130202000N010101061653031A0A0A0300080J0J0J0I2H02045E0E163J0I0I",
  "1I120808060J07080J074013068001300100000000000000063MN4F9E32LM3131034F9EMN3IJH3437144F9",
  "EMNX4H2IJ4C2354MN4FXRMXQL0410005MN4FXRMXQLXVE3JGK51377020B1M20H1C6110301311T4308317E20",
  "91O220012231IB6365676069606B626161616760676168666beqWrWWWWWWauWWWWWueWWaWWH0maWWWWXWWW",
  "WWWWWWWWW00YWWWWfYgmWeWmWYbeWoWWmeo40iXuWWWWXuXzWWWW00l/x////bvg//l+d/xml+v/+/kuN00028",
  "987BAC5H00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : armIsa.Hints := _decH #[
  "XV200019090C11010C12021101021B0B1101010A01080D0D080D0D0R0D0R0R00000S100000000009090T0B",
  "09090B0B0B0B0B0B1U040V070R0C12113S1S1T191020013001000000000X1663666B606361606061606460",
  "61606160606060606060646260626266626262626ofaramXWWWaWWWYeoa9000XaWWWWWYaWWWW00mlsxnrfm",
  "eYWm00d//////yt/////vq////V0000000"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : armIsa.Hints := _decH #[
  "XT2E10064300042F130A1G230643031A0A0A100001000003003300030303030J1I03044G0G03061343081I",
  "0J0J1J4I00041306000003084000000003000480000000024H6E102011024H6E132011334H6EOG13301104",
  "JF4HOG6E2JI402315JF4HOG6EUI1J5G11434H6EY2G1I3011324HJF132011302091YL2081E20B1LC6M60696",
  "1616C606062616860656C61656A6B60626kWWeXuWXuWkWWXamWmWucneXu50aWWWYXWWWWWeWeWWWWWWWWWeX",
  "WW00YWWaXWmWWeWaWaWWWWWbeWmaWmWG0ZcWeWWuiWuWoWXuWWiWXeWWWWu00Xu//tz+d//l/t/n/////ml+/t",
  "+d+V00006987BAC00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : armIsa.Hints := _decH #[
  "U2H03031003100H101E1G0F032F0F1306001H0013081H0J0J201J101H000420000000044IKGIEQF1H40113",
  "02081XI200142001A36163636B60686A65646eiWWWauqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXuWWW0",
  "0kd//z/+/////V00006987BAC00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : armIsa.Hints := _decH #[
  "X42310131023031000010311000A1F2006200A230313160A0A003013004133030J1H0004035000000015RF",
  "4ILM8X06X12HJ502317RF4IX0HX1JLM8X06X1137C1116RF4ILM8X06X1X0H1J6X011174I6X1RFX0HX1JLM8X",
  "0107O11D020814235112330D2311V223502301040012107221302320243412010230102210A2211BA60646",
  "J606H6B616161666ZdWdWWXmXqaawL0YWWWWWYWWeWWWWW00XWWWWWbaWaaXWWW00ZZWZmWZmWWnnu00lyl///",
  "/nt/tty///V00064987B00"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd19_latch_rst : armIsa.Hints := _decH #[
  "C94051B000A065A0A0202020A1003301003490A31233E326301090020D1122214221062021123132223132",
  "262022E3396E606a00fWW20abWbX80ZmWWW00d/tn/nzF00041900"]
@[expose] def ext_fd19_latch_rst : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_scan_gold_resets : armIsa.Hints := _decH #[
  "D1I1J111G1F1E0E0E1K06388H074001300100000000000000026BGJK5I7JDFHE20H6XH2202C6K6ZmWWerA0",
  "XWaWoWW00mWaXWW00XmWWYW00X+l/tz//V00007987BAC500"]
@[expose] def ext_fd19_scan_gold_resets : List (SigEntry × Nat) :=
  [(("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48)]

@[expose] def hint_fd19_check_resets : armIsa.Hints := _decH #[
  "X43E1G1J1O1K1N0N0N131P16510A2303131A0A060H0700300808030I060H07060H07060H07500130010000",
  "0000000000018NP4F7E9GFKJNDOLL2JH8ZG222BTJNP4F7E9GFKJNDORHUILL13B/0114020B1M23013408307",
  "0R22308G6H606A6D6369676yWWWiWYqgr80mYWYWWWeWWYaWWWW20fXaXagWarWXWaWWW00kWWWyWWXWW00X/b",
  "ytyoh/oX/z/t///V0001A987BAC5HGF00"]
@[expose] def ext_fd19_check_resets : List (SigEntry × Nat) :=
  [(("fd19_scan_gold_resets", [i64], [.bool]), 112),
   (("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48),
   (("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd19_init_ctx : armIsa.Hints := _decH #[
  "X91A11120A16040007000904090A1B0A1C0C041C0C041C061B0A0C040B0929193923631106131006083330",
  "01300100000000A5G0927143J9050004XL2312P230062200J22217D62606B646B656gbWbgrfbWWaaaaeWWe",
  "K0fWWWWWWWXWWWWWWW00bWmWWWWWWWamnXXYeoo10YWWmmWaWW00d////n+////////m+yazxYgxT0002000"]
@[expose] def ext_fd19_init_ctx : List (SigEntry × Nat) :=
  [(("fd19_parse_hdr", [i64, i32], [.bool]), 144),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 0),
   (("fd19_check_resets", [i64], [.bool]), 208)]

@[expose] def hint_cec_build_aiger19_step_miter : armIsa.Hints := _decH #[
  "22A9320013001000000001120910XWWWWW00Yfaof002000X//////R00001900"]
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
  "93A1D1B1A0C0C05090B20013001000000003683333203143024222012241496062606K000Ya10m00Z/vtT0",
  "004000"]
@[expose] def ext_cec_check_aiger19_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger19_step_miter", [i64], [i64]), 256),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

@[expose] def hints : List armIsa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd19_hdr_tail, hint_fd19_hdr_field,
    hint_fd19_parse_hdr, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_fd19_skip_props,
    hint_fd_remap_gold_lit, hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs,
    hint_fd_emit_ands, hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables,
    hint_fd_emit_po_pairs, hint_fd_emit_latch_pairs, hint_fd19_latch_rst,
    hint_fd19_scan_gold_resets, hint_fd19_check_resets, hint_fd19_init_ctx,
    hint_cec_build_aiger19_step_miter, hint_cec_check_aiger19_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19
