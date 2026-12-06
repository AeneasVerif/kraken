module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))),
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
  (.gpr ((XRegOrSp.reg (XReg.X19)))), (.gpr ((XRegOrSp.reg (XReg.X20)))), (.slot 0 .w64),
  (.slot 1 .w64), (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 3 .w64),
  (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : armIsa.Hints := _decH #[
  "E1000110112021303010002000303000f400000XgW00d//V00000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : armIsa.Hints := _decH #[
  "A2101110101110101100000416464636ee800000mmG0d//V00000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : armIsa.Hints := _decH #[
  "4340004031002300020172001000009040X/500000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : armIsa.Hints := _decH #["4451306011002310020004000H000X+T00000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : armIsa.Hints := _decH #[
  "F671108040201010102090008080A013003301003402435B3029203403708299034001040200030G0Xa40Y",
  "YmWo20mW00Zxud+hR00000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : armIsa.Hints := _decH #[
  "F651200020B0B0C0C0B091A010408012003301003402435D309120341040400030eW80eWW00YamW20ZW00d",
  "xo//R00000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_aig_hdr : armIsa.Hints := _decH #[
  "F2A1E0E1A1F1FX2802090B090B09060A3001300100243501E2210134G5HAE1F3210F84301310L232352333",
  "5234352353523632223222213022541223632261242622705221564262270522150bgqrgmWWWWWWWWWWam4",
  "0aofaofaoWW00bWaWWWWWWWWWa10wWWWWWWWWWWW00d/////qWd/////////tT0007289"]
@[expose] def ext_fd_parse_aig_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd_remap_gold_lit : armIsa.Hints := _decH #[
  "M210012190A050205130302010303031302330A010313200130011017013111100keWeWK000Yg00YdWkWW0",
  "0dv///uZV00000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : armIsa.Hints := _decH #[
  "R210012190A0509051202130209010203130201331302330A010313200130011017013111100kfumYeWK00",
  "0Yg00YdW+ZmWW00dv/////uZV00000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : armIsa.Hints := _decH #[
  "X72A1I0I1A1J1J1A11111A13131A1K1K1A1L1L1L0L0A1M1M1306640512010A0656060303065F071AB00130",
  "010024N5O1I221013AI4N5O1J341014AIGJ4N5O11481015M1AIGJ4N5O135G1116M1AIGJ4N5OS31K6XG1117",
  "M1AIGJ4N5OX2KS31L7ZG1118M1AIGJXAL4N5OX2KS31M8d810124N5O11221008XHGAIGJXAL4N5OX2KXGM31F",
  "P8Z9324AXHGAIGJXAL4N5OX2KXKFXOEXGM212Ad9206040A00B1XQ230134083030F20C322030722000amWkW",
  "WWWWmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYWaamWqbWeWmWmYWeXWa10cZWWWWWWWWaWWWWWWWW00X",
  "/tv/to/+dr/l+/+/x/lz/tT0001A89DECFGHBA"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : armIsa.Hints := _decH #[
  "P2A1J0J1A1I1I1A11111A1L1L1A1P1P1P0P0A1K1K16545F071A900130010024M5N1J2210134M5NAJ1I3210",
  "144M5NAJGI11421015M14M5NAJGI1L541116M14M5NSLAJGI1P6C1117M14M5NSLAJGIX4P1K7YC10124M5N11",
  "2210074M5NSLXAKAJGIX4P21F7Y6223040B00H1XL2083420300YeWkWWYeYefXaam40aWmmWWWWWWWWW00YYW",
  "YWmYWYWeXWa10cWWWWmWWWWWW00/xv/x+/x/x/lz/tT0000989DECFGHB"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : armIsa.Hints := _decH #[
  "X82A1I0I1A1P1P1A11111A1O1O1A13131A1Q1Q29090A120202190O0O0L062F0F3A040F34008F0F0E07C001",
  "30010024J501I2210134JAI501P3410144JAIGP5011481015M14JAIGP501O5G1116M14JAIGP50SO136XG11",
  "17M14JAIGP50SOX231Q7ZG1119M14JAIGPX8Q50SOX23XB9129dG10124JXLL1N2010074JXLLAIGPXKOX8QXI",
  "G21E7XG226AY2N4JXLLAIGPXKOX8QXOEXIGY0F1KAt0101AY2N4JXLLAIGPXKOX8QXOEY8KXIG1MAd0108020D",
  "1XU2307D20B0620G1120G1220H1120H1222100XaWWiWWWWWWWaaoYefXaam40XWWWWaWmWWWWWWWWWWWW00mW",
  "WWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWWWWW00l/+l//+/Z/t/z/+/x/lz/tT0001B89DECFGHBAI"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : armIsa.Hints := _decH #[
  "XP230A1K041603160320060313020200000M0100060P163E03031A0A0A030008010101002E02043202020K",
  "165F1F120808060J07080J0740130660013001063MM4I9K32GH3031044IX0PMM9K3FJE4037154IX0PMM9KX",
  "5E2015G2354MM4IXRHXQG0400005MM4IXRHXQGXVK3JLP50357020E1M20H1D6110301311S4300313E2081O2",
  "200122310beqWrWWWWWiaWWWWWWWmWWaWWH0maWWWWXWWWWWWWWWWWW00YWWWWfYgmWeWmWYbeXYWWmeo40iXu",
  "WWWWXmXxWWWW00Z/x////bvg//l+d/xmlzv/+/kuN0002889DECFGH"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : armIsa.Hints := _decH #[
  "XV200019090C11010C12021101021B0B1101010A01080D0D080D0D0R0D0R0R00000S100000000009090T0B",
  "09090B0B0B0B0B0B1U040V070R0C12113S1S1T191010013001003Y462626ofaramXWWWaWWWYeoa9000XaWW",
  "WWWYaWWWW00mlsxnrfmeYWm00Z//////yt/////vq////V00000"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : armIsa.Hints := _decH #[
  "XV2P10064300042I130A1L1L10062F03031A0A0A100001000003003300030303030J1F00041000001L0306",
  "1343083J1J4F00041306000003084000000003000480000000024E6P102011024E6P132011334E6POG1030",
  "1105JI4EQL6POG2JF502316JI4EQL6POGVF1J6X011434E6PY2L1F3011324EJI132011502081Q230FXK22F0",
  "52091E20E10kWWeXuiXuWmWWXamWmWWgneXu50aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWW",
  "beXWaWmWG0ZcWeWWuiWuWcWXuWWiWWmWWWWu00Xu//tz+d//l/t/n/////mlz/t+d+V0001689DECF"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : armIsa.Hints := _decH #[
  "U2E03031003100E101P1L0I0I0303030I1306001E0013083J201J101E000420000000044FKLIPQI1E40113",
  "02091XI2001420010ejmWWaWqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXmWWW00kd//z/+/////V000068",
  "9DECF"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : armIsa.Hints := _decH #[
  "X62310130310000003102311000A1I2I0006200A0E030313160A0A003013004133030J1E00040350000000",
  "15UI4FLH8X06X12EJ502317UI4FX1EX2JLH8X06X1137C1016UI4FLH8X06X1X1E1J6X011174F6X1UIX1EX2J",
  "LH8X0107O11D020914235122330C2311V223502301040012107221302320243412010230102210A22110Zd",
  "WdWWWWXqbqaL0YWWWWWYWWmWWWWW00XWWWWWbaWeeXWWW00ZZWZmWZWWWnnm00lyl////nt/lly///V0006489",
  "DE"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_init_ctx : armIsa.Hints := _decH #[
  "XM1A11120A16040007000904090A1B0A1C0C041C0C041C061B0A0C040B090C09090C090C09190C13090303",
  "230301010603030000060823200130010A5G0927143J9050004XL2312P230052200H22210YaWWWWaaaaeWW",
  "eK0fWWWWWWWXWWWWWWW00bWmWWWWWWWamnXXYeoo10YWWmmWaWW00l///n+////////m+yazxYgxT00020"]
@[expose] def ext_fd_init_ctx : List (SigEntry × Nat) :=
  [(("fd_parse_aig_hdr", [i64, i32], [.bool]), 80),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 0)]

@[expose] def hint_cec_build_aiger_step_miter : armIsa.Hints := _decH #[
  "22A731001300101120810mWWW00Xaof002000l////R000018"]
@[expose] def ext_cec_build_aiger_step_miter : List (SigEntry × Nat) :=
  [(("fd_init_ctx", [i64], [i64]), 128),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd_emit_ands", [i64, i32], [.bool]), 112),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger_pair : armIsa.Hints := _decH #[
  "93A1D1B1A0C0C05090B10013001036833332031430242220122410K000Ya10m00X/vtT00040"]
@[expose] def ext_cec_check_aiger_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger_step_miter", [i64], [i64]), 144),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

@[expose] def hints : List armIsa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd_parse_aig_hdr, hint_fd_remap_gold_lit,
    hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs, hint_fd_emit_ands,
    hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables, hint_fd_emit_po_pairs,
    hint_fd_emit_latch_pairs, hint_fd_init_ctx, hint_cec_build_aiger_step_miter,
    hint_cec_check_aiger_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor
