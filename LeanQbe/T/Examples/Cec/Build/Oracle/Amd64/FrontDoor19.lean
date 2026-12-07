module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor19

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rax), (Reg64.rbx), (Reg64.rsi), (Reg64.rcx), (Reg64.r14), (Reg64.r12),
  (Reg64.rdi), (Reg64.rbp), (Reg64.r15), (Reg64.r13), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.c)), (.gpr (Reg64.rdi)), (.flag (CondCode.nc)), (.flag (CondCode.nz)),
  (.gpr (Reg64.r8)), (.flag (CondCode.z)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.r15)), (.gpr (Reg64.r13)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r14)), (.slot 0 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 4 .w64),
  (.slot 2 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : x64Isa.Hints := _decH #[
  "E1000110112021303010002000300000f400000XgW00d//V0000000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : x64Isa.Hints := _decH #[
  "A2000100000100000130300416464636ee80000000d//V0000000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : x64Isa.Hints := _decH #[
  "43403040520020200220000000172001000009040Z/50000000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : x64Isa.Hints := _decH #["3462702100202002000C000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : x64Isa.Hints := _decH #[
  "G344006040100000001080206060439013003021003000321800340253453218203400G0mWXa00mgmWo10m",
  "W00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : x64Isa.Hints := _decH #[
  "G364002000A0A03030A0819010406060820030280030025B45328120341020230mWG0mWW00XYfWW10cW00X",
  "zxb//T00001200"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : x64Isa.Hints := _decH #[
  "7B90CB90C0D0E07300302C0034324B5F2GC2022034B5F7H4GEDC344E30830405006302754084050A205000",
  "0mamY80eWWW0000l/c//lV0001626598A00"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_hdr_field : x64Isa.Hints := _decH #[
  "010030210034106300063027000aofaofaI00000Z///////V000122600"]
@[expose] def ext_fd19_hdr_field : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_parse_hdr : x64Isa.Hints := _decH #[
  "G291B0B191F1FX3706000305030503070950010001000000000000000024G5D1B2210134G5DAB1F3210H04",
  "093057T230452314523245233452344020345224002271022B212244622101221132213622101221132213",
  "0rgorgWWWWWWWWWWWam40aofaofaoWW00qWqWWWWWWWWWa10ZeWWWWWWWWWWW00d/////+mWt/////////tT00",
  "054265900"]
@[expose] def ext_fd19_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_skip_lits : x64Isa.Hints := _decH #[
  "6573426542G042002020020447C4B5F8D22G482010809B084063027000XYYWmI0meYY1000X+llxxT000052",
  "659800"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : x64Isa.Hints := _decH #[
  "7475D068C0D0G04200302D0030337E4B5F32GD31323060A406302732094A2084000mfWaI0eWXW10XWWW00d",
  "d/z/T0000626598A00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_skip_props : x64Isa.Hints := _decH #[
  "H291B0B191F1F191212191C1C1C0C31D12970010001000000000000000024G5D1B2210134G5DAB1F321014",
  "4G5DABGF124210154G5DABGFM21C5211404093057X0230062300823000YeWWWWWfXaam40naoemWWWWW00YW",
  "WWWWWeXWa10YWWWWW00Z/x//////lz/tT000152659800"]
@[expose] def ext_fd19_skip_props : List (SigEntry × Nat) :=
  [(("fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64)]

@[expose] def hint_fd_remap_gold_lit : x64Isa.Hints := _decH #[
  "L21001229060206130302010101011203320109011020010001101701111111020130keWeXK000Yg00dWkW",
  "W00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : x64Isa.Hints := _decH #[
  "P2100122906030612022203010101130201311203320109011020010001101701111111020130kfumceXK0",
  "00Yg00dW+ZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : x64Isa.Hints := _decH #[
  "X7291B0B191D1D191212191010191111191E1E1E0E0911111007640620090757070000072G2G0419D00100",
  "01000000000000000024F531B221013AB4F531D341014ABGD4F5I12481015M2ABGD4F5I105G1116M2ABGD4",
  "F5IS01H6XG1117M2ABGD4F5IX2HS01E7ZG1118M2ABGDXAE4F5IX2HS01J8d810124F5I12221008XHKABGDXA",
  "E4L5IX2HXGJ32GC8Z9364AXHKABGDXAE4L5IX2HXKGXOFXGJ22CAl922D02067F2333I230422304E23142231",
  "4223411232612064F2084A224482211322620amWiWWWWXmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYW",
  "aamWqbWeWmWmYWeXWa10cZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT0005626598A00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : x64Isa.Hints := _decH #[
  "Q291G0G191D1D191212191E1E191C1C1C0C09101017542F2F0419B0010001000000000000000024B531G22",
  "10134B53AG1D3210144B5LAGGD12421015M24B5LAGGD1E541116M24B5LSEAGGD1C6C1117M24B5LSEAGGDX4",
  "C1H7YC10124B5L122210074J5LSEXAHAGGDX4C22F7Y622802027F2323S2301223013231212024922103222",
  "10YeWiWWYeYefXaam40aWmmWWWWWWWWW00YYWYWmYWYWeXWa10cWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT00036",
  "26598A00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : x64Isa.Hints := _decH #[
  "X9291D0D191C1C1912121910101911111915152808091505051800000E072F0F39040F34036B1F0F0B04E0",
  "010001000000000000000024G531D2210134GAD531C3410144GADGC5312481015M24GADGC53105G1116M24",
  "GADGC53S0116XG1117M24GADGC53S0X211K7ZG1119M24GADGCX8K53S0X21XB8159dG10124GXLE1L2010084",
  "GXLEADGCXK0XKIX8KXIM22B8ZG226AY2L4GXLEADGCXKIX8KXOBXIMY0F13At0111AY2L4GXLEADGCXKIX8KXO",
  "BY8HXIM10Al011E02057XA234722347G433135B02320H2320120311203112303123033224502311C221222",
  "2120XaWWeWWWWWWWaaoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWW",
  "WWW00X//+l//+/Z/t/z/+/x/lz/tT0006626598A00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : x64Isa.Hints := _decH #[
  "XK391E0417051705370523030101000001070C173B050519090900160D0D0D0F2B03043303030E173D1F1F",
  "2606070D04060D0460078001000100000000000000063MJ4G9E33LI3131044GX0CMJ9E3FDB4437154GX0CM",
  "J9EX5B2FD5K2354MJ4GXRIXQL0410005MJ4GXRIXQLXVH3DEC5137A02057R231186110321331S4326339923",
  "0A2227012021O224212203122110beyWrWWWWeeaWWWXWWWmWeiWWJ0maWWWWXWWWWWWWWWWWW00YWWWWfYgmW",
  "eWmWYbeXYWWmeo40iXuWWWWXmXxWWWW00l/x////bvg//l+d/xmlzv/+/kuN0004626598A00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : x64Isa.Hints := _decH #[
  "XV200013030F11010F12021101021B0B1101010901060808060G0G080G0D0D00000C100000000003030E0B",
  "03030808080808081B040A040D0F12113C1C1E1310200100010000000003Y462626ofaramXWWWaWWWYeoa9",
  "000XaWWWWWYaWWWW00mlsxnrfmeYWm00d//////yt/////vq////V0000626598A00"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : x64Isa.Hints := _decH #[
  "XS2C1107102001042D291E1E10072F05051909091101020101000140000000000G1F00041000001E17151F",
  "361F1G1G1D2F14270101161021010101001480000000024B6C112011024B6C102011334B6COH10301105JD",
  "4BQE6COH2GF502316JD4BQE6COHVF1G6X011434B6CY2E1F3011324BJD102011402027Q230AXQ2061E20910",
  "XWiYWufmebmYmWWZamWmWWgpeXm50aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG",
  "0ZcWeWWuiWuWcWXuWWeWWmWWWWu00Xv//tz+l//l/t/n/////mlz/t+d+V0001626598A00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : x64Isa.Hints := _decH #[
  "S2F05051305130F131C1E0D0D0000000D27031F03261F1G231G131F1420000000044BKEICQD1F401110202",
  "70eejWmWiWqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXmWWW00kl//z/+/////V0000626598A00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : x64Isa.Hints := _decH #[
  "X5201E1C0C1101010C10001C20091D2D17390B050510170909013310031B201G15050G1B140C5000000015",
  "UD4FLC8E6I2BG502317UD4FX1BX2GLC8E6I107C1116UD4FLC8E6IX1B1G6X011174F6IUDX1BX2GLC8E137O1",
  "1802067C2331X7220302301040312108231334321307022700mYcWdWWWabqjaaL0YWWWWWYWWmWWWWW00XWW",
  "WWWbaWeeXWWW00ZZWZWWZWWWnnm00ly/////nt/lly///V0004626598A00"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd19_latch_rst : x64Isa.Hints := _decH #[
  "B94062309075909080808091003021003430A30C32B314063027G2304222400i00fWW20abWbX80ZmWWW00d",
  "/tn/nzF000322600"]
@[expose] def ext_fd19_latch_rst : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_scan_gold_resets : x64Isa.Hints := _decH #[
  "E1F1G121E1D1C0C0C1007365B2B044001000100000000000000026BEJH5F7GDDHC22B6XH223I230122210A",
  "22100ZWWWerA0XWaWoWW00mWaXWW00XmWWYW00X+l/tz//V0001626598A00"]
@[expose] def ext_fd19_scan_gold_resets : List (SigEntry × Nat) :=
  [(("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48)]

@[expose] def hint_fd19_check_resets : x64Isa.Hints := _decH #[
  "X43C1E1G101110000012101007690B0505101909070B04024606000F070B04070B04070B04500100010000",
  "0000000000019PI4D7C9EF1FHJJDLLK2GB9dG222BUGPI4D7C9EFHJJDLSBVFLK10B/011602097D232152311",
  "3633134030434064050T22440XyWWWXWYqgr80mYWYWWWeWWaeWWWW20fXaXagWarWYWeWWW00iWWWuWWXWW00",
  "X/bytyoh/oX/x/l///V0005626598A00"]
@[expose] def ext_fd19_check_resets : List (SigEntry × Nat) :=
  [(("fd19_scan_gold_resets", [i64], [.bool]), 112),
   (("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48),
   (("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd19_init_ctx : x64Isa.Hints := _decH #[
  "X51910120917040104010304030918092A042A041A0718090A040803231333238007102706303001000100",
  "000000A5G1927045J3050004XL231BP230482240H22B10wdWbgrfbWWaaiieWWeK0fWWWWWWWXWWWWWWW00bW",
  "mWWWWWWWamnXXYeoo10YWWmmWaWW00d////n+////////m+yizxYgxT0002000"]
@[expose] def ext_fd19_init_ctx : List (SigEntry × Nat) :=
  [(("fd19_parse_hdr", [i64, i32], [.bool]), 144),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 56),
   (("fd19_check_resets", [i64], [.bool]), 208)]

@[expose] def hint_cec_build_aiger19_step_miter : x64Isa.Hints := _decH #[
  "2299020010001000000001120210XWWWWW00Yfaof002000X//////R00001200"]
@[expose] def ext_cec_build_aiger19_step_miter : List (SigEntry × Nat) :=
  [(("fd19_init_ctx", [i64], [i64]), 240),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd19_skip_props", [i64, i32], [.bool]), 160),
   (("fd_emit_ands", [i64, i32], [.bool]), 120),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger19_pair : x64Isa.Hints := _decH #[
  "9391811190A0A060501200100010000000036833032331B30442240122B10K000Ya10m00Z/vtT0004000"]
@[expose] def ext_cec_check_aiger19_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger19_step_miter", [i64], [i64]), 256),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2120)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd19_hdr_tail, hint_fd19_hdr_field,
    hint_fd19_parse_hdr, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_fd19_skip_props,
    hint_fd_remap_gold_lit, hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs,
    hint_fd_emit_ands, hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables,
    hint_fd_emit_po_pairs, hint_fd_emit_latch_pairs, hint_fd19_latch_rst,
    hint_fd19_scan_gold_resets, hint_fd19_check_resets, hint_fd19_init_ctx,
    hint_cec_build_aiger19_step_miter, hint_cec_check_aiger19_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2120)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor19
