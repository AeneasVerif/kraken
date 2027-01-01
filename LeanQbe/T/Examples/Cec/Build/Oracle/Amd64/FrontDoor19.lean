module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor19

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rax, Reg64.rbx, Reg64.rsi, Reg64.rcx, Reg64.r14, Reg64.r12, Reg64.rdi,
  Reg64.rbp, Reg64.r15, Reg64.r13, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rsi), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.flag CondCode.nz), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.flag CondCode.z), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.r14), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64), (.slot 4 .w64), (.slot 2 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : x64Isa.Hints := _decH #["1100000000000030000000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : x64Isa.Hints := _decH #[
  "A2000100000100000110100416464636ee80000000d//V0000000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : x64Isa.Hints := _decH #[
  "43201020320020400220000000172001000009040Z/50000000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : x64Isa.Hints := _decH #["3452604100204002000C000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : x64Isa.Hints := _decH #[
  "G324005020700000007080405050239073003047003000347800340251433478203400G0mWXa00mgmWo10m",
  "W00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : x64Isa.Hints := _decH #[
  "G354004000A0A01010A0819070205050820030480030025B43348720341020230mWG0mWW00XYfWW10dW00X",
  "zxb//T00001200"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : x64Isa.Hints := _decH #[
  "7B90CB90C0D060E300304C0034324B5F2GC2022034B5F7H4GDEC344E30830405006302754084050A205000",
  "0eamY80aWWW0000l/o//lV0001626598A00"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_hdr_field : x64Isa.Hints := _decH #[
  "010030470034106300063027000aofaofaI00000Z///////V000122600"]
@[expose] def ext_fd19_hdr_field : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_parse_hdr : x64Isa.Hints := _decH #[
  "G291B0B191F1FX3605000103010301060950010001000000000000000024G5E1B2210134G5EAB1F3210H04",
  "093057T230452314523245233452344020345224002271022B212244622101221132213622101221132213",
  "0rgorgWWWWWWWWWWWam40aofaofaoWW00qWqWWWWWWWWWa10ZeWWWWWWWWWWW00d/////+mWt/////////tT00",
  "054265900"]
@[expose] def ext_fd19_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_fd19_skip_lits : x64Isa.Hints := _decH #[
  "6563225522G022002040020447C4B5F8E24G482010809B084063027000XYYWmI0meYY1000X+llxxT000052",
  "659800"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : x64Isa.Hints := _decH #[
  "7465E058C0E0G02200304E0030337D4B5F34GE31323060A406302732094A2084000mfWaI0eWXW10XWWW00d",
  "d/z/T0000626598A00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_skip_props : x64Isa.Hints := _decH #[
  "H291B0B191F1F191D1D191C1C1C0C37D72970010001000000000000000024G5E1B2210134G5EAB1F321014",
  "4G5EABGF1D4210154G5EABGFMD1C5211304093057X520A0820A00YeWWWWWfXaam40naoemWWWWW00YWWWWWW",
  "eXWa10YWWWWW00Z/x//////lz/tT0000626598A00"]
@[expose] def ext_fd19_skip_props : List (SigEntry × Nat) :=
  [(("fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64)]

@[expose] def hint_fd_remap_gold_lit : x64Isa.Hints := _decH #[
  "L27001429050405110104070707071401340709071020010001101701711111020130keWeXK000Yg00cWkW",
  "W00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : x64Isa.Hints := _decH #[
  "P2700142905010514042401070707110407371401340709071020010001101701711111020130kfumceXK0",
  "00Yg00cWwZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : x64Isa.Hints := _decH #[
  "X7291B0B191E1E191414191010191717191D1D1D0D0917171006620520090656060000062G2G0219D00100",
  "01000000000000000024F511B221013AB4F511E341014ABGE4F5I14481015M4ABGE4F5I105G1116M4ABGE4",
  "F5IS01H6XG1117M4ABGE4F5IX2HS01D7ZG1118M4ABGEXAD4F5IX2HS01J8d810124F5I14221008XHKABGEXA",
  "D4L5IX2HXGJ34GC8Z9364AXHKABGEXAD4L5IX2HXKGXOFXGJ24CAl922C02067F2333I230422304E23142231",
  "44434132612064F2084A224482211322620amWiWWWWXmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYWaa",
  "mWqbWeWmWmYWeXWa10aZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT0005626598A00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : x64Isa.Hints := _decH #[
  "Q291G0G191E1E191414191D1D191C1C1C0C09101016522F2F0219B0010001000000000000000024B511G22",
  "10134B51AG1E3210144B5LAGGE14421015M44B5LAGGE1D541116M44B5LSDAGGE1C6C1117M44B5LSDAGGEX4",
  "C1H7YC10124B5L142210074J5LSDXAHAGGEX4C24F7Y622802027F2323S2301223013231212024922103222",
  "10YeWiWWYeYefXaam40aWmmWWWWWWWWW00YYWYWmYWYWeXWa10aWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT00036",
  "26598A00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : x64Isa.Hints := _decH #[
  "X9291E0E191C1C1914141910101917171913132808091303031800000D062F0F39020F32016B1F0F0B02E0",
  "010001000000000000000024G511E2210134GAE511C3410144GAEGC5114481015M44GAEGC51105G1116M44",
  "GAEGC51S0176XG1117M44GAEGC51S0X271K7ZG1119M44GAEGCX8K51S0X27XB8139dG10124GXLD1L2010084",
  "GXLDAEGCXK0XKIX8KXIM24B8ZG226AY2L4GXLDAEGCXKIX8KXOBXIMY0F1HAt0111AY2L4GXLDAEGCXKIX8KXO",
  "BY8HXIM1JAl011D02057XA234722347H23200433135BG23201230112301223111231122215D2212222120X",
  "aWWeWWWWWWWaaoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10eWWWWYWmmWWWWWWWWW00",
  "X//+l//+/Z/t/z/+/x/lz/tT0006626598A00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : x64Isa.Hints := _decH #[
  "XI391D0216031603360321010707000007060C163B030319090900150G0G0G0F2B01023101010D163G1F1F",
  "250506050G02600690010001000000000000000634EMJ9D31LI3231044EX0CMJ9D3FGB4437154EX0CMJ9DX",
  "5B2FG5K2354MJ4EXRIXQL04100054EXVHMJXRIXQL3GDC543737Y8B4EXVHMJXRIXQLY2G07Y900A02097R231",
  "186110321331S43263359230A2227012021L224212203122110rZmYqWWWeeaWWWXWWWmWeiWWJ0aWmWWWXWW",
  "WWWWWWWWWW00eWWWYYgmWeWmWYbeXYWWmeo40eXuWWWWXmXxWWWW00X//l///vxg//l+d/xmlzv/+/kuN00046",
  "26598A00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : x64Isa.Hints := _decH #[
  "XV200011010F17070F14041707041B0B1707070907050808050G0G080G0E0E00000C100000000001010D0B",
  "01010808080808081B020A020E0F14173C1C1D1110200100010000000003Y462626ofaramXWWWaWWWYeoa9",
  "000XaWWWWWYaWWWW00mlsxnrfmeYWm00d//////yt/////vq////V0000626598A00"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : x64Isa.Hints := _decH #[
  "XS2C1706102007022E291D1D10062F03031909091707040707000740000000000G1F00021000001D16131F",
  "351F1G1G1E2F12260707151027070707001280000000024B6C172011024B6C102011334B6COH10301105JE",
  "4BQD6COH2GF502316JE4BQD6COHVF1G6X011434B6CY2D1F3011324BJE102011402027Q230AXQ2061E20910",
  "XWiYWufmebmYmWWZamWmWWgpeXm50aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG",
  "0ZaWeWWmeWmWcWXuWWeWWWWWWWm00Xv//tz+l//l/t/n/////mlz/t+d+V0001626598A00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : x64Isa.Hints := _decH #[
  "S2F03031103110F111C1D0E0E0000000E26011F01251F1G211G111F1220000000044BKDICQE1F401110202",
  "70eejWmWiWqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXmWWW00kl//z/+/////V0000626598A00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : x64Isa.Hints := _decH #[
  "X520171D0D1707070D10001D20091C2C16390B03031G16090900311G011B201E1G0G0E1B120D5000000015",
  "UC4FLD8J6I2BE502317UC4FX1BX2ELD8J6I1G7C1116UC4FLD8J6IX1B1E6X011174F6IUCX1BX2ELD8J117O1",
  "19020677231442331P2051D2243120317224102303323210mYcWdWWWabqjaaL0YWWWWWYWWmWWWWW00XWWWW",
  "WbaWeeXWWW00YYWZWWZWWWnXm00ly/////nt/lly///V0004626598A00"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd19_latch_rst : x64Isa.Hints := _decH #[
  "B92052109065909000000091003047003430A30C32B314063027G2304222400i00fWW20abWbX80ZmWWW00d",
  "/tn/nzF000322600"]
@[expose] def ext_fd19_latch_rst : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_scan_gold_resets : x64Isa.Hints := _decH #[
  "E1F1G141D1E1C0C0C1006355B2B024001000100000000000000026BDJH5F7GDEHC24B6XH223I230122210A",
  "22100ZWWWerA0XWaWoWW00mWaXWW00XWWWYW00X+l/tz//V0001626598A00"]
@[expose] def ext_fd19_scan_gold_resets : List (SigEntry × Nat) :=
  [(("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48)]

@[expose] def hint_fd19_check_resets : x64Isa.Hints := _decH #[
  "U3C1D1G101710000014101006690B030310190906044505000F0606060B026001000100000000000000019",
  "PK4E7C9DF7FHJJDLLI2GB9dG222BUGPK4E7C9DFHJJDLSBVFLI10B/0111AUGLIPK4E7C9DFHJJDLSB0A+0006",
  "02097D2321523115634133030414064050P22430ZuWWXWYqgr80mWWWWXWWaeWWWW20eemeqWrWYWeWWW00uW",
  "WuWWXWW00/dk/at+X/x/l///V0005626598A00"]
@[expose] def ext_fd19_check_resets : List (SigEntry × Nat) :=
  [(("fd19_scan_gold_resets", [i64], [.bool]), 112),
   (("fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32]), 48),
   (("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd19_init_ctx : x64Isa.Hints := _decH #[
  "X61910170916020B020B040204091109180802180102110618090802142414342480061026053030010001",
  "00000000A5GB977043J4050001Z620710XqkWgrgogeWmnYaWWeK0oWWWWWWWaWWWWWW00gXWWWWWWWWYYWWna",
  "Yo10YWW00l////Zz////////hxtkzngxT00001200"]
@[expose] def ext_fd19_init_ctx : List (SigEntry × Nat) :=
  [(("fd19_parse_hdr", [i64, i32], [.bool]), 144),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 56),
   (("fd19_check_resets", [i64], [.bool]), 208)]

@[expose] def hint_cec_build_aiger19_step_miter : x64Isa.Hints := _decH #[
  "2299020010001000000001120210XWWWWW00Yfaof002000X//////R00001200"]
@[expose] def ext_cec_build_aiger19_step_miter : List (SigEntry × Nat) :=
  [(("fd19_init_ctx", [i64], [i64]), 224),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd19_skip_props", [i64, i32], [.bool]), 160),
   (("fd_emit_ands", [i64, i32], [.bool]), 120),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger19_pair : x64Isa.Hints := _decH #[
  "9391F1B190A0A05080B20010001000000001643103030K000Ya10m00Z/vtT000222600"]
@[expose] def ext_cec_check_aiger19_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger19_step_miter", [i64], [i64]), 240),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2072)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd19_hdr_tail, hint_fd19_hdr_field,
    hint_fd19_parse_hdr, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_fd19_skip_props,
    hint_fd_remap_gold_lit, hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs,
    hint_fd_emit_ands, hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables,
    hint_fd_emit_po_pairs, hint_fd_emit_latch_pairs, hint_fd19_latch_rst,
    hint_fd19_scan_gold_resets, hint_fd19_check_resets, hint_fd19_init_ctx,
    hint_cec_build_aiger19_step_miter, hint_cec_check_aiger19_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2072)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor19
