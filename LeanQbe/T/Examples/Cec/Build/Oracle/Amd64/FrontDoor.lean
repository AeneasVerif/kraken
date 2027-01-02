module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rax, Reg64.rbx, Reg64.rsi, Reg64.r15, Reg64.r14, Reg64.rdi, Reg64.rcx,
  Reg64.r8, Reg64.r12, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rsi), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.flag CondCode.nz), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.flag CondCode.z), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r14),
  (.gpr Reg64.r15), (.gpr Reg64.r13), (.slot 3 .w64), (.slot 0 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.gpr Reg64.rbp), (.slot 5 .w64)]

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

@[expose] def hint_fd_parse_aig_hdr : x64Isa.Hints := _decH #[
  "F291B0B191C1CX25000103010301060950010001000000000000000024D5E1B2210134D5EAB1C3210G0404",
  "3056T230752317523275233752347422700226102282122746221012211322136221012211322130bgqrgm",
  "WWWWWWWWWWam40aofaofaoWW00bWaWWWWWWWWWa10wWWWWWWWWWWW00//////qWd/////////tT00054295400"]
@[expose] def ext_fd_parse_aig_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd_remap_gold_lit : x64Isa.Hints := _decH #[
  "L27001429050405110104070707071401340709071020010001101701711111020130keWeXK000Yg00cWkW",
  "W00dx///uZV0000000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : x64Isa.Hints := _decH #[
  "P2700142905010514042401070707110407371401340709071020010001101701711111020130kfumceXK0",
  "00Yg00cWwZmWW00dx/////uZV0000000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : x64Isa.Hints := _decH #[
  "X7291B0B191E1E191414191010191717191F1F1F0F0917171006620520090656060000062D2D0219D00100",
  "01000000000000000024C511B221013AB4C511E341014ABGE4C5G14481015M4ABGE4C5G105G1116M4ABGE4",
  "C5GS01H6XG1117M4ABGE4C5GX2HS01F7ZG1118M4ABGEXAF4C5GX2HS01I8d810124C5G14221008XHJABGEXA",
  "F4K5GX2HXGI34DL8Z9364AXHJABGEXAF4K5GX2HXKDXOCXGI24LAl922C02096F2333I230722307E23172231",
  "74434132912097F20A7A227482211322920amWiWWWWXmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYWaa",
  "mWqbWeWmWmYWeXWa10aZWWWWWWWWaWWWWWWWW00d/tv/to/+dr/l+/+/x/lz/tT000562954AB00"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : x64Isa.Hints := _decH #[
  "Q291D0D191E1E191414191F1F191L1L1L0L09101016522C2C0219B0010001000000000000000024B511D22",
  "10134B51AD1E3210144B5KADGE14421015M44B5KADGE1F541116M44B5KSFADGE1L6C1117M44B5KSFADGEX4",
  "L1H7YC10124B5K142210074I5KSFXAHADGEX4L24C7Y622802026F2323S2301223013231212027922103222",
  "10YeWiWWYeYefXaam40aWmmWWWWWWWWW00YYWYWmYWYWeXWa10aWWWWmWWWWWW00Z/xv/x+/x/x/lz/tT00036",
  "2954AB00"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : x64Isa.Hints := _decH #[
  "X9291E0E191L1L1914141910101917171913132808091303031800000F062C0C39020C32016B1C0C0B02E0",
  "010001000000000000000024D511E2210134DAE511L3410144DAEGL5114481015M44DAEGL51105G1116M44",
  "DAEGL51S0176XG1117M44DAEGL51S0X271J7ZG1119M44DAEGLX8J51S0X27XB8139dG10124DXLF1K2010084",
  "DXLFAEGLXK0XKGX8JXIM24B8ZG226AY2K4DXLFAEGLXKGX8JXOBXIMY0C1HAt0111AY2K4DXLFAEGLXKGX8JXO",
  "BY8HXIM1IAl011D02056XA234622346H232004331358G23201230112301223111231122215D2212222120X",
  "aWWeWWWWWWWaaoYefXaam40XWWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10eWWWWYWmmWWWWWWWWW00",
  "X//+l//+/Z/t/z/+/x/lz/tT000662954AB00"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : x64Isa.Hints := _decH #[
  "XI391F0216031603360321010707000007060L163B030319090900150D0D0D0C2B01023101010F163D1C1C",
  "250506050D02600690010001000000000000000634EMI9F31KG3231044EX0LMI9F3CDB4437154EX0LMI9FX",
  "5B2CD5K2354MI4EXRGXQK04100054EXVHMIXRGXQK3DFL543737Y8B4EXVHMIXRGXQKY2D07Y900A02046R231",
  "186110321331S43293359230B2226012021L227212203122110rZmYqWWWeeaWWWXWWWmWeiWWJ0aWmWWWXWW",
  "WWWWWWWWWW00eWWWYYgmWeWmWYbeXYWWmeo40eXuWWWWXmXxWWWW00X//l///vxg//l+d/xmlzv/+/kuN00046",
  "2954AB00"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : x64Isa.Hints := _decH #[
  "XV200011010C17070C14041707041B0B1707070907050808050D0D080D0E0E00000L100000000001010F0B",
  "01010808080808081B020A020E0C14173L1L1F1110200100010000000003Y462626ofaramXWWWaWWWYeoa9",
  "000XaWWWWWYaWWWW00mlsxnrfmeYWm00d//////yt/////vq////V000062954AB00"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : x64Isa.Hints := _decH #[
  "XS2L1706102007022E291F1F10062C03031909091707040707000740000000000D1C00021000001F16131C",
  "351C1D1D1E2C12260707151027070707001280000000024B6L172011024B6L102011334B6LOH10301105JE",
  "4BQF6LOH2DC502316JE4BQF6LOHVC1D6X011434B6LY2F1C3011324BJE102011402026Q230BXQ2091E20410",
  "XWiYWufmebmYmWWZamWmWWgpeXm50aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG",
  "0ZaWeWWmeWmWcWXuWWeWWWWWWWm00Xv//tz+l//l/t/n/////mlz/t+d+V000162954AB00"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : x64Isa.Hints := _decH #[
  "S2C03031103110C111L1F0E0E0000000E26011C01251C1D211D111C1220000000044BKFILQE1C401110202",
  "60eejWmWiWqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXmWWW00kl//z/+/////V000062954AB00"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : x64Isa.Hints := _decH #[
  "X520171F0F1707070F10001F20091L2L16390B03031D16090900311D011B201E1D0D0E1B120F5000000015",
  "UL4CLF8I6G2BE502317UL4CX1BX2ELF8I6G1D7C1116UL4CLF8I6GX1B1E6X011174C6GULX1BX2ELF8I117O1",
  "19020967231742331P2051D2273120317227102303323210mYcWdWWWabqjaaL0YWWWWWYWWmWWWWW00XWWWW",
  "WbaWeeXWWW00YYWZWWZWWWnXm00ly/////nt/lly///V000462954AB00"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_init_ctx : x64Isa.Hints := _decH #[
  "X61910170916020B020B040204091109180802180102110618090802142414342480061026052030010001",
  "00000000A5GB977043J4050001Z320610XqkWgrgogeWmnYaWWeK0oWWWWWWWaWWWWWW00gXWWWWWWWWYYWWna",
  "Yo10YWW00X////Zz////////hxtkzngxT00001200"]
@[expose] def ext_fd_init_ctx : List (SigEntry × Nat) :=
  [(("fd_parse_aig_hdr", [i64, i32], [.bool]), 80),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 56)]

@[expose] def hint_cec_build_aiger_step_miter : x64Isa.Hints := _decH #[
  "2297020010001000000001120210mWWW00Xaof002000/////R00001200"]
@[expose] def ext_cec_build_aiger_step_miter : List (SigEntry × Nat) :=
  [(("fd_init_ctx", [i64], [i64]), 112),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd_emit_ands", [i64, i32], [.bool]), 120),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger_pair : x64Isa.Hints := _decH #[
  "C391C1B19020A0A0B0B05080B20010001000000001643103030K000XWq10YW00Z/ystT000222900"]
@[expose] def ext_cec_check_aiger_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger_step_miter", [i64], [i64]), 136),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2072)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd_parse_aig_hdr, hint_fd_remap_gold_lit,
    hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs, hint_fd_emit_ands,
    hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables, hint_fd_emit_po_pairs,
    hint_fd_emit_latch_pairs, hint_fd_init_ctx, hint_cec_build_aiger_step_miter,
    hint_cec_check_aiger_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2072)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor
