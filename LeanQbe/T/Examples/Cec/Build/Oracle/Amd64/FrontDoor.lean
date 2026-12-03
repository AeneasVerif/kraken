module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rax), (Reg64.rbx), (Reg64.rdi), (Reg64.rsi), (Reg64.r13), (Reg64.r12),
  (Reg64.rcx), (Reg64.r8), (Reg64.rbp), (Reg64.r14), (Reg64.r15)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.c)), (.gpr (Reg64.rdi)), (.flag (CondCode.nc)), (.flag (CondCode.nz)),
  (.gpr (Reg64.r8)), (.flag (CondCode.z)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.r12)), (.gpr (Reg64.r13)), (.gpr (Reg64.r15)),
  (.slot 3 .w64), (.slot 0 .w64), (.slot 1 .w64), (.slot 4 .w64), (.slot 2 .w64),
  (.gpr (Reg64.r14)), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_rd32 : x64Isa.Hints := _decH #[
  "E1000110112021303010002000300000f400000XgW00d//V00000"]
@[expose] def ext_fd_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_wr32 : x64Isa.Hints := _decH #[
  "A2000100000100000130300416464636ee80000000d//V00000"]
@[expose] def ext_fd_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_fd_rd32_at : x64Isa.Hints := _decH #[
  "4340304051002020020172001000009040X/500000"]
@[expose] def ext_fd_rd32_at : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_pch : x64Isa.Hints := _decH #["3462702100202002000C000H000X+T00000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : x64Isa.Hints := _decH #[
  "F6410060401000000010802060609013003021003002455332182034037281980340000G0Xa40YYmWo20mW",
  "00Zxud+hR00000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : x64Isa.Hints := _decH #[
  "F661102010A0A03030A08190004060820030280030024B55328020341040230340eW80eWW00YamW20ZW00d",
  "xo//R000012"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_aig_hdr : x64Isa.Hints := _decH #[
  "F291B0B191C1CX260003050305030709300100010024D5E1B2210134D5EAB1C3210G04054063T230752317",
  "523275233752347422700223102282122746221012211322136221012211322130bgqrgmWWWWWWWWWWam40",
  "aofaofaoWW00bWaWWWWWWWWWa10wWWWWWWWWWWW00d/////qWd/////////tT000542965"]
@[expose] def ext_fd_parse_aig_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd_remap_gold_lit : x64Isa.Hints := _decH #[
  "L21001229060206130302010101011203320301011020010001101701111111020140keWeXK000Yg00YdWk",
  "WW00d////uZV00000"]
@[expose] def ext_fd_remap_gold_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_remap_impl_lit : x64Isa.Hints := _decH #[
  "P2100122906030612022203010101130201311203320301011020010001101701111111020140kfumceXK0",
  "00Yg00YdW+ZmWW00d//////uZV00000"]
@[expose] def ext_fd_remap_impl_lit : List (SigEntry × Nat) := []

@[expose] def hint_fd_parse_latches : x64Isa.Hints := _decH #[
  "X7291B0B191E1E191212191010191111191F1F1F0F0911111007640620090757070000072D2D0419B00100",
  "010024C531B221013AB4C531E341014ABGE4C5G12481015M2ABGE4C5G105G1116M2ABGE4C5GS01H6XG1117",
  "M2ABGE4C5GX2HS01F7ZG1118M2ABGEXAF4C5GX2HS01I8d810124C5G12221008XHJABGEXAF4K5GX2HXGI32D",
  "L8Z9324AXHJABGEXAF4K5GX2HXKDXOCXGI221Ad920D02093F2334I230722307E2317223172234112329120",
  "97F20A7A227482211322920amWiWWWWXmWWoWoYefXaam40aWWfamWWeWWWWWWWWWWW00aYWaamWqbWeWmWmYW",
  "eXWa10cZWWWWWWWWaWWWWWWWW00X/tv/to/+dr/l+/+/x/lz/tT000562965AB"]
@[expose] def ext_fd_parse_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_parse_outs : x64Isa.Hints := _decH #[
  "Q291D0D191E1E191212191F1F191L1L1L0L09101017542C2C0419900100010024B531D2210134B53AD1E32",
  "10144B5KADGE12421015M24B5KADGE1F541116M24B5KSFADGE1L6C1117M24B5KSFADGEX4L1H7YC10124B5K",
  "122210074I5KSFXAHADGEX4L22C7Y622802023F2324S230122301323121202792210322210YeWiWWYeYefX",
  "aam40aWmmWWWWWWWWW00YYWYWmYWYWeXWa10cWWWWmWWWWWW00/xv/x+/x/x/lz/tT000362965AB"]
@[expose] def ext_fd_parse_outs : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd_emit_ands : x64Isa.Hints := _decH #[
  "X9291E0E191L1L1912121910101911111915152808091505051800000F072C0C39040C34036B1C0C0B04C0",
  "0100010024D531E2210134DAE531L3410144DAEGL5312481015M24DAEGL53105G1116M24DAEGL53S0116XG",
  "1117M24DAEGL53S0X211J7ZG1119M24DAEGLX8J53S0X21XB8159dG10124DXLF122010084DXLFAEGLXK0XKG",
  "X8JXIM22B8ZG226AY2K4DXLFAEGLXKGX8JXOBXIMY0C13At0101AY2K4DXLFAEGLXKGX8JXOBY8HXIM10Ad010",
  "B02063XA234322343G4331358I23201204112041123041230432275023110XaWWeWWWWWWWaaoYefXaam40X",
  "WWWWaWmWWWWWWWWWWWW00mWWWmgWaWXWWmYWeXWa10iWWWWYWmmWWWWWWWWW00l/+l//+/Z/t/z/+/x/lz/tT0",
  "00662965AB"]
@[expose] def ext_fd_emit_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_scan_rmap : x64Isa.Hints := _decH #[
  "XK391F0417051705370523030101000001070L173B05051909090016020202012B03043303030F173E1C1C",
  "2606070E04060E04600760010001063MI4D9F33KG3031044DX0LMI9F3CEB4037154DX0LMI9FX5B2125G235",
  "4MI4DXRGXQK0400005MI4DXRGXQKXVH3EFL5035A02063R231186110321331S43273309230B2223012021O2",
  "27212203122110beyWrWWWWeeaWWWXWWWmWeiWWJ0maWWWWXWWWWWWWWWWWW00YWWWWfYgmWeWmWYbeXYWWmeo",
  "40iXuWWWWXmXxWWWW00Z/x////bvg//l+d/xmlzv/+/kuN000462965AB"]
@[expose] def ext_fd_scan_rmap : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_setup_layout : x64Isa.Hints := _decH #[
  "XV200013030C11010C12021101021B0B1101010901060808060D0D080D0E0E00000L100000000003030F0B",
  "03030808080808081B040A040E0C12113L1L1F131010010001003Y462626ofaramXWWWaWWWYeoa9000XaWW",
  "WWWYaWWWW00mlsxnrfmeYWm00Z//////yt/////vq////V000062965AB"]
@[expose] def ext_fd_setup_layout : List (SigEntry × Nat) := []

@[expose] def hint_fd_fill_tables : x64Isa.Hints := _decH #[
  "XS2L1107102001042E291F1F10072C05051909091101020101000140000000000D1C00041000001F17151C",
  "361C1D1D1E2C14270101161021010101001480000000024B6L112011024B6L102011334B6LOH10301105JE",
  "4BQF6LOH2DC502316JE4BQF6LOHVC1D6X011434B6LY2F1C3011324BJE102011402023Q230BXQ2091E20510",
  "XWiYWufmebmYmWWZamWmWWgpeXm50aWWWYXWWWWWeWeWWWWWWWWWeXWW00YWWaXWmWWeWaWaWWWWWbeXWaWmWG",
  "0ZcWeWWuiWuWcWXuWWeWWmWWWWu00Xv//tz+l//l/t/n/////mlz/t+d+V000162965AB"]
@[expose] def ext_fd_fill_tables : List (SigEntry × Nat) := [(("fd_rd32", [i64], [i32]), 0)]

@[expose] def hint_fd_emit_po_pairs : x64Isa.Hints := _decH #[
  "S2C05051305130C131L1F0E0E0000000E27031C03261C1D231D131C1420000000044BKFILQE1C401110202",
  "30eejWmWiWqnY10XWWWWWXWWWWW00mWWXWWmWWWW00XWWWXmWWW00kl//z/+/////V000062965AB"]
@[expose] def ext_fd_emit_po_pairs : List (SigEntry × Nat) :=
  [(("fd_wr32", [i64, i32], []), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0)]

@[expose] def hint_fd_emit_latch_pairs : x64Isa.Hints := _decH #[
  "X5201F10001101010L10001L20091E2E17390B050510170909013310031B201D15050D1B140L5000000015",
  "UE4CLL8F6G2BD502317UE4CX1BX2DLL8F6G107C1016UE4CLL8F6GX1B1D6X011174C6GUEX1BX2DLL8F137O1",
  "180209342331XF220302301040412108231434321303022300mYcWdWWWabqjaaL0YWWWWWYWWmWWWWW00XWW",
  "WWWbaWeeXWWW00ZZWZWWZWWWnnm00ly/////nt/lly///V000462965AB"]
@[expose] def ext_fd_emit_latch_pairs : List (SigEntry × Nat) :=
  [(("fd_rd32", [i64], [i32]), 0),
   (("fd_remap_gold_lit", [i64, i32], [i32]), 0),
   (("fd_remap_impl_lit", [i64, i32], [i32]), 0),
   (("fd_wr32", [i64, i32], []), 0)]

@[expose] def hint_fd_init_ctx : x64Isa.Hints := _decH #[
  "X51910120917040104010304030918092A042A041A0718090A04080323133323800710270620200100010A",
  "5G1927045J3050004XL2318P230782270E22810wdWbgrfbWWaaiieWWeK0fWWWWWWWXWWWWWWW00bWmWWWWWW",
  "WamnXXYeoo10YWWmmWaWW00l///n+////////m+yizxYgxT00020"]
@[expose] def ext_fd_init_ctx : List (SigEntry × Nat) :=
  [(("fd_parse_aig_hdr", [i64, i32], [.bool]), 80),
   (("fd_scan_rmap", [i64], [.bool]), 96),
   (("fd_setup_layout", [i64], [.bool]), 56)]

@[expose] def hint_cec_build_aiger_step_miter : x64Isa.Hints := _decH #[
  "229701001000101120210mWWW00Xaof002000l////R000012"]
@[expose] def ext_cec_build_aiger_step_miter : List (SigEntry × Nat) :=
  [(("fd_init_ctx", [i64], [i64]), 128),
   (("fd_fill_tables", [i64], []), 64),
   (("fd_parse_latches", [i64, i32], [.bool]), 96),
   (("fd_parse_outs", [i64, i32], [.bool]), 80),
   (("fd_emit_ands", [i64, i32], [.bool]), 120),
   (("fd_emit_po_pairs", [i64], []), 64),
   (("fd_emit_latch_pairs", [i64], []), 96)]

@[expose] def hint_cec_check_aiger_pair : x64Isa.Hints := _decH #[
  "9391811190A0A06050110010001036833032431830742270122810K000Ya10m00X/vtT00040"]
@[expose] def ext_cec_check_aiger_pair : List (SigEntry × Nat) :=
  [(("cec_build_aiger_step_miter", [i64], [i64]), 144),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2056)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_rd32, hint_fd_wr32, hint_fd_rd32_at,
    hint_fd_pch, hint_fd_pnum, hint_fd_pvarint, hint_fd_parse_aig_hdr, hint_fd_remap_gold_lit,
    hint_fd_remap_impl_lit, hint_fd_parse_latches, hint_fd_parse_outs, hint_fd_emit_ands,
    hint_fd_scan_rmap, hint_fd_setup_layout, hint_fd_fill_tables, hint_fd_emit_po_pairs,
    hint_fd_emit_latch_pairs, hint_fd_init_ctx, hint_cec_build_aiger_step_miter,
    hint_cec_check_aiger_pair]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2056)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor
