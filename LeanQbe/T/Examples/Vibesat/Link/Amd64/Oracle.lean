module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rsi), (Reg64.rax), (Reg64.rdx), (Reg64.rdi), (Reg64.rcx), (Reg64.r8),
  (Reg64.r9), (Reg64.r12), (Reg64.r14), (Reg64.r15), (Reg64.rbp), (Reg64.r13)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rdi)), (.gpr (Reg64.rcx)),
  (.flag (CondCode.z)), (.flag (CondCode.nz)), (.flag (CondCode.nc)), (.flag (CondCode.c)),
  (.gpr (Reg64.rsi)), (.gpr (Reg64.r13)), (.gpr (Reg64.r9)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r8)), (.vec (RegMm.mm0)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r14)),
  (.gpr (Reg64.r15)), (.flag (CondCode.g)), (.slot 12 .w64), (.slot 9 .w64), (.gpr (Reg64.rbx)),
  (.slot 10 .w64), (.slot 13 .w64), (.slot 11 .w64), (.slot 7 .w64), (.slot 4 .w64),
  (.slot 5 .w64), (.slot 2 .w64), (.slot 0 .w64), (.slot 3 .w64), (.slot 8 .w64),
  (.slot 1 .w64), (.slot 6 .w64), (.flag (CondCode.le)), (.slot 14 .w64), (.slot 20 .w64),
  (.slot 19 .w64), (.slot 18 .w64), (.slot 15 .w64), (.slot 17 .w64), (.slot 16 .w64),
  (.slot 22 .w64), (.slot 21 .w64), (.slot 25 .w64), (.slot 24 .w64), (.slot 23 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_vg_rd32 : x64Isa.Hints := _decH #["1300001000000070000000"]
@[expose] def ext_vg_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr32 : x64Isa.Hints := _decH #["00001000000070000000"]
@[expose] def ext_vg_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd16 : x64Isa.Hints := _decH #["2300000010000000F0000000"]
@[expose] def ext_vg_rd16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr16 : x64Isa.Hints := _decH #["1410011610000000F0000000"]
@[expose] def ext_vg_wr16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd8 : x64Isa.Hints := _decH #["2300000010000000F0000000"]
@[expose] def ext_vg_rd8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr8 : x64Isa.Hints := _decH #["1410011610000000F0000000"]
@[expose] def ext_vg_wr8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_popcnt32 : x64Isa.Hints := _decH #[
  "C100002000202000300000000000000000Xe00d/V0000000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : x64Isa.Hints := _decH #[
  "D240405000304030400050005001001000110000005000jsaH0000000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : x64Isa.Hints := _decH #[
  "6350026332007200000001361425810301000XsXG0mWW20eWa10oWG0dd/tT0000000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : x64Isa.Hints := _decH #[
  "b0400406090A0A0006080003000000001B160C3333333300060733000717030603062D5006072007101306",
  "4E0E0F3G01101406070G03062303062H040F062303065H04030F0A07330306160703030307030821060118",
  "08210F07012603063C1005540G073F0F3E0E0E03070G0753150F070G070301070F070G07070F070G07240F",
  "070G070A0708020F070G07270701010B01010F0F000603030603030700070F03I0030F30030000000039GI",
  "4JDA5KB9OBML6M8N109010095KDAB9OBGI4JML6M8N1090101A5KDAB9OBRCGI4JML6M8N10A01038GIB94JOB",
  "5KML6M8N0800009GI4JDA5KB9OBML6M8N1090103BGI4JDA5KXP3XTDB9OBML6M8N10B01039B9OB5KML6MGI8",
  "N424J28O90200CB9OB5KML6MGI8N424JYB0YBPYDO4Q8R3C0401DB9OB5KML6MGI8N4JYS0YBPYDOYI2YIS281",
  "D0204KB94JYSTYBPOBYDOYISYH0YHRZ1G5KYKEML6MGI8NYPGYFQYG8YQ11FKYWW0100KYG8YH0YHRB9OB5KML",
  "6MGI8N4JYSTYBPYDOYISYKEYPGYFQYQ1Z1G33FCKYWW030AHaAUB94JYSTYBPOBYDOYISYHRZ1G5KYKEaDVML6",
  "MGI8N1FH010466M5Kb1X0GIb2O8N2FB60200Db2OB9b4Cb4POB5KMLb60b6S6Mb1X0GI8N382GD0303Gb2OB9b",
  "4Cb4POBbAGbQE5KbRQMLb60b6S6Mb1X0GI8N382FG030H86Md6F5Kb1X0GId7Bb2O8N08000XA02001823B2C8",
  "3A23C13D3394YG2249441203720C3753421333531103218630531136342211222112221112235222112221",
  "4A2332042112362224034211236022110221102211X0438531102211122112422425502311N23730435532",
  "3023735236114302346S2355XN83873343153210221212243622780627826422006278264220B223B12237",
  "4221C122166223D2E3aM51iWWWWWWYuWXvuXmgWWWiWcWWWWkWZWZWcZWWXXuWqXWXgneWWWuWdddcXeWW10eW",
  "WWWeWfWamWoWWmWWXWWWaWeWWWWXaWWmWWWeWWefaWWWWmYmWWYaemWqWWWWaWWW00YeYWWWXaYeYXamaoYfWf",
  "aWfWWWoXWYeaWXWXWoYWeaWmaemaaoWWYWeXeWWXYaeWgWWWWYWXWK0XWfeWWWWWWWWWWWWWWWWWeWaumWWWWW",
  "WaWYWiWWcXWWXWWXYWWWvWWWWWWWWXWWWWWWWWWYeq00l/vbv///ztvdvyo/mfvalat/b//+hz/vlp/z/y+hx/",
  "ad+/qk/pox//x/dyd//yftd/X////x/y+7000E6089ABC00"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : x64Isa.Hints := _decH #[
  "XA6E100519091818160404040405040706090510072K080810060506350K07100705091006000B003X1100",
  "790010001000000000000000067R8TCSAE5F6P1060103A7R8TCSAE5F6PEVJGG9HK0Aq0002A7R8TCSAE5F6P",
  "EVJGG9HK0Aq000297R8TCSAE5F6PEVJGG909a00039AE5FV97R8TCS6PEVJG2BK9e0233CX90AE5FV97R8TCS6",
  "PEVJGX5KXA00CXm100B02091683023363253432231202002120A212082V4263221N225054263221L225024",
  "2632210YkWWWYXuWWWYWWWWWWWW50XWWWWXXWWaWXWWWmaaWWW00mmYYWmoWomWmmgeoYrWWG0YXWWWWeWXmWW",
  "WWWWWWe00/+k/xx+kh+w/+k/Zkxur/+V00056089ABC00"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : x64Isa.Hints := _decH #[
  "YS481B0813040K0B0B1011181C37040G06040F0F15060807070808411507080G07081F1F06090915081813",
  "06100805082C150809022K330F0F063H040514060805081K0808140B0B07080C0C0508081K0K0718050B08",
  "1006070408100680010001000000001B5EHX2DNPI4M7X3FX49X5NX6LQJL3KB9Ba0342HRBS95EHX2DNPI4M7",
  "X3FX49X5NX6QKLQJLX3FVGX400HYWm200CFDNX4X05EHX2PI4M7X3FX49X5NX6LQJLQKRBY5X71TFme2100LYJ",
  "X8Y2G5EYI9LQJLXBODNX4X0HX2PIQR4MRPY5X7XGUXQJ7X3FX49X5NX62TKLpme3202MYJX8Y2G5EYI9LQJLXB",
  "ODNX4X0HX2PIQR4MRPY5X7XGUXQJ7X3FX49X5NX6YMK1TMpme3101PYJX8Y2G5EYI9LQJLXBODNX4X0HX2PIQR",
  "4MRPY5X7XGUXQJ7X3FX49X5NX6YMVYKTYQSYRF1BPupme310O040030B1043K53D4223I27224D6E3C63F1353",
  "3A23E83J03B5P225FA237144383362020A262392420A2443H5302422292225K7A3G4320348130333422277",
  "2235723055231042331E222954201331542022843222H0dWyWhWWWWWWY+WWWWWbgW00eWWeWWXWoWWWWWWWW",
  "WWWWWWWeYYWWW00YWWWfWmaWmaeWmqfeeWWmaaXXWeqWbXaXXWWY00eXYWXXWWWWXaiWXWWWaWcWimWWmWWWm0",
  "0dx//yj+lt+ltl+ktjll/+/ntzz/ct/nztmn//xV000L6089ABC00"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : x64Isa.Hints := _decH #[
  "X9481F081G08130B0F0F0G0F051B0B18181B1G06060B0B15082008050045081B180C0805000F00053E0740",
  "01000100000000000000008GO7P4U5KHX09RLFLQ1E8X010F040830010434538422322020A2B63593683753",
  "20A212092120C2823024231292254223121233202253E42542210uWWWlWWWWWWWW00eYWWWWWWWWWWWW00aW",
  "eeWmaXXeWWmW00XWWaWWebW00X//p/dd+/nzzl/+//V00096089ABC00"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : x64Isa.Hints := _decH #[
  "aU4810081G081908100810000308080G0G090802020C0C0C120A020C090G0G0G10101K0A05050030072B3E",
  "0308181301050406060C010101010B07054808081605060225072B0B2808181E0B01010B0501072E181600",
  "11060101012B0E070107020B08181E0B0501072E0808160011060101012B0E0E070107250101052E181006",
  "050635250E07051408040801070135063C35020714080408010725000500E00100011000000001NX928XA1",
  "0210FXIKX995FXCGXCNOX5XJX49MX7JXEINX9AMX8XBJXCXGX23X3B1Fa0307OXIKX99XEI5FYJXANX9AMX8XB",
  "JXCXPX8XNX3Y5X0Y70Y7X7X7JY8OXGX2OX5XJX49MXCGXCNXQQYEC2EBOmkW0210PXIKX99XVO5FXQQY5X0YEX",
  "DY7X7Y3PXCGXCNOX5XJX49MX7JXEIYJXANX9AMX8XBJXCXPX8XNX3Y8OXGX24EUB1Pej44D2TXIKX99YNUYT0X",
  "VO5FXQQY5X0YEXDY7X7Y3PYPRXCGXCNOX5XJX49MX7JXEIYJXANX9AMX8XBJXCXPX8XNX3Y8OXGX2YME0TeWYZ",
  "qO004VXIKX99ZHLYTVXVO5FXQQY5X0YEXDY7X7Y3PYPRZE2ZESXCGXCNZLTOX5XJX49MX7JXEIYJXANX9AMX8X",
  "BJXCXPX8XNX3Y8OXGX22BEVmlqS226VXIKX99aKLYTVXVO5FXQQY5X0YEXDY7X7Y3PYPRaH2aHSXCGXCNaLTOX",
  "5XJX49MX7JXEIYJXANX9AMX8XBJXCXPX8XNX3Y8OXGX22BEVmlqS207NXIKX99bGBYJXANX9AM5FX8XBJXCXPX",
  "8XNX3Y5X0Y70Y7X7X7JY8OOX5XJX49MXEIXCGXCNXGX20NekW0000NXIKX99bGBXEI5FbJ1bJQYJXANX9AMX8X",
  "BJXCXPX8XNX3Y5X0Y7X7X7JY8OXGX2OX5XJX49MXCN2GENYXmW0232PXIKX99bGBbQ0XEI5FbJQYJXANX9AMX8",
  "XBJXCXPX8XNX3Y5X0Y7X7X7JY8OXGX2OX5XJX49MXCNbMEbR00PgXmW8005LYJXAXIKX995FXCGXCNOX5XJX49",
  "MX7JXEINX9AMX8XBJXCXGX2XPX8XNX3Y5X0Y7X7Y8O0LuWe0000MXIKX99bGBYJXANX9AM5FX8XBJXCXPX8XNX",
  "3Y5X0Y7X7X7JY8OOX5XJX49MXEIXCGXCNXGX212MacW010XK060050910B402303223D2020A2220C22208212",
  "3O23223D7227O7220O022A0323M2123C28G3J73E23BA3P63943I51803K86225P043523G354345372123620",
  "22570421D24G92276763L83753H2163N613038332323D2259223122223J423F1143020423222F222406433",
  "83AB22223H2240422BA042BA3889430204232240643383ABL2240422BA042BA388G2353I225E922ABA4259",
  "2371222K623K1S42292571225K623K1A225L3XN6YQ6XF6aWdiWkWWmWWckWWaWWWWWcWeWWWWWWWuXWmWWWvm",
  "uWWWWWWWWuuWYqWeWWWW00XWWaWWWWaWWWeWWWWWWWWYeWWWWaWWWamWWWWmWWWWWWWWWWWWWWWWWWWWWWWW00",
  "mWYeWYmYWaWaemYgWaeWXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00XaWYWWWWWWYWWcXWWWXYWaa",
  "WWXWWWeWmuWeWemWWWuXyWaWeeWWXmZgqmW00dh/+g/vl/w/vht/pk/xh/tl/yt/zz/vl//vd/tt/b///r/st+",
  "p+rd//vw////////V000Q6089ABC00"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : x64Isa.Hints := _decH #[
  "YB570G0K0715400005081F081308100819081504040404150001030308080308070K0K0111011303030307",
  "0K0C01030808080705060C1D6A06073A07351G0G14040B07081G3G151B071415059003013003500000005C",
  "NF4Q5E7BOFX0PKX06TX19BKUVRO0CZ1007DY2OX0PKX04Q5E6T7BOFXCSNFY0KY1CY1V0Dm6000CNF4Q5E7BY0",
  "KXCSOFY1VY2OX0PKX06T1ACXm1102ENF4Q5E7BY0KXCSOFY1VYACYCDY2OX0PKX06T1AEcW11067Y2OX0PKX04",
  "Q5E6T7B076000BY2OX0PKX04Q5E6T7ROFXCSY1VY0K1BB6101DY2OX0PKX04Q5E6T7ROFXCSYVBY1VY0KZ1G0D",
  "600I060A60850B154333354B236202092443753022231222342F22267222152303E222354373316XF2328A",
  "2282520C28226132282622560XWWmuWWWWWWXmWrieWWWWoWWXWWWWWWdm00aWeWWWmWWoemXeWWWoWWWWWWWf",
  "amWWWWW00oeaaWWfeYWWeWqWWWfeWmWYWWaogWWXWaH0eWWXWWWWmWWaWWZWlafrWWWWWWWWW40l/+xlpt//al",
  "x//d+Z///bl+l/v/xsxh//z/sD00086089ABC00"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 272)]

@[expose] def hint_vibesat_commit_vxg1 : x64Isa.Hints := _decH #[
  "ZI55041F25192000001A1E0E1C0C2509070509070B0A080B040404040907030C02000G0509072004102C1C",
  "0A0A0C0C3A1A03030A0C3A1A03030A0C3A1A03030A000607102C1C0A0A0C0007080103240K0K0K0709070B",
  "110B010008080G0E0E240424040907090708080C082907300714043400F001000100000000000000000000",
  "0022424S02000054S7V5K6TCF1952117A4S7V5K6TG9CFREXABQEUC0AwI003DXKOXIQ4S7V5R6TG9XHPCFXJX",
  "0REXABXLG1KDbcA102EXKOXIQ4S7V5R6TG9XHPCFXJX0REXABXLGXPK0EbcA001EXKOXIQ4S7V5R6TG9XHPCFX",
  "JX0REXABXLGXPK0EbcA000EXKOXIQ4S7V5R6TG9XHPXPKCFXJX0REXABXLG10EgcA111EXKOXIQ4S7V5R6TG9X",
  "HPXPKCFXJX0REXABXLG10EgcA113EXKOXIQ4S7V5R6TG9XHPCFXJX0REXABXLGXPK0EbcA00584S7V5K6TCFG9",
  "a8GaAE08d200A2424S02000902001823041431533332233XPA372364356345320Z12202C2341X42240L224",
  "00YZaWXuXWWWWWWWWWmWWWWWWbmWWtWhmbuYuWWWWWWWWWWcfeucG0eXWmYWWYWXWWWoWWWXWWWqWWWWWWWWWq",
  "XWWYWWWmaWWWWW00gaWmWXWfeWqWWWfWeWWmWWgWWWWWWWWWYWoWXbgWfYeWWWe50iWWWWWeWWXWWmWeWaWWWW",
  "WWWmWWWWYiW00d/t/Zt+l/y/al+d///b/l/+l//X/////////v+hlynZ/bvl///lL00086089ABC00"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 72),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 392),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 392),
   (("kissat_assign_unit", [i64, i32], [.bool]), 264),
   (("kissat_search_propagate", [i64], [i64]), 1080)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : x64Isa.Hints := _decH #[
  "N340404252525240211240707060101076507070034040C2001000100000000704073004X5833331430132",
  "704065053143453560201532265122540Zevpc00mWWWWWW00XYqYYqXYaeL000d///nutvWtzxtkL00061000"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 400),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 1208)]

@[expose] def hint_vibesat_xorgauss_wasm : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1272)]

@[expose] def hint_vibesat_card_uf_find : x64Isa.Hints := _decH #[
  "B3023050813010521130105300100011024258102211126042231212200aWeC0YWWY00XWYX00cWi60Xz/xz",
  "V0000000"]
@[expose] def ext_vibesat_card_uf_find : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_card_refute : x64Isa.Hints := _decH #[
  "bH35252424100727021C11111B1F1G1E080K060A0703060006010606080606060606060606060606060606",
  "0606060606M006077007300024390933030006000603004740150907000007090715090724090700000005",
  "090735343435090708302007010000284019071A07550E07081023050E0723050E070E0753040007260301",
  "0007141318063E0E093G011114060G03061A0A066H04150A310447250913074A0106150513313403070133",
  "070007160306X100100010000000000000006DX1FVBX3GX5E4X0ROPCPSIPN2NRTTX7K0D0000EI9IPX7KX5E",
  "X3GX1FVB4X0ROPCPSN2NRTT10E0101FI9IPX7KX5EX3GX1FVBX9A4X0ROPCPSN2NRTT10F0106JI9IPX7KX5EX",
  "3GX1FVBX9AXB3XD04X0ROPCPSXF1N2NRTTXI80J0002JI9IPX7KX5EX3GX1FVBX9AXB3XD04X0ROPCPSXF1N2N",
  "RTTXI80J0002II9IPX7KX5EX3GX1FVBX9AXB3XD04X0ROPCPSXF1N2NRTT0I0002II9IPX7KX5EX3GX1FVBX9A",
  "XB3XD04X0ROPCPSXF1N2NRTT0I0002II9IPX7KX5EX3GX1FVBX9AXB3XD04X0ROPCPSXF1N2NRTT0I0002II9I",
  "PX7KX5EX3GX1FVBX9AXB3XD04X0ROPCPSXF1N2NRTT0I0002II9IPX7KX5EX3GX1FVBX9A4X0ROPCPSXB3XD0N",
  "2NRTTXF10I0002HI9IPX7KX5EX3GX1FVBX9A4X0ROPCPSN2NRTTXB3XD00H0007AIPX1FX3GVB4X0N2NRX7KPC",
  "PS18A0100DX1FVBX3GX5E4X0ROPCPSIPN2NRTTX7K28AD0200EX1FVBX3GX5E4X0ROPCPSIPN2NRTTX7KZAA18",
  "E0103IX3GZAAZVUX5E4X0ROPCPSIPZU3ZUVN2NRT1TTX1FVBX7K289I020BMX3GZAAZV8ZVUX5E4X0ROPCPSIP",
  "ZU3ZUVN2NRT1TTX1FVBX7Ka69aTJaU00M0001LX3GZAAZVUX5E4X0ROPCPSIPZU3ZUVN2NRT1TTX1FVBX7Ka69",
  "aTJaU00L0001KX3GZAAZVUX5E4X0ROPCPSIPZU3ZUVN2NRT1TTX1FVBX7Ka69aTJ0K000674X0IPX1FVBNRX7K",
  "PS0700009I9IPX1FX3GVB4X0NRX7KPS1E901078N2NR4X0X7KX1FVBPCPS1180100A4X0I8IPX1FVBN2NRX7KP",
  "CPS201A02040000000ANRdQ3dQQdSU4X0X7KX1FVBPSdNJ3O08A0301BeA1NRdQQdSU4X0X7KX1FVBPSdNJe08",
  "10B0103G4X0eAPN2NRdQQdSUe08dNJdV0e7GX7KPCPSe2EX1FVB19Gm0110GdV0eAPN2NRdQQdSU4X0X7KX1FV",
  "BPCPSe08e2Ee7GdNJ4A193GmW04D2HdV0eAPN2NRdQQdSU4X0X7KX1FVBPCPSe08e2Ee7GdNJeO319HYmW0118",
  "E4X0eAPN2NRdQQdSUX7KX1FVBPCPSe08dNJdV00E0000G4X0eAPN2NRdQQdSUe08dNJdV0e7GX7KPCPSe2EX1F",
  "VB13Gm011X4O23641225632373B8333306324342b4225762236G6382315233X72392A2218K221932357023",
  "A23225116260242275082752602422330225A3239242229E22511626024227508275260242233XG4242260",
  "O22265A3813553931733778431233102032342212132422121344221213142132251224202343042212600",
  "2221YK2246723751iN51ZmXxmWWlWWclZnWuYWWmyWgWXmXuWWcWcWWyWWbyucyWWmyXcZmWWZWaWWXidmWZpn",
  "nWgrmWrgrgrgrhWWWWWWWWWWWWWWWWWWbgrZYivJ0eWXWXWWWaWWeWWWWWeWWmoWWWWYWYWWmeWeWWmWoWWWWW",
  "WWWWWWWWYWYWaWmXWWWXYWWaWaWWXeWWWWWWWWWmWWWWWWWWWWXYenYaWWWWWWW00ammmWoWWoYWaWemeYbWme",
  "fWWXWnWXaWeamamWfWXXWWWWWamXWYWaXaXaYefWoWeWnWWYWYWWWqWWWWWWWWXegYmqbXegYmqnaenYWWWaen",
  "Y40XmWfuWWdWWWZWmWWWcWWimWWaWWWWWeWZWWWWWWcaZcWWWWWWWmWWWWWWWWaWWeXnWaWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWW00d//o+kl+h/+xx/p/k/lxr+/dj//z+ypyt/dolo//b/yy//y//o/z/x/tytytvl",
  "akh/l+j//x/v//+Z////////zlhw+trzlhw+sbpcjx///pkzxN000C6089ABC00"]
@[expose] def ext_vibesat_card_refute : List (SigEntry × Nat) :=
  [(("vibesat_card_uf_find", [i64, i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vibesat_preprocess_m6 : x64Isa.Hints := _decH #[
  "XO45241B140425141514141A121105540007350C0F00073525053404151404041006650525140515152405",
  "2424140404151514145415151414C00100010000000000000000000000924K5S1F2010054KX11TAV25S2F0",
  "5020434K5SXJF03000034K5SXJF03000334K5SXJF03000724K5S02000024K5S02000814K01000302004923",
  "01Y620821XO51XaoYeWYfaWZZWvaWXmZYeoYWXWiWiuWyWyYqYecWfJ0eWWWaWWWWWWmWWWWWXWWmWWWWWWWW0",
  "0YfamWWaofgaabYebYWqWWWegogWYnWmWfWeXaoeqY40YaWaWWWWWWW00l////xjs///sxiZttrxlnx+t///le",
  "xZ/wz+f/b/lzsxkdxN0001308900"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("vibesat_card_refute", [i64], [i64]), 160),
   (("kissat_sparse_collect", [i64], [i64]), 632),
   (("kissat_compact", [i64], [i64]), 1208),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1288),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1448)]

@[expose] def hint_vibesat_simplify_m6 : x64Isa.Hints := _decH #[
  "B551014252435142515000070010001000000000000000024K6102000124K6V02000414K01000214K01000",
  "4020044231342302022200auWcWiuWaC0moWWWX10XWmeWnWmWG000d+j+/l+z+/+V00021000"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_probe", [i64, .bool], [i64]), 1448),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592)]

@[expose] def hint_vibesat_search_m6 : x64Isa.Hints := _decH #[
  "XS34253007141B1404H51444041400041503160014051413060313060315151400060G0F0F451007200517",
  "340500051610000544051414002014054514D0010001000000000000000014K01000114K01000514K3FGB1",
  "030314K3FGB103035XBFXCGXDB4KXJ00500045XBFXCGXDB4KXJ013501134XBFXCGXDB4K04000244KXBFXCG",
  "XDB04000244KXBFXCGXDB04000444KXBFXCGXDB04000302004YJ2305422500fWWWWieWWZWYaWWZYWiaeuWa",
  "WaamWWeeaWWp//+YWeWZp30YWWWWWWWWWW80oWgWWWWmYmWmemYmaeWmmWafaWXWbWmofeXaWWWWqWmea40eWW",
  "WWWWWWWYWWWWWWWWWWWWWWWWWWWWWWW00d/+x/Z//++/u/+lc/u/pl++//tjs+z/n++xjlzt///+d+/ltN0001",
  "4089A00"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_reorder", [i64, i64], [i64]), 368),
   (("kissat_rephase", [i64], []), 1288),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1624),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_restart", [i64], []), 264),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1448)]

@[expose] def hint_vibesat_solve_bytes_wasm : x64Isa.Hints := _decH #[
  "X064040400070007000000020701030G14150F14040534100023140010002314004001000100000000944B",
  "OGPKTF104010044BOGPKTF04000302084K2307020020qmYoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00X//",
  "t/+//x/YztvuoL00014089A00"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1144),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1672),
   (("vibesat_search_m6", [i64], [i64]), 1672),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : x64Isa.Hints := _decH #[
  "XH5404040007000700000008070103061C0C0C00000700060A0008070A0A06000600080810131806080000",
  "061D6007073007600100010000000064425KL18B23A402079XBORC425KL18BX1QX6AX6S0900009XBORC425",
  "KL18BX1QX6AX6S1090100AXBORC425KL18BX1QX6AX6SXPD10A010G04086001X5235742215523710C307346",
  "31432333536202012062532412320222612232023650225726253241232562532412320227036264241232",
  "R22250XeXmWrieWWmWWWWWWWWW00mXeWWWWmYXYYWWYWWW00eWqWWWmeWWnXWWXYXaL0mWWaWiWWWeemXmXeo0",
  "0d///d+Z//+ld/+iawlzvuoL000820800"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1720),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_card_uf_find, hint_vibesat_card_refute,
    hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6, hint_vibesat_search_m6,
    hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 72),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 392),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 392),
   (("kissat_assign_unit", [i64, i32], [.bool]), 264),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_sparse_collect", [i64], [i64]), 632),
   (("kissat_compact", [i64], [i64]), 1208),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1448),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592),
   (("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_reorder", [i64, i64], [i64]), 368),
   (("kissat_rephase", [i64], []), 1288),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_restart", [i64], []), 264),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1448),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1144),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

/-- Zero-stack helper bounds `f0..f8`. -/
@[expose] def vgHelperExt : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_wr16", [i64, i64, i32], []), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_wr8", [i64, i64, i32], []), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

/-- Stack bounds for `f9..f12` (`vibesat_export_vin1..vg_check_bin_evs`). -/
@[expose] def vgPhase3Ext : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
