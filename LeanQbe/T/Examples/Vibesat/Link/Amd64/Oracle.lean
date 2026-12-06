module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rax, Reg64.rdx, Reg64.rdi, Reg64.rcx, Reg64.r15, Reg64.r9,
  Reg64.r8, Reg64.rbx, Reg64.r14, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.flag CondCode.z),
  (.flag CondCode.nz), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rsi),
  (.gpr Reg64.r14), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.rbp),
  (.gpr Reg64.r13), (.flag CondCode.g), (.gpr Reg64.r15), (.slot 12 .w64), (.slot 9 .w64),
  (.gpr Reg64.r12), (.slot 10 .w64), (.slot 13 .w64), (.slot 11 .w64), (.slot 7 .w64),
  (.slot 3 .w64), (.slot 8 .w64), (.slot 2 .w64), (.slot 5 .w64), (.slot 4 .w64),
  (.slot 0 .w64), (.slot 1 .w64), (.slot 6 .w64), (.flag CondCode.le), (.slot 14 .w64),
  (.slot 20 .w64), (.slot 19 .w64), (.slot 18 .w64), (.slot 15 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.slot 21 .w64), (.slot 24 .w64), (.slot 23 .w64), (.slot 22 .w64)]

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
  "C100002000202000300000000000000000e00d/V0000000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : x64Isa.Hints := _decH #[
  "D240405000304030400050005001001000110000005000jsaH0000000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : x64Isa.Hints := _decH #[
  "G350026000633535353200306173320074000000013614258103010036142581030100361425810301000Z",
  "iWXtjxkxWXG0XWWnWWWWWWWe20mWemWWWWWYa10XaWepavcfXWG0kl/kl/////vtT0000000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : x64Isa.Hints := _decH #[
  "aU400406090A0A0800060003000000001B0C05060533333333000306073300071703061370030607200710",
  "1333060D0D013E01101406070E03062000062F040C065303062F04030C0A07160700000007000821060018",
  "08210G0700263C1205540G0730003D0D0D01070G075A1500070G070A010700070G070700070G072400070G",
  "0708070E0300070G07270701010B01010E0E000603030603030700070E03H00301300303AEH4IDA5JPCOBB",
  "9MK6L8M10A0100ADAB95JOBEH4IPCMK6L8M10A0100ADAB95JOBEH4IPCMK6L8M10A01068EHB9OB4I5JMK6L8",
  "M0800009EH4IDA5JOBB9MK6L8M1090100AEH4IDA5JPCOBB9MK6L8M10A01059B9OB5JMK6LEH8M424I28N902",
  "00DB9OB424IYD0YDOYF3YFP5JMK6LEH8M38QGD0301CB9OB5JMK6LEH8M4IYU0YDOYFPYIG28QC0204IB94IYU",
  "ROBYDOYFPYIGYHQZ3E5JYMDMK6LEH8MYREYG8YS11CIXWW0100JYG8YH0YHQB9OB5JMK6LEH8M4IYURYDOYFPY",
  "IGYREYS1Z3EYMD2CAJXWW0209Ha6SB94IYUROBYDOYFPYITYHQZ3E5JYMDa9UMK6LEH8M1GH010366L5JaRVEH",
  "aSN8M2EB60200BaSNB9aUCOB5JMKb026LaRVEH8M3E3GB0303EaSNB9aUCOBb4GbKD5JbLRMKb026LaRVEH8M3",
  "E30E030H86Ld0E5JaRVEHd1BaSN8M08000XA02001923B2B83A23C13D3394YM224928385332130323342223",
  "72723730631136334522257122112221122211122542221124352253B4211236042112360221102211X043",
  "42311022111221122223023113232202306A42603225422237252361U2353XL23811A34732430231533822",
  "25102220522180621827424206218274242B223B122374221C122166223D1bC51uWWWWWWbmWZpmZWqWWiWc",
  "WWWWWidWWuiWWadWXeYWXgreWWXmWdddcWWeWW10mWWWaWWmWeWXWWXWWWYWWWWeWWWWXaYWWWWWWXXamWXWXW",
  "aWWWWWnWXWWWWWWaWWW00amaWWWYeamaYfWfaaoWoeWoWWXaYWeaWXWXWoXWnWWnYWmoeWWmWmYmWWWaemWqWW",
  "WWYoWYWK0YWomWWWWWWWWWWWWWWWWWmWfnWWWWWWaWYWiWWaWZWWWaeWWZaWWWWeWWWYWWWYWWWWWWYfa00l/o",
  "hp///xlolpvb/Wpoe+fl+h//ytx/lp/z/y+hymz/+nx+khl/+l+lul///pkl+Z////uh/v+7000E690A6BC00"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : x64Isa.Hints := _decH #[
  "X66D10051E0E18181604040404050407060E053B080810060506350B07150E1006000J003X010078001000",
  "10078QCTAD59616O7S107010288QCTAD596O7SE0EU080001A8QCTAD596O7SEUJGGEHB0A0002A8QCTAD596O",
  "7SEUJGGEHB0A000298QCTAD596O7SEUJGGE0900039AD59VE8QCT6O7SEUJG2JB90222CX70AD59VE8QCT6O7S",
  "EUJGX3BX800CXW000B020A14830232834533342312020921206212002V4282221J225054282221H2250242",
  "822210fuWWaZmWWYWWWWWWWW50YWWWWWYWWeWWWWmaaWWW00XWYWeeXaXbWWmgeoYrWWG0eaWWWmWZWWWWWWWW",
  "e00Xy/x/llytzr/+/Zkxur/+V0005690A6BC00"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : x64Isa.Hints := _decH #[
  "YS481J0813040B0J0J1011181A37040E06040G0G15060807070808431507080E07081G13060E0E15081813",
  "06180005082A15080E012B330909063F040514060805081B0808140A0A07080A0A0508081B0B0718050J08",
  "100607040810067001000101D5DHX1D3DMPAPH4L7X2FX39X4NX5LRJK3BJTD0302HRJST5DHX1DMPH4L7X2FX",
  "39X4NX5QBLRJKX3GVEX490H000CFDMX495DHX1PH4L7X2FX39X4NX5LRJKQBRJY5X61OFmW0100LYJX7Y2G5DY",
  "IELRJKXBNDMX4VHX1PHQQ4LRSY5X6XGPXQI7X2FX39X4NX52OBLXmW1202MYJX7Y2G5DYIELRJKXBNDMX4VHX1",
  "PHQQ4LRSY5X6XGPXQI7X2FX39X4NX5YMB1OMXmW1101PYJX7Y2G5DYIELRJKXBNDMX4VHX1PHQQ4LRSY5X6XGP",
  "XQI7X2FX39X4NX5YMUYKOYQTYR91JPuXmW110S040930B1043K53D4223I27224D6I3C83F13533A23E03J93B",
  "5170307C20A2C222FA237142385020C26430539242062443H53120201202221222292425K2307C3G336A32",
  "93401103314222772235723055231942331E222954291331562A62922043222H8230A0dWyWhWWWWWWY+WWW",
  "WWbgW00eWWeWWXWoWWWWWWWWWWWWWWWeYYWWW00YWWWfWmaWmaeWmqfeeWWmaaXXWeqWbXaXXWWY00eXYWXXWW",
  "WWXaiWXWWWaWcWimWWWWWWm00Zx//yj+lt+ltl+ktjll/+/ntzz/ct/nztmn//xV000L690A6BC00"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : x64Isa.Hints := _decH #[
  "X94819081G08130J09090G09051J0J18181J1G06060J0J15082008050045081J180A0805000900053D0720",
  "010001008GN7S4P5BHV9QL9LR1D8010E040030910434538422322A635A36037552062120A2120C28230242",
  "31292254223121233202253E42542210uWWWlWWWWWWWW00eYWWWWWWWWWWWW00aWeeWmaXXeWWmW00XWWaWWe",
  "XW00l/p/dd+/nzzl/+//V0009690A6BC00"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : x64Isa.Hints := _decH #[
  "b04810081J081D08100810000B08080J080D0802020A0A0A120C020A0J01010D11101B0C05050030072J11",
  "1903081813010504060601010101010J07054908081605060225072A020A1108181J020C0C020509072118",
  "160011060101012102070907020E08181J0E0509072E080816001106010101210E0E070907250E0E052J18",
  "1006050635250J07051402040201070135063135020714020402010725000500D0010001101NX822X21021",
  "0FXIBX9U5GXCDOX6XJX49LX7MXEHNX8ALX8AX8X9JXAXGX13X3J1F0307NXIBX9UXEH5GYJX2NX8ALX8X9JXAX",
  "PX5XNX3Y5IY70Y7X7X7MY8KXGX1OX6XJX49LXCDXQPYEXB2J9N0210OXIBX9UXVK5GXQPY5IYEXBY7X7Y3QXCD",
  "OX6XJX49LX7MXEHYJX2NX8ALX8X9JXAXPX5XNX3Y8KXGX14J129Oe0492SXIBX9UYNSYTEXVK5GXQPY5IYEXBY",
  "7X7Y3QYP9XCDOX6XJX49LX7MXEHYJX2NX8ALX8X9JXAXPX5XNX3Y8KXGX1YMJ0SaWWZW0004UXIBX9UZHNYTEX",
  "VK5GXQPY5IYEXBY7X7Y3QYP9ZEAZERXCDZLVOX6XJX49LX7MXEHYJX2NX8ALX8X9JXAXPX5XNX3Y8KXGX12J2U",
  "ZW4226UXIBX9UaKVYTTXVK5GXQPY5IYEXBY7X7Y3QYP9aH2aHOXCDaLROX6XJX49LX7MXEHYJX2NX8ALX8X9JX",
  "AXPX5XNX3Y8KXGX12JEUZW4207MXIBX9UbG9YJX2NX8AL5GX8X9JXAXPX5XNX3Y5IY70Y7X7X7MY8KOX6XJX49",
  "LXEHXCDXGX10M0000MXIBX9UbG9XEH5GbJEYJX2NX8ALX8X9JXAXPX5XNX3Y5IY7X7X7MY8KXGX1OX6XJX49LX",
  "CD2TJM0222PXIBX9UbG9bQ0XEH5GbJEYJX2NX8ALX8X9JXAXPX5XNX3Y5IY7X7X7MY8KXGX1OX6XJX49LXCDbM",
  "JbR00PeWWW0005KYJX2XIBX9U5GXCDOX6XJX49LX7MXEHNX8ALX8X9JXAXGX1XPX5XNX3Y5IY7X7Y8K0K0000M",
  "XIBX98X9UbG9YJX2NX8AL5GX8X9JXAXPX5XNX3Y5IY7X7X7MY8KOX6XJX49LXEHXCDXGX112M010XT06095061",
  "0A402303223D2620C2123N23225D7223N822B0523L2123H96G3I73E23C33103O83B41A03JA743823F35432",
  "53A2123920225A0421D24F943M3289763K03A53G254343334020C2422437222B5225I12334323630635208",
  "22432224302226222854223402234063643702342222602334D2211122430228542207022075230C343320",
  "423224342234042342C00635C360234H22113224342206042062C0B225M44150305I225EA23029425B23A1",
  "222J623J402211R422B25A1225J623J4A225K3XN6YQ6XF6aWdiWkWWmWWckWWaWWWWWcWeWWWWWWWuXWmWWWn",
  "muWWWWWWWWmuWYqWeWWWW00XWWaWWWWaWWWeWWWWWWWWYWWWWWaWWWaWWWWWmWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0mWYeWYmYWaWaemYgWaeWXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00XaWYWWWWWWYWWcXWWWXYWa",
  "aWWXWWWeWmuWeWemWWWuXyWaWeeWWXmZgamW00Zh/+g/vl/w/vht/pk/xh/tl/yt/zz/vl//vd/tt/b///r/st",
  "+p+rd//vw////////V000P690A6BC00"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : x64Isa.Hints := _decH #[
  "YC570G0B071500330305081J08130810081E081504040404150001000008000800070B0B01110110000000",
  "070B0A010008080807050605AC0A06073C07351G0G14040907081G3G151907141505800301300305CNJ4R5",
  "D79OJX0SKV6OX1EBBUURN0CY0007DY2NX0SKV4R5D6O79OJXCTNJY0BY1AY1U0D4000CNJ4R5D79Y0BXCTOJY1",
  "UY2NX0SKV6O1CCXW0100CNJ4R5D79Y0BXCTOJY1UY2NX0SKV6O1CCXW010A7Y2NX0SKV4R5D6O79074000BY2N",
  "X0SKV4R5D6O7QOJXCTY1UY0B19B4101DY2NX0SKV4R5D6O7QOJXCTZ29Y1UY0BZ4G0D400I060680A50B15433",
  "3354B236502002443753022231222342F22567225152303E225354373318XO232AA22A2520C282281322A2",
  "622560mWeiWWWWWWWuWbgriWWWWWoWWXWWWWWWdW00YWaWWWeWWfaeWmWWWWWWWWWWWWWfamWWWWW00faYYWWa",
  "qXWWaWgWWWWbWeWmWYWWaogWWXWaH0aWWWmWWWeXWWWaWWZWlafnWWWWWWWWW40Z//jtvx//odz//p/X////mv",
  "l+l/v/xsxh//z/sD0008690A6BC00"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : x64Isa.Hints := _decH #[
  "ZJ550419251D200000131G0G1A0A250D07050D070J03080J040404040D07000A0301050D07200405102A1A",
  "0C0C0A0A3C1C03030C0A3C1C03030C0A3C1C03030C000A0607102A1A0C0C0A0007080103240B0B0B070D07",
  "0J110J010003030G0001240424040D070D0708080A082D07300714043400C0010001022424T02000064T7E",
  "5B616QC91D62117AQG4T7E5B6QGDC9RGXAJUA0Ar5003DQGXKVXIS4T7E5U6QGDXHOC9XJRRGXAJ1BDYiL102E",
  "QGXKVXIS4T7E5U6QGDXHOC9XJRRGXAJXOB0EYiL001EQGXKVXIS4T7E5U6QGDXHOC9XJRRGXAJXOB0EYiL000E",
  "QGXKVXIS4T7E5U6QGDXHOXOBC9XJRRGXAJ10EaiL110EQGXKVXIS4T7E5U6QGDXHOXOBC9XJRRGXAJ10EaiL11",
  "5EQGXKVXIS4T7E5U6QGDXHOC9XJRRGXAJXOB0EYiL00584T7E5B6QC9GDa9GaBO08d200A2424T020008040C5",
  "0918230412323XSA363355348332319Z52291C4333345X42240L22400mvWWkWeWWWWWWWWaWWWWWWXiWWYyX",
  "kWtWhWWWWWWWWWWWcfeucG0YWeaWmWWmWeWWaWWWWeWWaWWWWWWWWWWYWmWYWWWmaWWWWW00YnWaWWeYgWbWWW",
  "YeYWWaWWYmWWWWWWWWWnWfWXbgWfYeWWWe50ZWWWWWYWeWaWYWXWWmWWWWWWWmWWWWYiW00dz/uz/p//dvZ/n/",
  "//vlx//p//ul////////+y/blynZ/bvl///lL0007690A6BC00"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 72),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 296),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : x64Isa.Hints := _decH #[
  "N340404252525240C11240707060101076507070034040A100100010702083X32343183043273113380436",
  "50531235502085522550Zevpc00mWWWWWW00XYqYYqXYaeL000Z///nutvWtzxtkL0007000"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 1112)]

@[expose] def hint_vibesat_xorgauss_wasm : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1176)]

@[expose] def hint_vibesat_preprocess_m6 : x64Isa.Hints := _decH #[
  "XN45241J1404251415141C121105540007350A030007352505340415140404100665052514051515240524",
  "24140404151514145415151414900100010824B5T192010054BV1RCT25T2305020434B5TXH903000034B5T",
  "XH903000334B5TXH903000724B5T02000024B5T02000814B0100030209492301Y320021XL51aoefWWfamWi",
  "iZamWcWifYeeWaXmXpWZmZmgoecWfJ0XXWWWWmWWWWWYWWWWWWaWYWWWWWWWW00faoWWWofbemmqfWqeYmWWXX",
  "gfeWgaYWXaXWaoeqY40emWmWWWWWW00Z////jsx//+xjmk++tj+dlw///zzZil/htvdytz/sxkdxN0001390A0", "0"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect", [i64], [i64]), 536),
   (("kissat_compact", [i64], [i64]), 1064),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1192),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1352)]

@[expose] def hint_vibesat_simplify_m6 : x64Isa.Hints := _decH #[
  "B5510142524351425150000500100010024B6102000124B6U02000414B01000214B0100040209442313423",
  "02022200auWcWiuWaC0moWWWX10XWmeWnWmWG000X+j+/l+z+/+V00021900"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_probe", [i64, .bool], [i64]), 1352),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640)]

@[expose] def hint_vibesat_search_m6 : x64Isa.Hints := _decH #[
  "XR3425300714140410H54414041400041503160014051413060313060315151400060G0909451007200517",
  "3405000516100005440514140020140545B00100010014B01000114B01000514B39GJ1030314B39GJ10303",
  "5X99XAGXBJ4BXJ00500045X99XAGXBJ4BXJ013501134X99XAGXBJ4B0400024X99XAGXBJ4B0400024X99XAG",
  "XBJ4B04000444BX99XAGXBJ04000302094YF2305422500XWWWcaWWiWemWXnWcYaiWYWYYeWWmmeXX///XeWW",
  "Zp3080YXeWWWmgWYXYXeYaWeeWYaoWWmgXXaooYWWWWYmmea40XWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00/",
  "xyl//k/Z/vyxylvt/ll/xsxlk/Zzzswxx////u+/ltN0001490A600"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1016),
   (("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("kissat_restarting", [i64], [i64]), 80),
   (("kissat_reorder", [i64, i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1352),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1672),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 184),
   (("kissat_restart", [i64], []), 248),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1304)]

@[expose] def hint_vibesat_solve_bytes_wasm : x64Isa.Hints := _decH #[
  "R64040400070007000000020701030814150A140405341000231400200100010944JOTPBTU104010502004",
  "K43013270209252318G22810YoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00Z/+//x/YztvuoL000329000"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1064),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1688),
   (("vibesat_search_m6", [i64], [i64]), 1720),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : x64Isa.Hints := _decH #[
  "XH540404000700070000000C070103061A0A0A000007000600000C070C0C06000600080810131806080000",
  "06A00306073007500100010644258L18V23C402079XBIRA425RL18VX1NX6CX6T0900009XBIRA425RL18VX1",
  "NX6CX6T10901009XBIRA425RL18VX1NX6CX6T109010JO23688237202277322771230722227423510439121",
  "50A34831432333538202012062532412320222812232023850225926253241232562532412320828424123",
  "2270X422270XeXmWgrguWWmWWWWWWWWW00mXWWWWWWmYXYYWWYWWW00eWqWWWWmeWWnXWWXYXaL0mYWWWeeWWW",
  "eemXmXeo00Z///d+Z///+ld/+iawlzvuoL000A000"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1768),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6,
    hint_vibesat_search_m6, hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 72),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 296),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("kissat_lucky", [i64], [i64]), 1640),
   (("kissat_sparse_collect", [i64], [i64]), 536),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64),
   (("kissat_probe", [i64, .bool], [i64]), 1352),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1640),
   (("kissat_flush_trail", [i64], [i64]), 1016),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("kissat_restarting", [i64], [i64]), 80),
   (("kissat_reorder", [i64, i64], [i64]), 304),
   (("kissat_rephase", [i64], []), 1352),
   (("kissat_decide", [i64], [i64]), 184),
   (("kissat_restart", [i64], []), 248),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1304),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1064),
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
