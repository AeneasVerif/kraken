module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 6 .w64), (.slot 3 .w64),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 4 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.le), (.slot 8 .w64),
  (.slot 14 .w64), (.slot 13 .w64), (.slot 12 .w64), (.slot 9 .w64), (.slot 11 .w64),
  (.slot 10 .w64), (.slot 0 .w64), (.slot 15 .w64), (.slot 18 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_vg_rd32 : armIsa.Hints := _decH #["1300001000000070000000"]
@[expose] def ext_vg_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr32 : armIsa.Hints := _decH #["00001000000070000000"]
@[expose] def ext_vg_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd16 : armIsa.Hints := _decH #["2300000010000000F0000000"]
@[expose] def ext_vg_rd16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr16 : armIsa.Hints := _decH #["1410011610000000F0000000"]
@[expose] def ext_vg_wr16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd8 : armIsa.Hints := _decH #["2300000010000000F0000000"]
@[expose] def ext_vg_rd8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr8 : armIsa.Hints := _decH #["1410011610000000F0000000"]
@[expose] def ext_vg_wr8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_popcnt32 : armIsa.Hints := _decH #[
  "C12020002000000020000000000716060616061606000000iH0d/V0000000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : armIsa.Hints := _decH #[
  "D230304020103010300040004001001000110000005000jsaH0000000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : armIsa.Hints := _decH #[
  "I3405260506170708585857250706193725094000000013614052153010036140521530100361405215301",
  "005A656P606E6ZiWXtjxkuWXG0XWWnWWWWWWWe20mWemWWWWWYa10XaWepavcfXWG0kl/kl/////vtT0000000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : armIsa.Hints := _decH #[
  "bG4203060A0B0B0C020D0205020202021E07040604181F08081F08081F08081F0508060912180509190206",
  "18750806091205091G123H060I0I013J021K13060L0J0H060B25050D150M03080645050D150M0305080709",
  "160L0505050L020C0H21060N1202110I090N263G170442030I0902020205053J0J0J0K090I09511405090I",
  "090H010L05090I090905090I09120305090I09080L0O0005090I092L0L010N0E010C0O0O000D0101060101",
  "0L000L0201H00302100363AEP4QDBP7OEBA5RMS6T8U15A0100ADBBAOEP7EP4Q5RMS6T8U15A0100ADBBAOEP",
  "7EP4Q5RMS6T8U15A01068EPBAOE4Q5RMS6T8U080000AEP4QDBP7OEBA5RMS6T8U15A0100AEP4QDBP7OEBA5R",
  "MS6T8U15A01059BAOE5RMS6TEP8U404Q2CN90200CBAOE404QYDGYF2YFV5RMS6TEP8U3CNOC0301CBAOE5RMS",
  "6TEP8U4QYUKYDGYFVYIO2CNC0204IBA4QYUKOEYDGYFVYIOYHNZ3J5RMS6TEP8UYRJYMIYGCYS218IamW0100J",
  "YGCYHNBAOE5RMS6TEP8U4QYUKYDGYFVYIOYRJYMIYS2Z3JZ6B287JYmW0209Ha6X0BA4QYUKOEYDGYFVYIOYHN",
  "Z3J5RaAHa9CMS6TEP8U1IH010366T5RaRCEPaSN8U2OE60200BaSNBAaUGOE5RMSb076TaRCEP8U3O0IB0303E",
  "aSNBAaUGOEb4IbKJ5RbLKMSb076TaRCEP8U3O05Ea030H86Td0O5RaRCEPd1EaSN8U08000O0200192351B834",
  "1362373334YM224322321C43133010205412241A2242H221002210V224412316ZN43372141632830631422",
  "24102260522730427328204273282B2235622466223792217Y07606060626260626A636063606360636067",
  "6367646F60676169646J636T5116C61636160666363626J6667636B626563626762696265636160626R606",
  "06263626eWWWWWWbmWZmWXWqWWeWiWWWWWacWWmuWWadWXeWWXgreWWXWWaaaaWWeWW10mWWWaWWmWeWXWWXWW",
  "WYWWWWeWWWWXaYWWWWWWXXamWXWXWaWWWWWnWXWWWWWWaWWW00amaWWWYeamaYfWfaaoWoeWoWWXaYWeaWYWXW",
  "oXWnWXYaWmoeWWmWmYmWWWaemWqWWWWYoWYWK0YWomWWWWWWWWWWWWWWWWWmWfnWWWWWWWWaWiWWaWYWWWeeWW",
  "ZaWWWWeWWWYWWWYWWWWWWZfa00l/ohp///xlolpvb/Wpoe+fl+h//ytx/lp/x/y+hymz/zZt+khl/+l+lul///",
  "pkl+Z////uh/v+70mW008B9ABCD02EFG500"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : armIsa.Hints := _decH #[
  "X86O1C041R0R1212160303030304030L060R043E0202100D04061808040E09140R100D000A003X11H09800",
  "100010068NCCAO5I6G7K1H6010278NCCAO5I6G7KEH070001A8NCCAO5I6G7KEHJJGRHE0A0002A8NCCAO5I6G",
  "7KEHJJGRHE0A000298NCCAO5I6G7KEHJJGR0900039AO5IVR8NCC6G7KEHJJ2AE90222CX70AO5IVR8NCC6G7K",
  "EHJJX3EX800CXW0004080F80560G30B1A2094120C4120A49961616T686C636A6I6fuWWaWmWWYWWWWWWWW50",
  "YWWWWWYWWeWWWWmaaWWW00XWYWeeXaXbWWmgeoYrWWG0eaWWWmWZWWWWWWWWe00Xy/x/llytzr/+/Zkxur/+V0",
  "000B9ABCD02EFG500"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : armIsa.Hints := _decH #[
  "YV421C0212030E0C0C10111N1J39030A06030E0E1406020L090C0C0230140L020A0L021E1A0D0J0J140212",
  "1006100E04022714020C0J022C2R0A0A0D220M030413060R040N1E0202130E0E090R020204020N1C0C0912",
  "040G02100609030210067001000101G5IHCHX2D2DUPJPP4R4T7X3FX49X5NNNX6LSJQ3HGOG0302LRGSO5IHC",
  "HX2DUPJPP4R4T7X3FX49X5NNNX6QHLSJQX3EVAX4K0L000CGDUX4K5IHX2PP4R4T7X3FX49X5NX6LSJQQHRGY5",
  "X71NGXWW0110LYKX8Y2O5IYJJLSJQYIVDUX4KHX2PPQH4TRGY5X7XGX9XQX07X3FX49X5NX62NCLXmW1232MYK",
  "X8Y2O5IYJJLSJQYIVDUX4KHX2PPQH4TRGY5X7XGX9XQX07X3FX49X5NX6YNC1NMXmW1111PYKX8Y2O5IYJJLSJ",
  "QYIVDUX4KHX2PPQH4TRGY5X7XGX9XQX07X3FX49X5NX6YNCYLNYQRYRA1EPyXmW111T083740930B1004023E6",
  "223C4623825239F1A3433343D935136CC2054S2304020A42221C2223D02314420D41209402211123B44224",
  "12226E843A1322322422221332234G224AH224192240122073224B862282C62F902245P06264616D656E6B",
  "6261656361656C60606R676365616667626ZWuWhWWWWWWYyWWWWWbgW00eWWeWWXWoWWWWWWWWWWWWWWWeYYW",
  "WW00YWWWfWmaWmaeWmqfeeWWmaaXXWeqWbXaXXWWY00eXYaXXWWWWXaeWXWWWaWcWimWWWWWWm00Zx//yj+lt+",
  "ltl+ktjll/+/ntzz/ct/nztmn//xV000FB9ABCD02EFG500"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : armIsa.Hints := _decH #[
  "XC421G021H02120K02020H0H041A0A12121A1I0D060A0A1402200H040H2214021A1K020K04000J0004120H",
  "0O0920010001009GV7N4Q5EHKHX09GLHLX91O9010D060F605309102334020G4743213153230E620B4120C4",
  "1200412024B20E4D2054I2242242512E0H06262626161656161616763626A61626E6hWWWWWWWW00eYWWWWW",
  "WWWWWWW00aWeeWmaXXeWWmW00YWWXWWaWWeXW00l/p/dd+/nzzl/+//V0004B9ABCD02EFG500"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : armIsa.Hints := _decH #[
  "b24210021A021C021002100I0E02020A020C020707080808170B07080C01010H1K111E05040400300L2A12",
  "1N0N021212020403060608020202020A0L044A02021D0406011704092K0K021I02121O0K0I0I0K040A0942",
  "1D21060101012G0O090A09010K02121O0K040A092O02021D21060101012G0O0O090A09240O0O0442100D04",
  "0611010411040A090413010301020902220406312104070913010301020924000400D0010001101NXA21X3",
  "10210HXIEX9C5JXCHOX7XJX59TX7UXEKXEPNINXAATX88X8XBJXCXGX23X4A2H0307NXIEX9CXEP5JYJX3NXAA",
  "TX8XBJXCXPX6XNX4Y5QY70Y7X8X7UY8SXGX2OX7XJX59TXCHXQVYEXD2OGN0210OXIEX9CXVS5JXQVY5QYEXDY",
  "7X8Y3NXCHOX7XJX59TX7UXEPYJX3NXAATX8XBJXCXPX6XNX4Y8SXGX24OGIAOe0492SXIEX9CYNGYTRXVS5JXQ",
  "VY5QYEXDY7X8Y3NYPAXCHOX7XJX59TX7UXEPYJX3NXAATX8XBJXCXPX6XNX4Y8SXGX2YMO0SaWWZW0004TXIEX",
  "9CZHX0YTRXVS5JXQVY5QYEXDY7X8Y3NYPAZEX9XCHZLKOX7XJX59TX7UXEPYJX3NXAATX8XBJXCXPX6XNX4Y8S",
  "XGX22GOTZW4226TXIEX9CaKX0YTRXVS5JXQVY5QYEXDY7X8Y3NYPAaHX9XCHaLKOX7XJX59TX7UXEPYJX3NXAA",
  "TX8XBJXCXPX6XNX4Y8SXGX22GOTZW4227OXIEX9CbGGYJX3NXAAT5JX8XBJXCXPX6XNX4Y51Y5QY70Y7X8X7UY",
  "8SOX7XJX59TXEKXEPXCHXGX20O0000NXIEX9CbGGXEKXEP5JbJOYJX3NXAATX8XBJXCXPX6XNX4Y5QY7X8X7UY",
  "8SXGX2OX7XJX59TXCH2RAN0222QXIEX9CbGGbQ0XEKXEP5JbJOYJX3NXAATX8XBJXCXPX6XNX4Y5QY7X8X7UY8",
  "SXGX2OX7XJX59TXCHbMAbR00QmWWW0005NYJX3XIEX9C5JXCHOX7XJX59TX7UXEKXEPNXAATX8XBJXCXGX2XPX",
  "6XNX4Y51Y5QY70Y7X8Y8S0N0000MXIEX9CbGGYJX3NXAAT5JX8XBJXCXPX6XNX4Y5QY7X8X7UY8SOX7XJX59TX",
  "EKXEPXCHXGX217M010XO080960E30C10D43237462004123H4223FB022477223HD2365223B96C3C63833I73",
  "581H03DH74324391523441233402214063412372690228432213C63EA3G73A44224214004244B224522217",
  "3223C72304522406231DK2240422D1022D16226B32304222406231DL2240422D1022D1B22FG02212022131",
  "225602256G221892233C42152641224D02263122490224H242BF3D3S42152641224D02263122490224H242",
  "BF3D3A42BF21EXS06262626262606161616060606060616160606060676664626361626A6160686M626162",
  "6262676A6460626A60616262676A6460636G666D686I6O6C6aWZiWcWWmWWYYWWcWWWWWcWiWWWWWWWuXmuWW",
  "WnmeWWWWWWWWmuWYqWeWWWW00XWWaWWWWaWWWeWWWWWWWWYWWWWWaWWWaWWWWWmWWWWWWWWWWWWWWWWWWWWWWW",
  "W00mWYeWYmYWaWaemYgWaeWXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00XaWYWWWWWWYWWcXWWWXY",
  "WaaWWXWWWeWmuWeWemWWWuXyWaWeeWWXmZgamW00Zh/+g/vl/w/vht/pk/xh/tl/yt/zz/vl//vd/tt/b///r/",
  "st+p+rd//vw////////V000JB9ABCD02EFG500"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : armIsa.Hints := _decH #[
  "YF5L0I0A0L140211120204021E021R021H021G02140303030314000C01010R010H010L0A0A0212021H0H0H",
  "0H0L0A0H02010505050L0406041808780B06093809341J0J13030I09021J3J141I09131404800302100305",
  "CNE4X05O7NOEX0GKV6JX1GBAUHRR0CY0007CY2QX0GKV4X05O6J7NOEXCCNEY0AY1H0C4000CNE4X05O7NY0AX",
  "CCOEY1HY2QX0GKV6J18CXW0100CNE4X05O7NY0AXCCOEY1HY2QX0GKV6J1BCXW010A7Y2QX0GKV4X05O6J7N07",
  "4000BY2QX0GKV4X05O6X97NOEXCCY1HY0A1IB4101DY2QX0GKV4X05O6X97NOEXCCZ2IY1HY0AZ4J0D400F080",
  "B80F60C30D152314A23211209422004220E4220G4H2212X22331XO230CA22C05200412014A22C062212X33",
  "6567626262626J6161616260606160616060606260606060606G6F606A6I656661696mWeiWWWWWWWuWbgrW",
  "WWWWWoWWXWWWWWWbW00YWaWWWeWWfaeWmWWWWWWWWWWWWWfamWWWWW00faYYWWaqXWWaWgWWWWbWeWmWYWWaog",
  "WWXWaH0aWWWmWWWeXWWWaWWdWlafnWWWWWWWWW40Z//jtvx//odz//p/X////mvl+l/v/xsxh//z/sD0004A9A",
  "BCD02EFG00"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : armIsa.Hints := _decH #[
  "ZJ54031I244A0A0A101J0J170718040O09040O090A00000A030303030O090G0K0002040O0920030448180B",
  "0B08083B1B0F0F0B083B1B0F0F0B083B1B0F0F0B0708060948180B0B080709020105230E0E0E090O090E11",
  "0E01040G0G0A0J0J230323030O090O09020207022O0910120L1303200300C00100010214C01000054C7R5H",
  "6NCI1O52117AQJ4C7R5H6NGOCIRJXAAU70Ar5003DQJXKX0XIK4C7R5H6NGOXHGCIXJX9RJXAA1EDYiL112EQJ",
  "XKX0XIK4C7R5H6NGOXHGCIXJX9RJXAAXOE0EgiL001EQJXKX0XIK4C7R5H6NGOXHGCIXJX9RJXAAXOE0EgiL00",
  "0EQJXKX0XIK4C7R5H6NGOXHGXOECIXJX9RJXAA17EayL110EQJXKX0XIK4C7R5H6NGOXHGXOECIXJX9RJXAA17",
  "EayL115EQJXKX0XIK4C7R5H6NGOXHGCIXJX9RJXAAXOE0EgiL00584C7R5H6NCIGOa9AaBJ08d200A14C01000",
  "4080060F30E1024Y7431130452241Y82240OH6C666462686C666G62676267626762606E626J636X2666D6m",
  "fWWgWeWWWWWWWWaWWWWWWXkWWYyXkWtWhmWWWWWWWWWWYfeycG0YWeaWmWWmWeWWaWWWWeWWaWWWWWWWWWWYWm",
  "WYWWWmaWWWWW00YnWaWWeYgWbWWWYeYWWaWWYmWWWWWWWWWnWfWXbgWfYeWWWe50ZWWWWaYWeeaaYYXXWmWWWW",
  "WWWmWWWWYiW00dz/uz/p//dvZ/n+Z/vlx//p//ul////////+y/blynZ/bvl///lL0002B9ABCD02EFG500"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192),
   (("kissat_search_propagate", [i64], [i64]), 848)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : armIsa.Hints := _decH #[
  "S3303031504150415041503081115030L090601010L640L0L023303071001000109020H3X3234318304327",
  "31133H060830610I414356368040H30I43228612265120841X36XeenY00mWWWWWW00XYqYYqXYaeL000Z///",
  "nutvWtzxtkL0007000"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 160),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 960)]

@[expose] def hint_vibesat_xorgauss_wasm : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1024)]

@[expose] def hint_vibesat_preprocess_m6 : armIsa.Hints := _decH #[
  "YJ300410031A1303100413000400031B1817044103000L010101040105000L200410040433030004130303",
  "00010650040410041304000400041003041003100313030300040004000300035300040004000300039001",
  "00010824E5X0152010054EV7RBT85X02505020434E5X0XHX903000034E5X0XHX903000334E5X0XHX903000",
  "724E5X002000024E5X002000814E0100060209492311XK2306E20A4X52260R22114XC65625116fWWWWWWaa",
  "XWWWYWafYeWWWXmWnWWWXmgmWYWeH0XXWWWWmWWWWWYWWWWWWaWYWWWWWWWW00faoWWWofbemmqfWqeYmWWXXg",
  "feWgaYWXaXWaoeqY40emWmWWWWWW00Z////jsx//+xjmk++tj+dlw///zzZil/htvdytz/sxkdxN000229A00"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_sparse_collect", [i64], [i64]), 416),
   (("kissat_compact", [i64], [i64]), 912),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1040),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1200)]

@[expose] def hint_vibesat_simplify_m6 : armIsa.Hints := _decH #[
  "H4004101310041003200413100400040000500100010024E6102000124E6X002000414E01000214E010004",
  "020944231342304022400eWYWaeWa40moWWWX10XWmeWnWmWG000X+j+/l+z+/+V00021900"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424)]

@[expose] def hint_vibesat_search_m6 : armIsa.Hints := _decH #[
  "YO2003100410120L13130310G0043003130300030003020402010600130402030201060202010602141400",
  "03000D0J0I0I00001004000209000000040209000013040004020600020004100013041300030000000013",
  "043004B00100010014E01000114E01000514E3IJA1030314E3IJA103035X9IXAJXBA4EXJ00500045X9IXAJ",
  "XBA4EXJ012501134X9IXAJXBA4E0400024X9IXAJXBA4E0400024X9IXAJXBA4E04000444EX9IXAJXBA04000",
  "302094YF2301422109YE6X361616D6C6R6I636///XeWWYn1080YXeWWWmgWYXYXeYaWeeWYaoWWmgXXaooYWW",
  "WWYmmea40XWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00/xyl//k/Z/vyhylut/ll/xsxlk/Zzzswxx////u+/l",
  "tN000149ABC00"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 864),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 256),
   (("kissat_rephase", [i64], []), 1120),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1456),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 112),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1168)]

@[expose] def hint_vibesat_solve_bytes_wasm : armIsa.Hints := _decH #[
  "R630303000900090000000B0L010502131407130304331000251300200100010944AOX9PETX01040105020",
  "A4K43013270209452318G2281A662626060606260606R6YoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00Z/+",
  "//x/YztvuoL000329A00"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 912),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1472),
   (("vibesat_search_m6", [i64], [i64]), 1504),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : armIsa.Hints := _decH #[
  "XJ530303080908090808080B0L0105061808080XE0XE0L0XE060XE0B0F090XF0XF0D0B060B0F0F1B101F0D",
  "0F0B0B061B0B7B0F060L3B0L500100010644052L187258402079XBX6R84052L187X1XEX6XFX6X90900009X",
  "BX6R84052L187X1XEX6XFX6X91B901009XBX6R84052L187X1XEX6XFX6X91F9010DX8230J8239I0G3473143",
  "5132336837K33638H020I40A263241215232286022H81223202384040H42692A263241215232286122483A",
  "2632412152322860E2742412152322862K72J0R66262606060626064606061646063606363606067636165",
  "6F606A6XeXmWgrgWWWmWWWWWWWWW00mXWWWWWWmYXYYWWYWWW00eWqWWWWmeWWnXWWXYXaL0mYWWWeeWWWeemb",
  "mXeo00Z///d+Z///+ld/+iawlzvuoL000A000"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1552),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6,
    hint_vibesat_search_m6, hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 208),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_sparse_collect", [i64], [i64]), 416),
   (("kissat_compact", [i64], [i64]), 912),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424),
   (("kissat_flush_trail", [i64], [i64]), 864),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 256),
   (("kissat_rephase", [i64], []), 1120),
   (("kissat_decide", [i64], [i64]), 112),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1168),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 912),
   (("kissat_extend", [i64], []), 16),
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
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 160),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
