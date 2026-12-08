module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X29))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X10))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X7)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.flag (LeanQbe.T.Arm64.ArmCond.gt)), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X23)))), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 2 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 4 .w64),
  (.slot 6 .w64), (.slot 3 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.le)), (.slot 14 .w64),
  (.slot 13 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 10 .w64), (.slot 9 .w64),
  (.slot 5 .w64), (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))), (.slot 18 .w64),
  (.slot 19 .w64), (.slot 16 .w64), (.slot 15 .w64), (.slot 17 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X9))))]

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
  "C12020002000000020000000000716060616061606000000XzJ0d/V0000000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : armIsa.Hints := _decH #[
  "D230304020103010300040004001001000110000005000jsaH0000000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : armIsa.Hints := _decH #[
  "6340526372508200000001361405215301001H6XsXG0mWW20eWa10oWG0dd/tT0000000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : armIsa.Hints := _decH #[
  "bA470306090A0A000B0C0002000000001D02060E3000210021002105060830050818000601061075060825",
  "08171F065G0E1A021C13060H0A00060700000B100I0301061E0E0B400I030E0105082E0E0B160H10000H02",
  "0J0G01060K1202110E080K260006351G0440030A08200E0E101J0J0J0L080A0857140E080A0807010H0E08",
  "0A08080E080A0810030E080A08000H0K0M0E080A082H0H01010M0C010202000B01010601010H000H0201I0",
  "03021003600000003AGC4LDAP2B9OD5NMO6P8Q15A0100ADAB9P2ODGC4L5NMO6P8Q15A0101BDAB9P2ODREGC",
  "4L5NMO6P8Q15B01038GCB94LOD5NMO6P8Q080000AGC4LDAP2B9OD5NMO6P8Q15A0102BGC4LDAP2XP1B9OD5N",
  "MO6P8Q15B01048B9OD5NMO6PGC8Q4L2JR80200BB9OD5NMO6PGS8Q4LYETYC7YCR4UJKMB0401CB9OD5NMO6PG",
  "S8Q4LYRCYETYCRYJM2JKC0204IB94LYRCODYETYCRYJMYIKZ0A5NMO6PGS8QYOAYLGYHJYP211IamW0100JYHJ",
  "YIKB9OD5NMO6PGS8Q4LYRCYETYCRYJMZ37YOAYLGYP2Z0A3E15JbWW030AHa6UB94LYRCODYETYCRYJMYIKZ0A",
  "5NaAGa9JMO6PGS8Q1EH010466P5NaRUGCaSR8Q2KM60200CaSRB9aU5aUVOD5NMOb0G6PaRUGC8Q3KMAC0303F",
  "aSRB9aU5aUVODb4AbKJ5NbLLMOb0G6PaRUGC8Q3KMEFe030H86Pd0K5NaRUGCd1MaSR8Q08000R04001023L63",
  "04313325YO41303830A1333463633773856233102073B4214236G221352213X0224112363Q225414277388",
  "0236304277388523691233AYI22111434335592234042A3234042A323412238922421223862296422A0XR7",
  "6060626062606263656464646B6763646F696D6H636R5116J6063616064636362656H666363636B6265636",
  "26762696265636160626R60606263626eWWWWWWbmWYnmXWqWWWmWWXWWZWWmXWYWWWYYebWeWgrgWWWWuWccc",
  "cWeWW10mWWWWWWWWXWXaWXWWWYWWWeWmWWWWfWWeWWWeWWmoeWWWaWqWWWWaemWqWWWWaWWW00amaWWWYeamaY",
  "fWfaaoWoeWoWWXaYWameWaWeammaYWeaemefaWWmYWgWWWXYaeWgWWWWYWXWK0YWomWWWWWWWWWWWWWWWWamWf",
  "nmWWWWWWWWWZWWXWmWWWWWaWYWeWWWWWWWWXWWWWWWWWWZeq00//ohp///xlolpvb/Wpoe+fl+h//ytx/o/d/t",
  "/do+/oZ/lqk/dbt/+/v/X///zvtd/X////x/y+70mW009BBCDE098FG7200"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : armIsa.Hints := _decH #[
  "XC6J1K041N0N1212160303030304030H060N041G082D0202100B04061202040D081G08040N100B0009003X",
  "01G0890010001000000000000000067M8CCKAJ5E6L1G60103A7M8CCKAJ5E6LEGJAGNHD0Aq0002A7M8CCKAJ",
  "5E6LEGJAGNHD0Aq000297M8CCKAJ5E6LEGJAGN09a00039AJ5EVN7M8CCK6LEGJA29D9e0233CX90AJ5EVN7M8",
  "CCK6LEGJAX5DXA00CXm1004080750GA0240C1A20B3120E3120D3B961616T64676C6364696E6YkWWWYWeWWW",
  "YWWWWWWWW50XXWWaWXWWWmaaWWW00mmYYWmoWomWmmgeoYrWWG0YnWWWWeWXmWWWWWWWWe00/+k/xx+kh+w/+k",
  "/Zkxur/+V0000BBCDE098FG7200"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : armIsa.Hints := _decH #[
  "YU421J0212030D0J0J10111C1N38030A060309091406020H081D0211140H020A0H02191J0B0N0N14021219",
  "06100C04022714020D0N022K2J09090B200I030413060J040C1D0202130D0D080J020204020C1K0K081904",
  "0M021006080302100680010001000000001G5EHJHVDLDPPNPO4K4T7X1FX29X3NCNQLX4JX53GMDGYW0342LR",
  "MSD5EHJHVDPPNPO4K4T7X1FX29X3NCNQQGLX4JX5X39VAX400LXWaW200CHDLDPX4X65EHVPO4K4T7X1FX29X3",
  "NQLX4JX5QGRMY391CHYXW4110MYIUY0A5EYHNLX4JX5YGDYGSDPX4X6HVPOQG4TRMY3X7XERXOL7X1FX29X3NQ",
  "2CKMXdWm3232NYIUY0A5EYHNLX4JX5YGDYGSDPX4X6HVPOQG4TRMY3X7XERXOL7X1FX29X3NQYLK1CNXdWm311",
  "1PYIUY0A5EYHNLX4JX5YGSDPX4X6HVPOQG4TRMY3X7XERXOL7X1FX29X3NQYLKYJCYOJYP91DPypme311I0834",
  "30B40C1083023EA223C3EE3013103273393A33B43DBX7438439302093120230423C24D820E312073A22AE8",
  "635D36137B6421A24BK2236N22B732248142842D5C6201272293P06264616D656E696261656361656C6060",
  "6R676365616667626ucWYuWWWWWWqmWWWWbgW00YWWYWWWeamWWWWWWWWWWWWWWeYYWWW00mWWYeaXWaXYWabY",
  "gYWWaXXWeeYbWbXaXXWWY00YWepWeeYWWWfYWYemWXWXmmmWWmWWWm00X+///Zlpz/pzx/prxhx//tyj/llvr/",
  "nztmn//xV000FBBCDE098FG7200"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : armIsa.Hints := _decH #[
  "XC421C021G02110L02020G0G041E0E12121E190B060E0E1402200G040G2014021E1L020L04000A0004120G",
  "0K084001000100000000000000009GQ7M4V5DHLHO9CLGLP1K9Y010D060GA0240B10233302073220F3B630F",
  "312324320D3120E31200312093B20F3D2023I2232242F0221H06262626161656161616763626A61626E6hW",
  "WWWWWWW00eYWWWWWWWWWWWW00aWeeWmaXXeWWmW00YYWfYWaWWebW00X//p/dd+/nzzl/+//V0004BBCDE098F",
  "G7200"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : armIsa.Hints := _decH #[
  "b64210021N021K021002100A0X802020N0N0K0207070F0F0F170X9070F0N0K0K0K1XA1XB1D0X9040400300",
  "H22101E00021210000403060600010101010J0H044M02021B04060G1004082C0C001J02121A0J0J0C0C040",
  "M082J02021B2A060A0A0A2E0J080M080J0J02121L0J040M082A02021B21060101012E0A0A080M0824120J0",
  "42A0202100B040612020412040A0804130203020G08022204063020040208130203020G0824000400E0010",
  "0011000000001NXC22J10210FXIDX9N59XCKOXDXJQ9RX7X6XEPNANXCARX8OJSXGXE3UJGFY0307MXIDX9NXE",
  "P59YJVNXCARX8OJSXPGXNUY5XFY7CX7X6Y8X7XGXEOXDXJQ9RXCKXOX1YE02AEMecW0210PXIDX9NXVX759XQX",
  "2Y5XFXOX1YETY7X4Y3XGXCKOXDXJQ9RX7X6XEPYJVNXCARX8OJSXPX3XNUY8X7XGXE4AEJMPev44D2TXIDX9NY",
  "NEYTGXVX759XQX2Y5XFXOX1YETY7X4Y3XGYPMXCKOXDXJQ9RX7X6XEPYJVNXCARX8OJSXPX3XNUY8X7XGXEYMA",
  "0TeWYdaO004UXIDX9NZHX5YTGXVX759XQX2Y5XFXOX1YETY7X4Y3XGYPMZELXCKZLCOXDXJQ9RX7X6XEPYJVNX",
  "CARX8OJSXPX3XNUY8X7XGXE2EJUelaS226UXIDX9NaKLYTGXVX759XQX2Y5XFXOX1YETY7X4Y3XGYPMaHCXCKa",
  "LJOXDXJQ9RX7X6XEPYJVNXCARX8OJSXPX3XNUY8X7XGXE2EAUelaS227MXIDX9NbGEYJJNXCAR59X8OJSXPGXN",
  "UY55Y5XFY7CX7X6Y8X7OXDXJQ9RXEPXCKXGXE0MekW0000NXIDX9NbGEXELXEP59bKJYJVNXCARX8OJSXPGXNU",
  "Y5XFY7CX7X6Y8X7XGXEOXDXJQ9RXCK2MANYXmW0232QXIDX9NbGEbR0XELXEP59bKJYJVNXCARX8OJSXPGXNUY",
  "5XFY7CX7X6Y8X7XGXEOXDXJQ9RXCKbNAbS00QqZWW8005LYJJXIDX9N59XCKOXDXJQ9RX7X6XEPNXCARX8OJSX",
  "GXEXPGXNUY55Y5XFY7CY8X70LyWa0000LXIDX9NbGEYJJNXCAR59X8OJSXPGXNUY5XFY7CX7X6Y8X7OXDXJQ9R",
  "XEPXCKXGXE12LacW010XE080BA0F40D10C33238302003220832209312373342H72I8R23IE3G13030J31632",
  "K3633953GL3JM62241043D33E902353423H3123F304073235063532A825F02265H2339083393433B73CF22",
  "23D140F3245B42A824962252620239223H1427B2FC123AEN223H162EA27B2FC022EA6223J2207312023422",
  "3H1427B2FCQ223H1427B2FCD421E24F32293H42AF24GB2293A82352662K7259842EI361S82352662K72598",
  "42EI361A22EIXS062626262626061616160606060606161606060606766676361626A6160686M626164606",
  "2676A6460626A60616262676A6460636G60666D686I6O6C6eWcuWiWXWWWaaWWWXWWWWcWiWWWWWWWuXmWWWW",
  "nmeWWWWWWWWmuWYqWeWWWW00YWWeWWWWeWWWmWWWWWWWWYeWWWWaWWWamWWWWmWWWWWWWWWWWWWWWWWWWWWWWW",
  "00XWWamWbWaWeWenWaqWeeWXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00YeWaWWWWWWaWWiZWWWXY",
  "eaaWWXWWWfWmuWiWemWWWuXyWaWeeWWXmZgqmW00kt/yr/o//r/otl/cz/st/ll/yt/zz/vl//vd/tt/b///r/",
  "st+p+rd//vw////////V000KBBCDE098FG7200"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : armIsa.Hints := _decH #[
  "YD5H0N0D0H1400121000040219021J0210021K02140303030314000G02020J0J020J0H0D0D021202110101",
  "010H0D0702010505050H0406002F7X906083X908341J0J13030N08021J3J141N0813140490030210035000",
  "00005CN94C5E7AO9X0KKQ6MX1KBDUPRJ0CZ1007DY2OX0KKQ4C5E6M7AO9XCGN9Y0DY17Y1P0Dm6000CN94C5E",
  "7AY0DXCGO9Y1PY2OX0KKQ6M1X9CXm1102DN94C5E7AY0DXCGO9Y1PYA0Y2OX0KKQ6M1X9DZW11067Y2OX0KKQ4",
  "C5E6M7A076000BY2OX0KKQ4C5E6M7AO9XCGY1PY0D1NB6101DY2OX0KKQ4C5E6M7AO9XCGZ1NY1PY0DZ3J0D60",
  "0E0A0050EA0G40C1073H2323020D322093220F31230302083H223272230Q4305311Y523330201362250A22",
  "12X336567626262626J61616162606061606160606062606060606069626F6A6I656661696mWeiWWWWWWWu",
  "WgrgeWWWWoWWXWWWWWWbW00YWaWWWeWWfaeWqWWWWoWWWWWWWfamWWWWW00faYYWWaqXWWaWgWWWWfeWmWYWWa",
  "ogWWXWaH0mWWaWWWmWWWeWWWWeWdWlafrXWWWWWWWW40d//jtvx//odz//p/X////bl+l/v/xsxh//z/sD0004",
  "ABCDE098FG700"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : armIsa.Hints := _decH #[
  "ZI540319244E0E0E151N0N100017040K08040K080E05050E030303030K080M0C0L0F0A040K08200340100F",
  "0F00003F1F0X90X90F003F1F0X90X90F003F1F0X90X90F0706084F1F0X90X90F0708020105230D0D0D080K",
  "080D110D01040E0E0A0N0N230323030K080K08020200022K0810120H1303200300F0010001000000000000",
  "0000000000214J01000054J7G5P6OC91K52117A4J7G5P6OGKC9RNXAEQNU00AwI003DXKQXIC4J7G5P6OGKXH",
  "MC9XJLRNXAEXLA1DDbcA112EXKQXIC4J7G5P6OGKXHMC9XJLRNXAEXLAXPD0EjcA001EXKQXIC4J7G5P6OGKXH",
  "MC9XJLRNXAEXLAXPD0EjcA000EXKQXIC4J7G5P6OGKXHMXPDC9XJLRNXAEXLA17EgkA111EXKQXIC4J7G5P6OG",
  "KXHMXPDC9XJLRNXAEXLA17EgkA113EXKQXIC4J7G5P6OGKXHMC9XJLRNXAEXLAXPD0EjcA00584J7G5P6OC9GK",
  "a8AaAN08d200A14J010005040FA093A4301314342K0261XP232652232OH6C666462686A62666D626762676",
  "267626E626J636X2666D6YXaWXeXWWWWWWWWWmWWWWWWbuWWtWhmbuYyWWWWWWWWWWYfeycG0eWWWWWWWWWWWW",
  "oWWWXWWWqWWWWWWWWWqXWWYWWWmaWWWWW00gaWmWXWfeWqWWWfWeWWmWWgWWWWWWWWWYWoWXbgWfYeWWWe50YW",
  "WWWWWWWWWiWWWXmeWcXZWnmeuaXWWWWWWmWWWWYiW00d/t/Zt+l/y/al+dul/b/l/+l//X/////////v+hlynZ",
  "/bvl///lL0003BBCDE098FG7200"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 272),
   (("kissat_assign_unit", [i64, i32], [.bool]), 224),
   (("kissat_search_propagate", [i64], [i64]), 928)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : armIsa.Hints := _decH #[
  "S33030310041004100410030E1110030H080601010H640H0H0033030720010001000000007040640B3X563",
  "01314326040540A11433A3450206432254122A31X36XeenY00mWWWWWW00XYqYYqXYaeL000d///nutvWtzxt",
  "kL00052BC00"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 1056)]

@[expose] def hint_vibesat_xorgauss_wasm : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1120)]

@[expose] def hint_vibesat_card_uf_find : armIsa.Hints := _decH #[
  "8610422010442010430010001102455210221112604522121221020A329686cWiE0YWWY00XWYX00cWi60Xz",
  "/xzV0000000"]
@[expose] def ext_vibesat_card_uf_find : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_card_refute : armIsa.Hints := _decH #[
  "c920041004100310031X80H10080G1N1C1XH1E1915171D060A0H010B020B0F0B0B0X90B060606060606060",
  "6060606060606060606062131313131320608720832021003200A0A101J0J000B000B0J0L4841140A08010",
  "1080A08140A0812030A08010102040A082004000000032003340A08313F0H01006210020A081M0840040A0",
  "80242040A081102040A080A08400103020810060005020813171X8064M0L1A021013060A02060X901010B5",
  "20I0314013203320H12040F170831050B140M0441250302080132080J0H160206X10010001000000000000",
  "0006FX19VEX35X3OX57X5Q4KRCPNIX8IPNGTXHTVX7D0F0000GIX8IPX7DX57X5QX35X3OX19VE4KRCPNNGTXH",
  "TV2Y0Z/////VXI12G0101HIX8IPX7DX57X5QX35X3OX19VEX9A4KRCPNNGTXHTV2Y0l///////////VXI12H01",
  "06KIX8IPX7DX57X5QX35X3OX19VEX9AXB1XD24KRCPNXFFNGTXHTVXIX90K0002KIX8IPX7DX57X5QX35X3OX1",
  "9VEX9AXB1XD24KRCPNXFFNGTXHTVXIX90K0002JIX8IPX7DX57X5QX35X3OX19VEX9AXB1XD24KRCPNXFFNGTX",
  "HTV0J0002JIX8IPX7DX57X5QX35X3OX19VEX9AXB1XD24KRCPNXFFNGTXHTV0J0002JIX8IPX7DX57X5QX35X3",
  "OX19VEX9AXB1XD24KRCPNXFFNGTXHTV0J0002JIX8IPX7DX57X5QX35X3OX19VEX9AXB1XD24KRCPNXFFNGTXH",
  "TV0J0002JIX8IPX7DX57X5QX35X3OX19VEX9A4KRCPNXB1XD2NGTXHTVXFF0J0002IIX8IPX7DX57X5QX35X3O",
  "X19VEX9A4KRCPNNGTXHTVXB1XD20I0007AIX8IPX19X35X3OVE4KNGX7DPN11A0100DX19VEX35X3OX5Q4KRCP",
  "NIX8IPNGTVX7D21MD0200EX19VEX35X3OX5Q4KRCPNIX8IPNGTVX7DZAM11E0103IX35X3OZAMZVLX57X5Q4KR",
  "CPNIX8IPZUJNGTXHTVX19VEX7D20AI820BMX35X3OZAMZVLX57X5Q4KRCPNIX8IPZUJNGTXHTVX19VEX7Da6Aa",
  "T1aTTaU20MXmWW8001MX35X3OZAMZVLX57X5Q4KRCPNIX8IPZUJNGTXHTVX19VEX7Da6AaT1aTTaU20MXmWW80",
  "01LX35X3OZAMZVLX57X5Q4KRCPNIX8IPZUJNGTXHTVX19VEX7Da6AaT1aTT0LXmWW800684KIX8IPX19VENGX7",
  "DPN080000AIX8IPX19X35X3OVE4KNGX7DPN1AA01076NG4KX7DX19VEPN156010084KIX8IPX19VENGX7DPN22",
  "5802040000000BNGdSX8dSO4KdQ7dQPX7DX19VEPNdNV3QJCB0301Ce80NGdSX8dSO4KdQPX7DX19VEPNdNVe0",
  "C1JC0103F4Ke80NGdSX8dSOdQPe0CdNVdVJe5AX7DPNe2MX19VE1FFm0110GdVJe80NGdSX8dSO4KdQPX7DX19",
  "VEPNe0CeFX9e5Ae2MdNV415F7GeW04D2HdVJe80NGdSX8dSO4KdQPX7DX19VEPNe0CeFX9e5Ae2MdNVeM71FHY",
  "eW0118D4Ke80NGdSX8dSOdQPX7DX19VEPNe0CdNVdVJ0D0000G4Ke80NGdSX8dSOdQPe0CdNVdVJe5AX7DPNfN",
  "MX19VE2Y01XI12Gm011M02083X9830M31A32533IbS42522I3XJ2344O235304013235442M02A1082M02A125",
  "22I3Q42M02A1082M02A12522I3S22M0222A1122A1422M0522M0X2A13330531M32333AB22M1222M11221202",
  "2M1YP22A3A2321XEX863636363666Y367676767676I6F6367636F64636768696C6N6P61646C6D6662656B6",
  "75116F6E636X1656G6D6964676kWZkWWXuWWnuyeYWWWaamgWWmWuWWYWdWWiWWXkydkWWmiWWXmWWXWaWWXid",
  "mWYnmnWgrmWrYqgngbfWWWWWWWWWWWWWWWWWWrgrXYaeH0XWWaWaWWWmWYWWWWWYWWaamWWWYWYWWWWWWWWmWo",
  "WWWWWWWWWWWWWWWWWWWmXWWWXYWWaWaWWXeWWWWWWWWWmWWWWWWWWWWXYenYaWWWWWWW00oYYWYeWaeeXWYaYW",
  "neaYYeWXWnWXaWeamamWfWXXWWWWWamXWYWaXaXaYefWoWeWnWWYWYWWWqWWWWWWWWXegYmqbXegYmqnaenYWW",
  "WaenY40dWXcWWWuWWWuceWWXmaWmWWaWYWWWeWZWWWWWWcaZcWWWWWWWmWmWWaWeXaWWeXnmaWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWW00//+hvv/vl/tlly/xtx+zltvxl/z+ypyt/dolo//b/yy//y//o/z/x/tytyt",
  "vlakh/l+j//x/v//+Z////////zlhw+trzlhw+sbpcjx///nkzxN0006BBCDE098FG7200"]
@[expose] def ext_vibesat_card_refute : List (SigEntry × Nat) :=
  [(("vibesat_card_uf_find", [i64, i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vibesat_preprocess_m6 : armIsa.Hints := _decH #[
  "YJ300410031E130310041300040003131X91F17044103000H1101040109000H20041004043303000413030",
  "30001065004041004130400040004100304100310031303030004000400030003530004000400030003C00",
  "100010000000000000000000000924D5P192010054DX17TX9VF5P2905020434D5PXJ903000034D5PXJ9030",
  "00334D5PXJ903000724D5P02000024D5P02000814D010004020B392301Y620C3Y122104XF65625116YeWWW",
  "WWXXWeWWWmXYeoWWWWiWaeWaWiYqWWYWeH0eWWWaWWWWWWmWWWWWXWWmWWWWWWWW00YfamWWaofgaabYebYWqW",
  "WWegogWYnWmWfWeXaoeqY40YaWaWWWWWWW00l////xjs///sxiZttrxlnx+t///lexZ/wz+f/b/lzsxkdxN000",
  "13BCD00"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("vibesat_card_refute", [i64], [i64]), 144),
   (("kissat_sparse_collect", [i64], [i64]), 464),
   (("kissat_compact", [i64], [i64]), 1008),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1136),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328)]

@[expose] def hint_vibesat_simplify_m6 : armIsa.Hints := _decH #[
  "H400410131004100320041310040004000070010001000000000000000024D6102000124D6O02000414D01",
  "000214D010004020B34231442303022300eWYWaeWa40moWWWX10XWmeWnWmWG000d+j+/l+z+/+V00021B00"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424)]

@[expose] def hint_vibesat_search_m6 : armIsa.Hints := _decH #[
  "YQ2003100410120H131E1303G0040003430300030003020402010600130402030201060202010602141400",
  "03000B0A090900001004000208000000040208000013040004020600020004100013041300030000000013",
  "0430040003D0010001000000000000000014D01000114D01000514D39AE1030314D39AE103035XB9XCAXDE",
  "4DXJ00500045XB9XCAXDE4DXJ012501134XB9XCAXDE4D04000244DXB9XCAXDE04000244DXB9XCAXDE04000",
  "444DXB9XCAXDE040003020B3YJ2301422109YI6X561616D6C6T6L636X//+YWeWYn10YWWWWWWWWWW80oWgWW",
  "WWmYmWmemYmaeWmmWafaWXWbWmofeXaWWWWqWmea40eWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWW00d/+x/Z//",
  "++/u/+lY/u/nl++//tjs+z/n++xjlzt///+d+/ltN00014BCDE00"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_reorder", [i64, i64], [i64]), 320),
   (("kissat_rephase", [i64], []), 1136),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1456),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_restart", [i64], []), 208),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1248)]

@[expose] def hint_vibesat_solve_bytes_wasm : armIsa.Hints := _decH #[
  "X0630303000800080000000X90H01050A13140913030433100025130010002513004001000100000000944",
  "EOAPDT9104010044EOAPDT9040003020C3K2306020B3B662626060606260606R6C6qmYoWYWWWWWW00aWmWW",
  "WWW00YWgnaYXaL0Xio00X//t/+//x/YztvuoL00014BCDE00"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 992),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1472),
   (("vibesat_search_m6", [i64], [i64]), 1504),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : armIsa.Hints := _decH #[
  "XH5303030F080F080F0F0F0X90H0105061F0F0F0XJ0XJ0H0XJ060XJ0X90X8080XH0XH0B0X9060X90XA0X81",
  "X9101X80B0X80X90X9062X97X80H0H3X80H6001000100000000644052L18725F402079XBURF4052L187X1X",
  "JX6XHX6P0900009XBURF4052L187X1XJX6XHX6P1X8901009XBURF4052L187X1XJX6XHX6P1X89010BXIK30I",
  "31532A33334435K36J37638H391020M30A2512A2233244219022K51224402353040K32362A2512A2233244",
  "219122153A2512A22332442190E2I02512332442672H8219Q6626260606062606460606164606360636360",
  "60676361656F6A6qWuWgrgeWWmWWWWWWWWW00eWqWWWWWmYXYYWWYWWW00aWgWWWWmeWWnXWWXYXaL0eWWWWei",
  "WWWeembmXio00Z///p/X///+ld/+iawlzvuoL000A000"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1552),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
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
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 272),
   (("kissat_assign_unit", [i64, i32], [.bool]), 224),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("kissat_lucky", [i64], [i64]), 1424),
   (("kissat_sparse_collect", [i64], [i64]), 464),
   (("kissat_compact", [i64], [i64]), 1008),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1328),
   (("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_has_elim_candidates", [i64], [.bool]), 0),
   (("kissat_eliminate", [i64, .bool], [i64]), 1424),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("kissat_restarting", [i64], [i64]), 128),
   (("kissat_reorder", [i64, i64], [i64]), 320),
   (("kissat_rephase", [i64], []), 1136),
   (("kissat_decide", [i64], [i64]), 160),
   (("kissat_restart", [i64], []), 208),
   (("kissat_switch_search_mode", [i64], []), 192),
   (("kissat_analyze", [i64], [i64]), 1248),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 224),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 992),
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
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
