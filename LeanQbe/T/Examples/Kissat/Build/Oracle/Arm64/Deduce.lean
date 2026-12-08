module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS17
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS18

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64),
  (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_literal : armIsa.Hints := _decH #[
  "X040111213240505160726080911010A1B081B00092B0B1B0B081B05072C0C1C0C5001D001000000000000",
  "0003000000254D5CC2H4P605Q0005Q6K646C656mcYXWuaYWmiewL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWW",
  "aWW00X///++//z/llnz//V0000000"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : armIsa.Hints :=
  let h := _decH #[
  "bA381A1E0C0D1B0F1E0G13090C0D0F1A0H0H071I1D1014016505050F0C0F25050J0K0C0F2J180C0F0J220K",
  "0C0F1A07012C0B34041B34041B34041C340405070F3C3404050F0A0F0L0G0G3D080D0C0A1C0C0B07020C0C",
  "022C090C0C2B090B0D090G0G1M1I1B141H2G11121C151D0E9J00000K2L0A040F09010A040F1B08040F0F2C",
  "12080K2D040F05040F5C15141113200D0D1B072B080914040A14081504092D0D1D0D081D0B072D0D1D0DH0",
  "01D001000000005446L36NIE0460014IE46L36N2G24C211846IEJGTHX2DX40L36N128c4100B46IEJGTHX2D",
  "X40L36NX0IX64X7122CBc42287YA2IE46L36NJGTH07XO0009YA246IEJGTHX2DX40L36N159i8102AYA246IE",
  "JGTHX2DX40YD1L36N15Au8105546L36NIEZVG05M001746L36NIEZVGa4Da0207M001746L36NIEZVGa4DaAB0",
  "7M003146512C5D10500A46b6Ob8Hb0ML36NbBGb2IbMEb4P612C5D4AZG6X08HcB1bRD46b6Ob8Hb0ML36NbBG",
  "b2IbMEbS4bQ5c0Jb4Pc6LbO21CHXgk010501D00105546d9CdF1dK0dSB05Q00604001023bHA303314322335",
  "3460A230241222253264XS4307311XB221092211XB86566666C6A6B6A69626B6265676767616E616A696E6",
  "66266666Q6E6662686B6167606A606P6Q6K646C656mcYXWuaYWmiewrWWWWWWWWiWiWWmWWXmkbgsrgWWXmXm",
  "XWWeWWWkuWZqknwdaWWWiWbmWiWZqreWmYen40XWWeWWXXWYWYWWWWWWWWXWeWeWWYYWYemWWqWWWWWWWfXWWa",
  "WYWWmWWWYYWWWW00mmWXWeebXWWWWWWWWmWaXeWmoXanaaWWWWWWWmaWaWWXXWXaeWWgWWWWWWWamoWYeXaWfW",
  "WWXXaeYW90YWWWeWWWWaWWWWWWWWWWWaWaWWWWWWmcWWWWWWeWuWuWWWWWWWceWXmcWuZaWWWaWWmWaWfmWWWZ",
  "WeW00X///++//z/llnz///////+l/pzl++hysitt//////+/t/t+/zz/ytd//X///////o+f/vlyt/b///zzpl",
  "u/D000528000"]
  { h with crossData := CrossOracleS17.cd_arm_kissat_analyze_reason }
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0F1C073B0B0F1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00001X46ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lV0000000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : armIsa.Hints :=
  let h := _decH #[
  "ZJ4Q160R2S0N0T1D080A2U071D0D3D0A05075C0C3C0A0D0F05070D0F19076C053509040V0D0F2D1C0D091D",
  "0A0D0C0D091D27750C3V0A0D0F390X0040X10D0F2X22A1D0B3C0C070C074C0V0F0D0K0X20X10X2280X20U0",
  "U0U2A0D3C051D1B183C0C0C1D1N0N070N0C0K0D2D082N0D0D0N0K0D2D081N251D0DI001D001000000000A6",
  "B6P4GA6AOFN5RES8QBR1TAY3112C6B6P4GNUA6AOFN5RESLT8QBR15CqB110C6B6P4GNUA6AOFN5RESLT8QBR2",
  "5DCqB237C4GES6B6PNUFNA6AO8QBR5RLT1VCZWS110C4GNUA6AOFN6B6P5RESLT8QBR3D4VCt2372DES4G6B6P",
  "NUFNA6AO8QBR5RLTY9V0DdWS001D4GES6B6PNUFNA6AO8QBR5RLTY9V0DdWS003A5RLT4GESFN8QBRNU6B6P2X",
  "1X0Ay3230CES4G6B6PNUFNA6AO8QBR5RLT4DX1X04CZWS4F495RLT4GESFNZMX08QBRNU1X29f3111BZNX28QB",
  "RNUESZLX14GFNZMX05RLT1VBXv911465RLT4GESFNZMX006X300145RLT4GES04300114G01000234Gb5Bb151",
  "N3410054Gb5Bb155RbLC2DN5C2160409A083C4302311YL4220211G22113221104220211U561606X764626N",
  "686C666N6B606X26463606A606R636660636762636762646YcWuWWuWYnurWyXmXWWWkWWkfeWXuWyyWaYWWe",
  "bWXvuWWWWyyWymmXZ50XWWXXWWYWWWmWaWWeWWeWWWeWXWWWWYWmYYWaWWWWeXWWWWWaWWW00YWmYWmmWXWWWe",
  "WYWaaWaaWYWaWWoWWeWWeXXWYWWWqamoWWeWYWqW00ZWicWiWXnmWWiW+WYWWcWWdWWWWuWkiWWWaWWmWWyuWW",
  "WWkiWkWWWY00l//x+lx++//z///l/x/pp/tt/x/pX+h//l//dzy/vd/+tokh//h/x+d/V0002B80BC9DEFGHI0", "0"]
  { h with crossData := CrossOracleS17.cd_arm_kissat_large_on_the_fly_strengthen }
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 128),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : armIsa.Hints :=
  let h := _decH #[
  "ZH4S100R1S15060A5U0A0D0F04340A0D0F080D0F280815160N1D1D0U1C1C0K0C043D0D0D151505050F3C1A",
  "0D0F0C080D0F2D1C0D091D0A0D0C0D091B0B0X10X15D0D0X10X21C1C1C180V3D0D061C0F1B0D1D0D0D091A",
  "0C0F2B0A1D0F250A1F0C0C0C0C0C1C0C1A1A1D0A0D1D0A0D0X11D0C5D0D18F001D00100000000056V4G5RD",
  "SBR2NU5523001N001108F54GA06VG65RDSBR2ND8X923994GXJUXENDSBRX7UX6N6V5R1D9l0100C4GXJUXEND",
  "SBRX7UX6N6V5RY65XQ4XD61DCXl010594GXJUXENDSBRX7UX6N6V5R09l000194GXJUXENDSBRX7UX6N6V5R09",
  "l000194GXJUXENDSBRX7UX6N6V5R09l000494GXJUXENDSZEX1BRZFX2X7UX6N09iG00164GXJUXENDSZEX1BR",
  "1C6G11374GXJUXENDSZEX1BRa0C1D7G10084GZEX1BRa0CZU6XJUXENDS1D8210464GXJUXENb2CDSZEX106X0",
  "001060D109A083S6626A6B676E646863636A64626A6C66616D646T636H6B5186B67676B6rgaWYWfaWWXmWu",
  "XWoaWybamYeeWmWYXeWWXiWqkYoomWWWkWZmb50mYWWWWeaWYaWWWWWmWWWWWWaWmmWeXWWWWWWWWWaemWaWWW",
  "00YWWWWWeXYeWWaYYXYeWmWWeWWWWWWYWeeWamoWeWWWWWbYafWYeXW00XWaWmWeWYeWWkWWWWWWWXWWaWWWWa",
  "YiiXnmWWWWdWXmW00Zx/////lzxl/ptvxzxWo///l//////v/ld/okh/l/+l//rvtb/vlz/V0000880BC9DEF0", "0"]
  { h with crossData := CrossOracleS17.cd_arm_kissat_binary_on_the_fly_strengthen }
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 128),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : armIsa.Hints := _decH #[
  "X25A081B14051A0010001404001A150A05351A051C0A0C1C0C140A043D1A06050F0D055000000030000001",
  "44DCB5C8604400314D0100014CB5CF586046000B76863696B6664686B60636YyWeaWmhmXaamoG0eeWYWWaX",
  "WWeWWWW00aaWXWWYWmWaeWXW50iWWWWWXmWWmWY00//nt/z//x+//tl/z/L0000000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : armIsa.Hints :=
  let h := _decH #[
  "bK7D081C0D1B0K0C35161411102B0D0D1C072C08090A14080604092D0D0D0D080D0C072D0D0D0D25161411",
  "102B0D0D1C072C080904040A14080604092D0D0D0D080D0C072D0D0D0D1C0U081T1X0151X1161X22Q1N580",
  "N2R0B0B0K1D0A2D080U081V0S1U0D0A0D1C070A090A180A0D0B081A0V080D0F0A081D1B0C1A0515051B0B0",
  "51A1C0A0C2C1A0C1D0A0D1D0D1B0A0B2B1A050C0F0B0C0D1A080D0F0A081D1D0C1A0B1B0B1D0D0B1A1D0A0",
  "D1D0A0D0D0R180D0D080DH001D001000000000000000014G1N1010214G01000554GN5T1X2BXAC05Q00854G",
  "Y65YC1YHBYPC05Q00324GZLN02000224Ga2P1R2011014G01000094Ga2PZMX3ZUOa7QZSX0ZQTa4X2a0X13UN",
  "S9G306E4GZMX3b2Sb4UaGNa2PZUOa7QZSX0ZQTa4X2a0X1b1VaJR1DEia010A14G01000634GbTDbMV0300021",
  "4G01000144GbTDbMVc0C04800514G01000C02083N2003bD630J31232AQ2230X54333341D22A22223312214",
  "YT22A22223312214XL2231TG6XM636B646X16J636B646X16P696XH686369696664676960636U686369676a",
  "WoYefeWWWWWWYuXXWaYuXaamomWWWWWeWWWWWmXmmicsrgmWWWuWWiWYWWunrguWWuWWiWYWZYcrhWangL0YWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmXWmWeaWWWWWWXWWWWWWXWmmWWWWWWWWWWWXWmmWWWWWXWeW",
  "00eWWWmYaWWmYoaeWWaaWaWWmaWaeWXWbaeYaYmqgWmWaaYaWmWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWm",
  "aW00eWXWWWWWWWWeWWWWWeWWmWYWWWWWWWWWWWWWWWWaWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWW00+",
  "///l//+/xt/+/wxtl//nt/t/+/t/tl/z/rtlxtw+ph+//ntxt+////t///xt/+/llZx//////xt/+/lill///+",
  "dt/V0005B80BC9DEFGHI00"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_deduce_first_uip_clause }
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 64),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 336),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 304)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 128),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
