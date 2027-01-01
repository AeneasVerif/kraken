module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS15
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X3))]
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
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.slot 1 .w64), (.slot 0 .w64), (.slot 2 .w64),
  (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_analyze_literal : armIsa.Hints := _decH #[
  "X040111213240505160726080911010A1B081B00092B0B1B0B081B05072C0C1C0C5001D001000000000000",
  "0003000000254D5CC2H4P605Q0005Q6K646C656mcYXWuaYWmiewL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWW",
  "aWW00X///++//z/llnz//V0000000"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : armIsa.Hints :=
  let h := _decH #[
  "aA381A1E0C0B150F1E0G12090C0B0F1A0303071H1C111I1J0K5606060F2606072018002L0M140F1A353000",
  "060F0A0F0N0G0G3C080O0C0A1C0C0B070L0C0C0L2C090C0C2B090B0C090G0G1J1G1L1B1I2K1N111C14150O",
  "9E06060M200A090N0A1H080F2C11080M2504530F5C16141113200B0B150725080914040A14081604092B0B",
  "1B0B081B05072C0C1C0CI001D00100000000544D6PL2IE04600144D6PIEL22GL4A21184DIEJGT3X2CX416P",
  "L21L8c4100C4DIEJGT3X2CX416PL2X8JX0HX6IX9K2L4Cc4220D4DIEJGT3X2CX416PL2X8JX0HX6IX9KXB41L",
  "Dac41057Y5L4D6PIEL2JGT307XK0009Y5L4DIEJGT3X2CX416PL2169i810454D6PL2IEYNG05M00174D6PL2I",
  "EYNGYSOYOL07M00174D6PL2IEYNGYSOZ2B07M00314D5N1C4510500A4DZUBa0IZOJ6Pa3KZQGaEOL2ZSL6N1C",
  "453AfG6X01B4DZUBa0IZOJ6Pa3KZQGaEOL2ZSLaK35N1C45BXfG504Hb1NaJ54DZUBa0IZOJ6Pa3KZQGaEOL2a",
  "K3aI4aOEZSLaU0aG11CHXhc010401D0010554DbUCc41c90cH505Q00302001ZP630231332406220231242T8",
  "6566666E6T646F616A696E666266666Q6H6F616767676J6Q6K646C656eZXWmiYXWecajgmWWWWWWXmXmXWWu",
  "dYrhgrWWWuWuWmWaWWWdiWWZWsXmdYreWmYen40XWWWWWWaeeaWWWWWWWWmWWWWWWWWXaeWWXWWYWmaWWWYYWW",
  "WW00eeWWmaaYmmWWWWWWmWWWbWYaaoYWWWWWWWeYWYWWWmmWoaWWemmXWeYWWWXXaeYW90XWWWaWWWWYWWWWWW",
  "WWWWWmWmWWWeZWWWWWYaWeWeWWWWeWWZaWWXWoWmpWWWWpWeW40////ll/+/ttu+//////+l///r/xtshx////",
  "///lx/x/l++/+hp//kklz/lx///zzplu/D00034560700"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_analyze_reason }
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0F1C073B0B0F1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00001X46ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lV0000000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : armIsa.Hints :=
  let h := _decH #[
  "ZF4Q160R2L0G0S1D080A2P071D0D3D0A05075C0C3C0A05071D0F19076C053509040T0D0F2D1C0D091D0A0D",
  "0C0D091D277T0C340A390U000V350F2X02A1D0B3C0C070C074C0T0F0D0M0X00V0X0280X00P0P0P2A0D3C05",
  "1D1B183C0C0C1D1G0G070G0C0M0D2D082G0D0D0G0M0D2D081G251D0DK001D001000000000A6B6X14OA6AX2",
  "FG5REL8QBR1SAY3112C6B6X14ONPA6AX2FG5RELLS8QBR15CqB110C6B6X14ONPA6AX2FG5RELLS8QBR25DCqB",
  "232D6B6X14ONPA6AX2FG5RELLS8QBRX4D15DaqB114C4OFGA6AX2EL6B6X1NP8QBR5RLS1TCZd0110C4ONPA6A",
  "X2FG6B6X15RELLS8QBR3D4TCt2372DFGA6AX2EL4O6B6X1NP8QBR5RLSY8T0Ddd0001D4OFGA6AX2EL6B6X1NP",
  "8QBR5RLSY8T0Ddd0003A5RLS4OELFG8QBRNP6B6X12VUAy3230CFGA6AX2EL4O6B6X1NP8QBR5RLS45VU0CZd0",
  "4F1DFGA6AX2EL4O6B6X1NP8QBR5RLSYR53VU0Ddd037295RLS4OELFGZMU8QBRNP1X09f3111BZNX08QBRNPEL",
  "ZLV4OFGZMU5RLS1TBXv911465RLS4OELFGZMU06X300145RLS4OEL04300114O01000234Ob5Bb151G3410054",
  "Ob5Bb155RbLC2DG5C21604089052C430A311YI42A0211G221132211042A0211S561606X8646M686C666V61",
  "6X26463606A606R636660636762636762646XZWiWWiWXeygmkWuWmWWdWWdaqWWkZpmWmeWXWqWddWWWWyyWy",
  "mmXZ50mWWmmWXWWWeWYWWaWWaWWWaWWmWWWeYWeeWmWWWYWaWWWWaWWW00XWeXWeeWWmWWaWXWYYWYYWXWYWWe",
  "WXWWXWaaWeWWYnXYWWeWYWqW00XWaZWaWWeueWcWhWnXWZWWZWmWWcXnmWWWmWYWWZZWWWWiiWiWWWY00d//z/",
  "dz/ll/+///t/z/vv/xx/z/vull/z//y/tp/a//wyyx//h/x+d/V0002B56078BCDEFG00"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_large_on_the_fly_strengthen }
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : armIsa.Hints :=
  let h := _decH #[
  "ZD4L110R1L14000A5P0A06360A081D0F280815160G1D1D0P1C1C0M0C043D0D0D151505050F3C1A0D0F0C08",
  "0D0F2D1C0D091D0A0D0C0D091B0B0V0V5D0D0V0X01C1C1C180T3D0D061C0F1B0D1D0D0D091A0C0F2B0A1D0",
  "F250A1F0C0C0C0C0C1C0C1A1A1D0A0D1D0A0D0V1D0C5D0D18G001D00100000000056T4O5RDLBR2GP552300",
  "1G0011084OA16TG0F45RDLBR2GD8XK23194OA16TG0F45RDLBRJD1G9fK11694OXGPXBGDLBRX4PX3G6T5R1D9",
  "l0100C4OXGPXBGDLBRX4PX3G6T5RY35XN4XA61DCXl010594OXGPXBGDLBRX4PX3G6T5R09l000194OXGPXBGD",
  "LBRX4PX3G6T5R09l000194OXGPXBGDLBRX4PX3G6T5R09l000494OXGPXBGDLZBVBRZCX0X4PX3G09iG00164O",
  "XGPXBGDLZBVBR1C6G11374OXGPXBGDLZBVBRZTC1D7G10084OZBVBRZTCZR6XGPXBGDL1D8210464OXGPXBGaV",
  "CDLZBV06X0001060B1089052Q6626N6E646863636A64626A6C66616D646T636H6B5186B67676B6bgnWWmYf",
  "WWWiWcWeanWdXfaWoYWaWWmgWWWhWbZmqqqWWWyZmb50aWmWWWYXWWnWWWWWaWWWWWWXWaaWYWeWWWWWWWWXXa",
  "WmWW00mWWWWYWeoWWXWmmeoWaWWYWWWWWWWmYYWXaamYWWWWWXemoWeXW00feXWaWYWemWWZXWWWWWbWeWXWWY",
  "WfWnZWaaWWWWiXmW00+/////x/kx/yz+k/kuat//x//////+lxv/ypo/x//p//zkkx/lz/V0000856078BCD00"]
  { h with crossData := CrossOracleS15.cd_arm_kissat_binary_on_the_fly_strengthen }
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : armIsa.Hints := _decH #[
  "X25A081B14051A0010001404001A150A05351A051C0A0C1C0C140A043D1A06050F0D055000000030000001",
  "44DCB5C8604400314D0100014CB5CF586046000B76863696B6664686B60636YyWeaWmhmXaamoG0eeWYWWaX",
  "WWeWWWW00aaWXWWYWmWaeWXW50XWYiWWWWWfmWamWo00//nt/z//x+//tl/z/L0000000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : armIsa.Hints :=
  let h := _decH #[
  "bG7D081C0D1B0M0C35161411102B0D0D1C072C08090A14080604092D0D0D0D080D0C072D0D0D0D25161411",
  "102B0D0D1C072C080904040A14080604092D0D0D0D080D0C072D0D0D0D1605081X01S141T101V2U1G580G2",
  "P0B0B0M1D0A2C0805081R0L150B0A0B1C0709180D0Q081R080D0F0A081D1B0C1A0515051B0B051A1C0A0C2",
  "C1A0C1D0A0D1D0D1B0A0B2B1A050C0F0B0C0D180D0F0A081D1D0C1A0B1B0B1D0D0B1A1D0A0D1D0A0D0D0P2",
  "A180D0D080DI001D001000000000000000014O1G1010214O01000554ON5T1X2BXAC05Q00854OY65YC1YHBY",
  "PC05Q00324OZLG02000224Oa2X11P2011014O01000094Oa2X1ZMX3ZUX2a7UZSSZQX0a4Va0T35GL9G302AaG",
  "G4Oa2X1ZMX3ZUX2a7UZSSZQX0a4Va0T25LAX0204F4OZMX3b2Lb45b4X4aGGa2X1ZUX2a7UZSSZQX0a4Va0Tb1",
  "RaJP1BFue010614O01000634ObPDbIR03000214O01000144ObPDbIRbSC04800414O01000D02052N2062bD6",
  "30H31I32AQ22209234JI2332222J47229222223YN22J44229222223XR2221TG6XM636B646X16J636B646X1",
  "6P696X5686369696664676960636R686369676aWoYefeWWWWWWsWeeXWsWfXaaqWWWWaWWWWmXmmicsrgmWWW",
  "uWWiWYWWunrguWWuWWiWYWZYcrhWangL0XWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWnaXWmWWaWWWWWWX",
  "WWWWWWXWmmWWWWWWWWWWWXWmmWWWWWXWeW00aWmWWmYaWWmYoaWWXXWXWWaXWXYWWeXfYWeeoWmWaaYaWmWWWa",
  "WWWYaWWmeegYWWWWWWYaWWmefeeWWWWmaW00YeWfWWWWWeWoWWWWWoWXaWamWWWWaWWWWWWWWaWWWWWWWWeWWa",
  "WWWWeWWWWWWeWWaWWWXWWWWWWWW00ll//t+//+/xt/+/wxt//yj/z//tz/zx//lzjx/lkh+//ntxt+////t///",
  "xt/+/llZx//////xt/+/lill///+dt/V0005B56078BCDEFG00"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_deduce_first_uip_clause }
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_analyze_reason", [i64, i32, i32], [.bool]), 64),
   (("kissat_reset_analyzed", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 320),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 288)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
