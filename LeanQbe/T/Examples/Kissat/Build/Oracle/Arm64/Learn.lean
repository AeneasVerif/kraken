module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS18

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X1))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 2 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X14)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "83001000203140506100160010024626e1000X4000XyiN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints :=
  let h := _decH #[
  "ZG271814012909041605181A080B8C0636060D0E0504000E0F010F0G0F0F4H0541140E7I063C0J056H0H3H",
  "0E0C0K0L051B3M0204300406040E040B0406040E102E0214010402061005041F2A2N043804370208070601",
  "140E01050F0A08140104020610050610000B08140A341B060B0008J0014001000000000000000000000000",
  "00000254OO8NA67E94LFGP5K480567O84ONAE95LFG3H5O5O1667O84ONAE9UH4LFG36XO48484OO8NA67XSFX",
  "TGE9XUP08c400154OXUPE9XSFXTG05600084OO8NA67XSFXTGE9XUP1N8c4110B4OYGJO8NA67XUPE9XSFXTGY",
  "AIY6N1KBXpA110B4OO8Y6NYAINA67YGJXSFXTGE9XUP3CKLBXoS3729YGJ4OO8NA67XUPE9XSFXTG09Z9002FY",
  "GJ4OO8NA67XUPE9XSFXTGYAIZ3KZ8MY6NZE0ZEQ0F/p9001F4OYGJO8NA67XUPE9XSFXTGYAIZ3KZ8MY6NZE0Z",
  "EQ0F/pA00544OXUPE9XSF144610374OaT7aS8aGNaDAaL8aQ707ZO00244Ob5Fb78b6A164A10902001XN2322",
  "8230302230XO23145230304230241A230372230FC65626K6A6Q6G6N6B666J626XL62686hoWWYWeWXWddcuW",
  "WmYWWeaWWWdWdWWddWkkyXWWWWWkkWqeuL0eWWWWWWWWWYWWWWWWWWWemWWWWWWeXWWWWWWWWWW00YWWfWaaeW",
  "WWWWWYenWWWmYaWWmaeWWYWWWaemWWeWWaXWY00fmWmWWWWWWZZWWWWWWWWWWeWYZWZWWZZWccWWWWWWWccWaW",
  "W00d/w//x/Zbudte/////uvkz//+lxp/+dta//x///tkluWl//tylxV0003B567089ABCDE00"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 160),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints :=
  let h := _decH #[
  "YO3R171A1H1S1T161U0B3320059G0B0G000L0V1X00813111B030E000V0X10B6C2C0B0D050L012005110D0B",
  "4L0L0C0C0E2X20L3C0B1L01000508000003000B0000001X30E1B302405430B20140E1E040224700E300E0E",
  "2434230B0NM00000000ALUBA44DH7R97J6HTFS5N0A0000BLU7R97BA44DHJ6HTFS5N2Y01X310B01025LU7R9",
  "7DH5N1O50100ALUBA44DH7R97J6HTFS5N2X3OA0200BLUBA44DHJ6HTFS7R975NX4X31OB0106HX5OLUBA44DH",
  "7R97X4X3X8GJ6HTFSXN3XFX0XG8XI35N1LHXme0100IX5OLUBA44DH7R97X4X3X8GJ6HTFSXN3XFX0XG8XI35N",
  "XRX13LD0IXme0341JX5OLUBA44DH7R97X4X3X8GJ6HTFSXN3XFX0XG8XI35NXRX1XV02LDJfme0205ELUBA44D",
  "HJ6HTFS7R975NX4X3XN3XFX0XG80EeW0000IX5OLUBA44DHJ6HTFS7R975NX4X3X8GYIDXN3XFX0XG8XI310Ic",
  "aW0111JX5OLUBA44DHJ6HTFS7R975NX4X3X8GYIDXN3XFX0XG8XI3YK00JkaW0005BLUBA44DHJ6HTFS7R975N",
  "X4X30B00023DH5NZNO0300006ZNOLU7R97DH5N14601022DH5N0200012DH5N10201002DH5N204202003DH5N",
  "a2410301023DH5N2Y0Z/////VT10301023DH5N2Y0l///////////VT10301032DH5N10201010208FMQ6H656",
  "F636D69676X167606564626E6G6167656F676L6jnmWuYrgoWWWuiWcuWWWWWWXXuiWyWWWWXtWWWeqmWj+WxW",
  "rgL0aWWaeXWWWWenWYWoWWYWWmWeWeXXWWXYWWWWWenYWaYWWeWWWW00YWWYaWmWWWaemXWXWWnWWeWaaaWmmW",
  "enXXaWYaenWYXWWaWYWW00amWWeWWWYYWWeaWYeWWWWmWWWeWeiWWWWWpWYWemmWaWWfWWW00dul/xp+l///pk",
  "lz/y/+y//l/ptt++//kyyyt/xpkz/uz//p/x//V000055670800"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints :=
  let h := _decH #[
  "ZM371C1F0O16011H0H1000042N0N05021L0L042A0A0E0V326L0L0323030E0V34053B6I020N010I02001305",
  "0I2400040410051410040E140B140004041005110B040B240B160J411101310B040B040B040B16110A0E11",
  "040B0B140E14260600010400000B1604341B060B001N24010401160506340B1401L0014001000000000000",
  "000000000016485JBFCO77IH1A681017485JBFCOIH77K03DGA7Y83207485JBFCOIH77K02LA7Y82109485JB",
  "FCOIH77K09CE64DGA49Y84219485JBFCOIH77K09CE63DGA9Y8323A485JBFCOIH77K09CE6XE43DGAAY83246",
  "485JBFCOYBN771I68102748BFCOYKIYBN775J074000748BFCOYKIYBN775J074002748BFCOYKIYBN775J074",
  "006548YBN77BFCO1A5G100748BFCOZPJYKIYBN771A7C101848BFCOZPJYKIYBN77ZVA08C001848BFCOZPJYK",
  "IYBN77ZVA148C10A548aJACOYBN77054002448aJACOYBN1044112348COBF1632102040AF051aQ2071BD6XH",
  "6L626B60686F606Y56U6YXXmYWoWXkeWWjXWWWYWWWWWWdYWcWWeeYWgaaWmWYcWWWiiWWieWuoaL0enWWWWWW",
  "WWWWWWYWWmWWWWWWWWWnWaWWmaWYeWWW00aaWWoWWWWXWmWabaemYWfbWqeWWmonWWeYWmWWYeWWemoWWeoWXa",
  "WWm00mWWWWXcWeWaWWWWWWWWWWWYWWYWWYWWXWXWWWWWYWWWbaWWbWWgWW00//tt/Yh//h/z+//nrtc/x/jn+t",
  "l/++uyl/lv+d/uvh//kkh//kh/zt/+/V00008567089AB00"]
  { h with crossData := CrossOracleS18.cd_arm_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 160),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_reduce_purge", [i64], [i64]), 944),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 160),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_reduce_purge", [i64], [i64]), 944)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
