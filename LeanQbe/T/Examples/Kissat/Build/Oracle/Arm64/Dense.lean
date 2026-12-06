module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS25
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS26

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X14))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.slot 7 .w64), (.slot 8 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.le)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "O4031010130000213000425160701070228211601070705042001500103369M3N027530200756B6851052C",
  "5105216hWWsXXuT0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V0000000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : armIsa.Hints :=
  let h := _decH #[
  "aH45061506150615061506050615110412060506661A1B1C0C85061D0D013E120F192505082G4707080508",
  "2G05080105050E050506050D0H0I470705050F050J061K0804090104090901041K0811031900003L0L0006",
  "0J0F55050K080M0F0M0M0N023N020L050F0K08050K08020J0F5L000K081K082O01050O0704203909070416",
  "0O082906190827061805050O0O0O1O0504K00150010034P5K6E03000334P5K6E153010134P5K6E03000234",
  "P5K6E03000524P5K02000244PXAAXFCXCB1O401015XAAXFCXCB4PXQO0500028XAAXFCXCB4PXQOY1EXSDXT1",
  "08b000074PXQOY1EXAAXFCXCBXSD0740009XAAXFCXCB4PXQOY1EXSDXT1Y69159b011794PXQOY1EZ6HZ7IZ5",
  "DXAAXFCXCB1K9S11014P010001B4PXQOY1EZ6HZ7IZ5DXAAXFCXCBZ8KZC70BXmS003E4PXQOY1EZ6HZ7IZ5DX",
  "AAXFCXCBZ8KZD7ZC7ZIJZH50EYmS000E4PXQOY1EZ6HZ7IZ5DXAAXFCXCBZ8KZD7ZC7ZIJZH50EYmS008J4PXQ",
  "OY1EZ6HZ7IZ5DXAAXFCXCBZ8KaE0a69a31ZD7aCLa43ZC7ZIJZH50JYmmS00B4XAAXFCXCB4P1O401135XAAXF",
  "CXCB4Pc1519501006XAAXFCXCB4Pc15c01176010106001023045VYU6D6K6868616562606I6L696A6A62616",
  "4646D646461676A6161676E6A6H6B51iWcWediWWWWWXxWWWWWWyWWWXxWXuoWWWWWWWWyWWWWXmWycXqXkWZ/",
  "oqWWbgmWWYmWnYa10YWWYXWWmWWWWWYaeWWenWeWaXWmmWWeWWWaeWWnYWWWWeWXWYWWWmXaWWWWWWmWWWWWWm",
  "WaWWW80XWWXWmmeoWXWWXWaWWaemamYWmeeWWamWWYXWeememWWaWWoXaWeeWoWWeWWWWaWWWaqeaYaem40XWa",
  "WYWWpaWWWWWWvYWWWWWiYaWWvYaumWWWWWWWeiWWeWWWWiWWmWceWWWWWWWWWWWWWWWWW00lz/yz+k/kudi//y",
  "/p//pklo/x+/dd//ol//vz/lklk///t/+hyt/ll+x//l////t///sdltxtk/N0000A4206789ABC00"]
  { h with crossData := CrossOracleS25.cd_arm_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_flush_large_watches_dedup", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400)]

@[expose] def hint_kissat_enter_dense_mode_extended : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 944)]

@[expose] def hint_kissat_enter_dense_mode_cong : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 944)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 944)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "N35061506050622050617021706070606051704120605064001500105000000324PH502000114P01000102",
  "0450qeWWXWWeeXWY50mWW00YgaanXYeeeG000Z////xZtszzxllkV00001400"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_flush_large_connected", [i64], []), 64),
   (("kissat_watch_large_clauses", [i64], []), 224),
   (("kissat_search_propagate", [i64], [i64]), 848)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #[
  "N35061506050622050617021706070606051704120605064001500105000000324PH502000114P01000102",
  "0450XemWWYWWmmYWY50XWWW00aqefYYammeG000d////sdljxxs+/kV00001400"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_flush_large_connected", [i64], []), 64),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_watch_large_clauses", [i64], []), 224),
   (("kissat_search_propagate", [i64], [i64]), 848)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints :=
  let h := _decH #[
  "cR2E1M0M0E0Q132R191S1K2707073N0N0NF83901160Q2T0U0T0709081V0X03J1P040J07080069090807081",
  "10G0207080L0F070816070607070607120700060F4101010L041L0L022L0L013101010L041L0L022L0L013",
  "101010L041L0L022L0L013101010L041L0L022L0L09010F084101010L0409081L0L0209082L0L09080X007",
  "070J082202082702080907010F01000F011006000J0L0T0X10T0X141160106010102260101390929072707",
  "080808083P000Q2G0X20T0J070L04082L12080L0X10F0L1X1060X10U0V0X00X00030160006000002260909",
  "29092907270708080858J0015001020000000745AEX1ND39MMKKS1770100745AEX1ND39MMKKS1770107DD3",
  "45XTUAEX1N9MMKKSYCJY3VY4X0Y8JYAP0DZW00009XUT45XTUAEX1ND39MMKKS2LP90230FD345XTUAEX1N9MM",
  "KKSYCJY3VY4X0Y8JYAPXUTYF03LX17FZW0377CD345XTUAEX1N9MMKKSYCJY3VY4X0Y8J0CZW0004BXTU45AEX",
  "1ND39MMKKSYCJY3VY4X00BXW0001EXTU45AEX1ND39MMKKSYCJY3VY4X0Y8JZF7ZG019EZW0110EZF7D345ZG0",
  "XTUAEX1N9MMKKSYCJY3VY4X0Y8J19EiW0112FZF7D345ZG0XTUAEX1N9MMKKSYCJY3VY4X0Y8JZJ90FyW0002F",
  "ZF7D345ZG0XTUAEX1N9MMKKSYCJY3VY4X0Y8JZJ90FyW0002FZF7D345ZG0XTUAEX1N9MMKKSYCJY3VY4X0Y8J",
  "ZJ90FyW0002FZF7D345ZG0XTUAEX1N9MMKKSYCJY3VY4X0Y8JZJ90FyW000IGXTU45AEX1ND39MMKKScOPdFX3",
  "dGX4d27d19dELdDJdC00Gae0002FXTU45AEX1ND39MMKKScOPdFX3dGX4d27d19dELdDJ0Fae000EHXM145AEX",
  "1ND39MMKKSeOPfLX3fMX0f17f0JfKVfJUfIX1XL90HYae0002FXM145AEX1ND39MMKKSeOPfLX3fMX4f17f0Jf",
  "KVfJU0Fae000H02003g9237D1238EX1E34F30533G31H32I35J36302250542362K832217342G32F4262H12I",
  "22J5Y3237LK238LCE34K30533G31H32I35J36302250542362K832217342G32K4262H12I22J5X7L676M6861",
  "646B62686A64626E66686I6A6B6A6B6A6B6A606G65636967606XQ6A696A6T6XQ6A686A6reWWZZWqZWWXhWW",
  "mWbmWWuWYqWWWZZWsXmWWsuWYWWWiWWWWXmWmWdWWZWmZmiYWkXmeXucXWdWWaWWWmWWWaWdWWtaWufm///Znr",
  "fq20XWWWWWWWWWWWWWWWWWWWYWYaWWWnWWWWWWWWWWWWWWnWeWmYWYWYWYWWYWWeaWWXWmWWaYWWWmeWWmmYWm",
  "WeXWWmWWWWWWWWWWWWWWWWW00mWWnYWWWWWaXYWWYYXeXebYWWWenYWWWWWYWnWWWeembWgnWXWXaXaWXeWaYW",
  "WWmeWWYXWWWeaWYeeXWfWamomfWYaWXWYmXWWWWWWYX00XWWWWWWWXWWWWWWWWWWWWWWWXWWWWWWWYeWWWWWWW",
  "WaWWmWmWpWaXWmXuaYWdWmeWyYXWZWWWWWWWWWWWWZXWZaWeWmWWWfnWWW00Z+//+zx////ttzx//xxzlzlnu/",
  "//kzx////xx+z///lk/r/ez/y/ytyt/yd/tx//+/l//xz///lt/vllz/j/oke/b/vt/ylw/z//////xzV00093",
  "42000"]
  { h with crossData := CrossOracleS25.cd_arm_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "B2K35070405020702022705200150010024P6K020001020451L6uWWT0mXWm00me00eWW00d/uxlV00002420", "0"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 112)]

@[expose] def hint_kissat_dense_propagate_unit : armIsa.Hints :=
  let h := _decH #[
  "ZL35051P0D0Q2X51O1E1H073505053I0I0I38370C160Q290C2M0516300J0667210G020908030F090816090",
  "6090906090505050005082202081609060909060905050500051817250X202182825010130000038350716",
  "0Q2701250L16331J0608273G0F08493G070808160706070706070L050503050818F0015001026APLHJE4KH",
  "OBD06000074KHOBDX2IAPLHJE157010074KHOBDX2IAPLHJE1570104BXIC4KHOBDX2IAPLHJEXS0XLMXM50BX",
  "e0000B4KXICHOBDX2IAPLHJEXS0XLMXM523LBXe0230CXIC4KHOBDX2IAPLHJEXS0XLMXM5XTJ33L9CXe0376B",
  "XIC4KHOBDX2IAPLHJEXS0XLMXM50BXe0007CXIC4KHOBDX2IAPLHJEZ0LXS0XLMXM50CYu000A00000005a90A",
  "PLHJE4K11501005a90APLHJE4K11501049aP1a90APLHJE4Kb33aS5aTL09g0000AaP1a90APLHJE4Kb33aS5a",
  "TLb5J17Ag01189aP1a90APLHJE4Kb33aS5aTL09g000104093025TM676A6862686F64626D6665616K666561",
  "6D6O676A6862696V6F6665616aWXxmWkuXkfpXcZnuuYWWcXWWWWWWmWWWWWWeWWWcyXvciaukdZoqu90maWWm",
  "aWaWWWmWXWWWWWWWWWXWfWWWamWYWmYWeWXWeWeXWWWWWWWWWWWWWWW00eYWWeYeYoWWgmWqWmWgWaWWWmaYmW",
  "YWWXWfXgaWWmamamomWeYWXeWmWWWXY00eWWWWWWfmWYeWcXXWYWaumWWWYWWXWWWWWWWmWWWWWWWYiWuaaWeW",
  "pYmWW00X/lx//lxlwh//g/+t+//h/t//+/tu//x//z/jzZt/+/s/oke//lx/zl+////zxV000084206789A00"]
  { h with crossData := CrossOracleS25.cd_arm_kissat_dense_propagate_unit }
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 192)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints :=
  let h := _decH #[
  "ZB2H150F1K150904050209020227053D1C131V1S1E150I0O483J0K0J0F2H0X00X039090902084100160Q21",
  "0X12T0N12081607060707060730120L064106070801010807081U0U0207082U0U07080N07070007082M081",
  "60808070F170777000F0837080707070907081815021502E00150010126H4P122010034PBK6H03000414P0",
  "10000AUCXAOSD4PX9IX03X2VX4SX6EX8517A0100AUCXAOSD4PX9IX03X2VX4SX6EX8517A0103FXKKUCXAOSD",
  "4PX9IY19XPHXLJXRX0X03X2VX4SX6EX851MF0100GY19XKKUCXAOSD4PX9IX03X2VXPHXLJXRX0X4SX6EX85XJ",
  "J2X1MGXWW0205LYGX1Y5MY19XKKUCXAOSD4PX9IX03X2VYJTYKNX4SX6EX85XJJXPHXLJXRX0YF10LXYaW0003",
  "LYGX1Y5MY19XKKUCXAOSD4PX9IX03X2VXPHXLJXRX0X4SX6EX85XJJZ30YJTYKN0LXiWW0001MYGX1Y5MY19XK",
  "KUCXAOSD4PX9IX03X2VZ30YJTYKNX4SX6EX85XJJZ6LXPHXLJXRX017MagW011CGXKKUCXAOSD4PX9IX03X2VX",
  "4SX6EX85Y19aBMXPHXLJXRX00G0000GXKKUCXAOSD4PX9IY19aBMXPHXLJXRX0X03X2VX4SX6EX8517G0100GX",
  "KKUCXAOSD4PX9IY19aBMXPHXLJXRX0X03X2VX4SX6EX8511G010102045RP6X265676968626F666A6A686563",
  "696761696D656F606A646062606nWWWWZWWrgqWWWWiWWWZWXWWWdWYyWWXWfpXcWZnmidngreWiWWg50aYWXW",
  "YWWWWWaeaWeWaWaWaWeWWeWaXWaWWWWWWWeWWWWWYeWmeW00YXWWmXeWWWXYbYWaWYWYeYeamYaWYWoYmWgWbW",
  "WaWeWWWWWWeaWG0aeXWaWWWmmWWaWmWXWXWYWZWWiWWWWXXWYWfnWaWWWWWWaWWW00htxz/+lyd///yxrx/t/v",
  "/vlvlo/xt/x+xw//h/q//t/l///z/yjt+V000084206789A00"]
  { h with crossData := CrossOracleS26.cd_arm_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 112)]

@[expose] def hint_kissat_forward_mark_removed_clause : armIsa.Hints := _decH #[
  "Y1392001163L17131100060F490909081J0J022J0J09390909081J0J022J0J09390909081J0J022J0J0939",
  "0909081J0J022J0J05090F18450505081J0J022J0J09089000000015J7L3N1O0HL195G1105J7L3N1O0HL19",
  "5G1105J7L3N1O0HL155G1126J7L3N1O0HLR506XG0026J7L3N1O0HLR506XG0026J7L3N1O0HLR506XG0026J7",
  "L3N1O0HLR506XG0046J7L3N1O0HLZ0906XG000D46E6H6A6A6A6A6A6A6A606I6A6XmeZmWWuaXucXWkXmeZmi",
  "YWyWbhoD0aWaYWYaWYXWWWmeWWaYWWXWmWYWWW00YWYXWXYWXWmWWeaWWYXWWWmeWfWWa00meXmXWeaWyYXWdW",
  "meXuaYWiWWXm80Zv/xz/zv/z+///lt//xz//+/l/b//tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 848),
   (("kissat_flush_large_watches_dedup", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 400),
   (("kissat_flush_large_connected", [i64], []), 64),
   (("kissat_watch_large_clauses", [i64], []), 224),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_assign_unit", [i64, i32], [.bool]), 192)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
