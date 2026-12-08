module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 0 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X13)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "83001000203140506100160010024626e1000X4000XyiN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints :=
  let h := _decH #[
  "ZM271814012909041605181A080B8C0636060D0E050F040E0G010G0H0I050G0I050G0I0541140E7J063I0F",
  "056C0C3C0E0I0K0L051B0E36020E04300403040E040B0403040E102E0214010402061005041G2H2G043804",
  "3A02080A0601140E0105070H08140104020610050610000B08140H341B060B0008H0014001000000000000",
  "00000000000000000254MO8NA67E946GNO5K40054MNA67O8E95LGHOI5I5G784MO8NA67XSGXTNE9XUO08Y40",
  "0154MXUOE9XSGXTN05400084MO8NA67XSGXTNE9XUO1H8Y4110B4MYGFNA67O8XSGXTNYAJE9Y6HXUO1KBy611",
  "0B4MO8Y6HYGFNA67XSGXTNYAJE9XUO3IKLBuS376FYGF4MO8NA67XSGXTNXUOE9YAJZ3KZ96Z9PY6HZG00F/u9",
  "001F4MYGFO8NA67XSGXTNXUOE9YAJZ3KZ96Z9PY6HZGQ0F/uA00544MXUOE9XSG144410374MaVAaU8aIGaFHa",
  "N8aSA07ZO00244Mb77b98b8H164A10D02001O411Z/////V311O22210230356111301314023144611130131",
  "402314XN2325F233662252F225262230HC65626K6565656Q6G6T6B666I626XL62686XkeWWeXWWaWyyxWWYW",
  "eWYXWWWXuWdWWWyyXvxmaWWWWWWkkWqeuL0XWWWWWWWWWWWWWWWWWWWWaYWWWWWWXWaYXWWWWWWWWW00eWXaWm",
  "nWWWWWWWfYaWWaWnWWemYnWWWeWWWnYXWmWeWWaXWY00XdWYWWWWWWWkkWWWWWWWWWYWWmyWZWWWkiWyuWWWWW",
  "WWWdcWaWW00//h//lyitW+zZ/////Zbxt//p+y//kdwyp//l//+zvy+eWl//tylxV0004A78903ABCDE00"]
  { h with crossData := CrossOracleS19.cd_arm_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints :=
  let h := _decH #[
  "Z23D161A1L1R18171S0B3320059T0B0T030C0U1V0X010111B000E030U0X10B6C2C0B0X20503050I0103051",
  "10X10B4C0C0I0I0E03052X303050C3I0B03051C0103050X0030300000B0000001X40E1B302405400B040E2",
  "3040E1E040224730E330E0E2434230B0HJ00000000ALSBA44DL7D96J7H8FR5H0A0000BLS7D96BA44DLJ7H8",
  "FR5H2Y01X010B01025LS7D96DL5H1M50100ALSBA44DL7D96J7H8FR5H2X4MA0200BLSBA44DLJ7H8FR7D965H",
  "X4X41MB0106HX5MLSBA44DL7D96X4X4XN0XFVXGX0XI0X8TJ7H8FR5H1IHdW0100IX5MLSBA44DL7D96X4X4XN",
  "0XFVXGX0XI0X8TJ7H8FR5HXRX13IX23IdW0347ELSBA44DLJ7H8FR7D965HX4X4XN0XFVXGX00EeW0000IX5ML",
  "SBA44DLJ7H8FR7D965HX4X4XN0XFVXGX0XI0X8TYIX113IZmW0119BLSBA44DLJ7H8FR7D965HX4X40B00023D",
  "L5HZTM0300006ZTMLS7D96DL5H14601022DL5H0200012DL5H13201002DL5H234202033DL5H2Y0Z/////VR1",
  "3301023DL5H2Y0l///////////VR13301032DL5H102010102035RQ6H656F636D6268686D686B6868606564",
  "626E6C676067656F676L6XscWZWgrgeWWcWcWZiWWWWWWXWZmXmWdWWWWWXtWWWeqmWj+WxWrgL0mWWnWaWWWX",
  "YaWeWfWWXWWeWYWaWXWYWWWeeWmWWWenYWaYWWeWWWW00eWWemYWWWWnYWamWmWemWaWXaYeWoXaWYaamfaWYa",
  "enWYXWWaWYWW00oWWXWWWWeeWYWYWXaWWWWeWWWWuWWYZWWWWWWpWYWemmWaWWfWWW00/X//klv///+jv/o/+l",
  "/kl/t/ytvl+hyt/xtolat/xpkz/uz//p/x//V000057890300"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints :=
  let h := _decH #[
  "ZP3A1I1G0M16011H0H1000042L0L05021303042C0C0E020U0267070323030E04050U0C053B6J020H010J02",
  "0013050J2400040410051410040E140B140004041005110B040B240B160K411101310B040B040B040B1611",
  "070E11040B0B140E14260600010400000B1604341B060B001H24010401160506340B1401J0014001000000",
  "000000000000000016485KBGCM7AIH1L681017485KBGCMIH7AK0347L7Y83207485KBGCMIH7AK023L7Y8210",
  "9485KBGCMIH7AK0E69I4DX1L49Y842A6485KBGCMY8H7A1J68102748BGCMYHJY8H7A5K074000748BGCMYHJY",
  "8H7A5K074002748BGCMYHJY8H7A5K074006548Y8H7ABGCM175G100748BGCMZMKYHJY8H7A177C101848BGCM",
  "ZMKYHJY8H7AZS708C001848BGCMZMKYHJY8H7AZS7148C10A548aG7CMY8H7A054002448aG7CMY8H10441123",
  "48CMBG1632102040B5071aV2091CD6XE666M626B60686F606Y56U6YXXmYWoWXkeWWjXWWWYWWWWWWdYWcWWe",
  "eYWgaaWmWYcWWWXnmWWieWuoaL0enWWWWWWWWWWWWYWWmWWWWWWWWWmmaWWWWWWYeWWW00aaWWoWWWWXWmWaba",
  "emYWfbWqeWWmonWWeYWmWWYeWWefYeWWqgWXaWWm00mWWWWXdWeWaWWWWWWWWWWWYWWYWWYWWXWXWWWWWYWWWW",
  "ymWWdWWkWW00//tt/Yh//h/z+//nrtc/x/jn+tl/++uyl/lv+d/uvh//lavl/+ph/zt/+/V0000878903ABC00"]
  { h with crossData := CrossOracleS20.cd_arm_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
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
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 192),
   (("kissat_defrag_vectors_impl", [i64], []), 112),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_reduce", [i64, .bool], [i64]), 1088),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 272),
   (("kissat_reduce_purge", [i64], [i64]), 944)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
