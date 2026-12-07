module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X11))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))), (.slot 3 .w64),
  (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_new_clause : armIsa.Hints :=
  let h := _decH #[
  "a35001020304151605070414080905040509311A040A0A08550B450B450B45090508075509070519090C25",
  "09091404150508151C290D0D141B0B020519070E1C0705081505790A080739070E14045404054506071404",
  "1401190909050303151404150508151B290D0D141A0A010519070C1B0705081505790D080739070C140405",
  "051404F001400100000000244F907D5316481025V64F53907D0540006V64F907D53X5A196G1106V64F907D",
  "53X5A196G1194V64FZ64ZFE0400006V64FZ64ZFEZ9BZHC19601006V64FZ64ZFEZ9BZHC19601051V6010001",
  "4VG534F901642114000000334FbR4c4C03000054FbR4c4CbUAc6B195010054FbR4c4CbUAc6B19501050400",
  "1023YU4324315Z4224202306E2260XC76462666E606A666666606D67686F6365646163656F606A64636G69",
  "666D626K6365646163656F606A64636C6mWYWcWXgreWXXWqjeeWWeWemZmafanWZWWrgqWWmmgcqaWaYWdmWd",
  "nylZuWmgWaXe10YWaWWWWWeWWWWWWYWWWWYWWWWWWXWYWWWWWWWWWWWWWYWaWXWWWWWWWWWWWWWW00XWYmWWWY",
  "aaaWWYWWWWXWXWWWWWWWmXeWWWXYYYWWXWWWWYWWqWWWWWWmaWWWeWK0YWeWWXXXWWaiXWWWWWWWXmWWWWWXWa",
  "WWWmmmWYcWmWWWWWmYWucXmecWWYWaY00X////y/ul///vtnt//x////z/y//////+lyd///yxux//z////v/+",
  "Z/////+/t/+/Xk700034706200"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_new_clause }
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause_impl : armIsa.Hints :=
  let h := _decH #[
  "YK4B0D0E0H0A0H0I011D1C0J1K0J0L0L1L010L0D0D0A0A55050A09081B1K080M1B1C1K1I1N1I0E4D1M1D0M",
  "0D1D012M0D0D4D0D2D0925050C05081B1E080B0M1N1B1E1K1O1K4D1M1D0M0D1D012M0D0D4D0D2D052505C0",
  "01400100000000000000000000005A44HDEICA8B6955AEJCMK0Ax4002644HDEICA8B6906X4005000000394",
  "455XPPXRNXA9X9AXNKXLCXJB09X200284455XPPXRQXA9X9AXNKXLC08X2001000000394469ZHPZJQZ15Z0CZ",
  "FEZDBZBN09X200284469ZHPZJQZ15Z0CZFEZDB08X200IX983383033193210204312230220431223042230Q",
  "233AN234BD6303321319122305429121434212243X2233C9234DQ6303319321122305421229434291243BX",
  "5616F6XB6B6A6A6XH6B6A6A6uuoucYWesvgrWgWWXnnbmiaWnjngrWqWeeeWWeWeqW10mYYWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWYeWWW00eXXWWWWfWmWWWWWWWmYYWWWWgXWWWWXgXbYXaG0eWWWWWWWYeWWWWWWWmWWWWWWWa",
  "mWWWWWWWWWWWWWWW00d///////llzz////j+//////++/xx////hz////zhzrxyWV0005000"]
  { h with crossData := CrossOracleS02.cd_arm_kissat_new_binary_clause_impl }
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hint_kissat_new_binary_clause_raw : armIsa.Hints := _decH #[
  "C44040D0H0D0H04040D0D540430014001000000000000000204319073C432430139616F6XXXWW1000aG0Y8",
  "0/////mV00031700"]
@[expose] def ext_kissat_new_binary_clause_raw : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_assign_unit : armIsa.Hints := _decH #[
  "X5350M0A0519081B290J0L1C1E081M1C1E1K191I190I491M190M0919012M09094909290525057001400100",
  "000000000000002445D02200400000029445DX3PX5QA59AX1KVETC09X20028445DX3PX5QA59AX1KVE08X20",
  "09020414430332404230242X323391234AX363033243111223054211244342422934XS6B6A6A6XWZZYhWue",
  "XYxYrgeqZem10YWWW80XWaaWWWWoXeYW40XWWWWWWWWfWWWWWWWW00d//////zz/tt///+xylx/N0005000"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause_raw,
    hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 16),
   (("kissat_backtrack", [i64, i64], []), 192)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
