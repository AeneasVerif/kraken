module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.flag LeanQbe.T.Arm64.ArmCond.ne)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_new_clause : armIsa.Hints :=
  let h := _decH #[
  "a15001020304151605070414080914050931191909080A54044B044B044B0508075405070519090C250909",
  "14041505081D1B2909091D1A0A020415070E1B07040804082579080739070E1404540405450C0714041401",
  "1909090503031515051404081D142B0B0B1D1A0A010519070E140705080B082579080739070E1404050514",
  "04F001400100000000244F907E5316481025V64F53907E0540006V64F907E53X59156G1117V64F907E53X5",
  "9X7A157YG1184V64FZ6DZFE0400006V64FZ6DZFEZ9AZHB19601028V64FZ6DZFEZ9AZHBZL42Y0l/////////",
  "//VG19801041V60100014V6534F901C42114000000334FbSDc5E03000054FbSDc5EbVAc74195010274FbSD",
  "c5EbVAc74cBB2Y0l///////////VG197010306001023045YU2300Z72200XC76462666E6063676666666D67",
  "686F636564616363656F6A64636G69666D626K636564616363656F6A64636C6XWWaWiWbgraWWeebZgYWWYW",
  "YaWyXYfaeWuWgrgeWWmmgcqaWaYWdmWlZu+dmYmgYaXe10aWgWWWWWYWWWWWWWmWWWWmWWWWWWeWqWWWWWWWWW",
  "WWWWYWaWXeWWWWWXWWWWWWW00YWbWWWWenXXWWWmWWWWeWeWWWWWWaWgWWWWnYYYWWXWWWWYWWqWWWWWWmaWWW",
  "eWK0aWWWWaWeeWXZWeWYeWWWWiWWWWWWeWWWWeWmmWYcWmWWWWWmWXWeYWmcWWYWaY00Z////v/m////kjyj//",
  "+/////l/d//////p/X///+yxux//z////v/+Z/////+/t/+/Xk7000156427800"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_new_clause }
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause_impl : armIsa.Hints :=
  let h := _decH #[
  "O4B0B0A0H0E0H0B011D1B0I1A0I0J0J1J010J0B0B0A0A55055001400100000000000000000000005544695",
  "5MAJB05U006X9833930531A32302015122502201512250422503X5616F6eeeWWeWeqW10YeWWW00XgXbYXaG",
  "0qWWWWWm00d//////zhzrxyWV0004000"]
  { h with crossData := CrossOracleS01.cd_arm_kissat_new_binary_clause_impl }
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_new_binary_clause_raw : armIsa.Hints := _decH #[
  "C44040F0H030H0909040454043001400100000000000000020602A043065C230539616F6XXXWW1000aG0Yo",
  "80/////mV0001364200"]
@[expose] def ext_kissat_new_binary_clause_raw : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 256)]

@[expose] def hint_kissat_assign_unit : armIsa.Hints := _decH #[
  "9340K04041508143I0J4001400100000000000000002405F022001040430650mdem10YWWW80XeYW40XWa00",
  "Z/ylx/N000026400"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause_raw,
    hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64),
   (("kissat_backtrack", [i64, i64], []), 160)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
