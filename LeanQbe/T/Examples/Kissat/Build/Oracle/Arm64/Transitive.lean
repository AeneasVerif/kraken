module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS39

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_transitive_reduce_literal : armIsa.Hints :=
  let h := _decH #[
  "c340210213141516062107073808090A085B5C5D022E190E0E0F0G1H020D0I2H0J026K0L0K3H0M0M3N0N0N",
  "0D0C4H09190909010C010O120P0P090D0H090H0C0C1O0Q090C0O0P0J0C0O2O2H0H0C010H120O0O090D0C01",
  "0C3H0J023H0J1D2H2H2H0J0H0H0G0K0D2O0H0H3P0P090N0C3M01120C0H0H0C0M090C1C0H0G4H0H0M3M3M3M",
  "010H0G0C6H010C3P0P0H0H011H0H0E3H0H0R0H0H1S0C0S0C0S0C0S0C0S0C220C4T09120H0C7T010S0C210S",
  "0C0S0C1C0T0G1T0T7T010G0C3T0C0808081T0T1T0F0T1T0TO001U001027Q7X28G44U5VOX0E32X1R7G200DQ",
  "7X28G44U5VOX0E36TX1AI580L6X8B3X1RSDaeG300DQ7X28G44U5VOX0E36TX1AI580L6X8B2RSDaeG207IXSE",
  "4UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E33X1DNItW0300IY3I4UE3I56TXJS5VG4XSEXIR80L6XRE",
  "Q7X28X8BX1AOX04X1D1X2IZaY0402JXSE4UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E3YGL31DHJtW0",
  "300OY9X1YCX2Y3I4UYGLE3I5YTNYNM6TXJS5VYHKG4XSEXIR80L6XREQ7X28X8BX1AOX02D1OcecW0203RY9X1",
  "XSE4UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E3YCX2YGLYTNYNMYHKZ4HZ0DZ110RuXkW000JJaSX1Q",
  "7X28G44U5VOX0E36TX1AI580L6XJSXIRXREX8BXSEaUN0JZWn0000KXSE4UXIRaUNY3I80I5aSX1Q7X28XJSG4",
  "XREX8B5V6TX1AL6OX0E31HKYyW0102FaSX1Q7X28G44U5VOX0E36TX1AI580L6X8BXJS1RFen0101HaSX1Q7X2",
  "8G44U5VOX0E36TX1AI580L6XJSXIRXREX8B0HZWn0002NaSX1Q7X28XJS4UXIRG4XREX8BbKObGKXSEbRPbHDb",
  "TN5V6TX1AI580L6OX0E311NbWi0100NaSX1Q7X28XJS4UXIRG4XREX8BbKObGKXSEbRPbHDbTN5V6TX1AI580L",
  "6OX0E31HNbWi0105NaSX1Q7X28G44U5VOX0E36TX1AI580L6XJSXIRXREX8BbKObGKXSEbRPbHDbTN0NZWn000",
  "0NaSX1Q7X28XJS4UXIRG4XREX8BbKObGKXSEbRPbHDbTN5V6TX1AI580L6OX0E311NbWi0100NaSX1Q7X28XJS",
  "4UXIRG4XREX8BbKObGKXSEbRPbHDbTN5V6TX1AI580L6OX0E311NbWi010B34U5VeGX103200194U5VeGX1eHR",
  "OX0E3X28Q7G411921009X28G44U5VeGX1eHROX0E3Q72S19820784U5VeGX1eHROX0E3X28Q708200094U5VeG",
  "X1eHROX0E3X28Q7G41T9210094U5VeGX1eHROX0E3X28Q7G41192102XA2300jO22105a15l///////////VXM",
  "5l///////////VYH52Y56aH6eWemWiWYrgmWWWXmX+uYcWWWWWWWWdXWWkWlmWdddXuWWWWauWkcWWZcuWWWWW",
  "WaWWiuWWWeWWaWWYcWdZnmWiWmXiWX+/WkcgqD0YYWWaWeWWWWWnXWYWWYWWXXWmmmmWWWWWWeWXWWWWWWYYWm",
  "WWWWWWfWWWWXaXWmWWmWWeXWXWWWafWWWWWWWeWWWWXWWWWWWWWW00XWWYWbWWWWaemmXWWXamammeeeeWWWWW",
  "WaWWqWWWWWnXeeeWoWWaWmWWaWoWmeWWeWWbWrWqmWYaqmaWWWXaWYbYWmYWWYWWWX00ZWaWmWWYYWWWmWseWY",
  "WWWWWWWWZmWXcWbmYZZZYueWWYWeWcaYWXYeWWWWWWoWWaeWWWWWWoWWWYWpYmmWaWWWaWWYaWcaWW00Z//z//",
  "v/m////pkklyX+ys/s+ldddd//////p/+Z////+jzdXl+x//t+///t+x+lgl/l//r+n+mglvss/t///zt/xmh+",
  "/x//x///zV0001B23456789ABC"]
  { h with crossData := CrossOracleS39.cd_kissat_transitive_reduce_literal }
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52J14181O1U0M0T0U0U0G1D0D0C121U0K0C3S3N0N3N1F1H2T3101311J090G1F3P0C0U0D0D02B000000015",
  "A8COFM845V1D501006IU5V84A8COFM1D601025A8COFM845V1D501016A8COFM845VQD0600007A8COFMSKQD8",
  "45V1P701019UPA8COFMSKQD845VX1S1N9e01019A8COFMSKQD845VUPX1S1U9e0100AA8COFM845VQDUPX1SXB",
  "NSK1UAa0101DXDUA8COFM845VQDUPX1SXEHSKXHTXBN11DYe0102DXEHA8COFM845VQDUPX1SXBNSKXHTXDU0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "YD3U02161U1U0909092X2131I024H0H09010C0U0U0U09010C2105010C1G321102010901022631121V0V090",
  "L29090U090U020U090L29090U020R0C0U090R0C0U020R0C0U0U0R0C31010R0C2U0U1V0C800160010024X15",
  "R0200047CX04X1KX2IAM3OI5R157010084X1A6OIM3KX25RCX0IA251802068CX04X1XF5KX2IAM3OI5R08000",
  "12CX04X116201007CX04X1XF5KX2IAM3OI1R701049CX04X1XF5KX2IAM3OIXLRXU609e00050405D02EB230E",
  "820AEb622E0222E01XM6oWdWWWWWWWWWWWWWWetiWWXqWWiWWWcXgWYq10eWWXWaWmYWWmWWYaYWXYaWWemWmW",
  "mWWWWWW80YWaWWWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/",
  "x/p//+lvlbysdzsu/xz/+zxx/td/b/a/t/rl/N0001923456789A"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 288),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
