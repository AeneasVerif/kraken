module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS36

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X0))), (.slot 0 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : armIsa.Hints := _decH #[
  "XA200110120310041012151601011701212101382003000000100305070202070505000200110002001004",
  "600190010314A1010100549LBNCJ2H005000244ALBNCJ2104010144ALBU0NC124010414A101010FN434033",
  "142302040322233430232404032242023022231304042231543243130201202312040322216222052042I2",
  "2203XP51C5l/////////++D16mWWWWWmWWWWWXgnYH0aWWWWWWaWWWWWeWeW00YWWWXaWWWgYYXaWae40jWWaW",
  "WWWWWWWWW00lx/lWutp/lhxwzt/tlN00050"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_restart : armIsa.Hints := _decH #[
  "XA290911360315041D10041E29100000072007130F2202020722071E29100000072007130F220202072207",
  "50000000014G191010114G101010364GR9OED6JDG5106210564GXM9XJED6JDG51060101020520cXmWiYwWu",
  "cWXmheqYXW10YWWWWWWWeWWWWWmeY00mmXXXWWYYWaaaWYWeaX00YamWaeeWeoWWnXWWWWW00Z++/zzz//xx/t",
  "tt/x/ltzV000015"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "fU290119100319090920030207090907020200090920091929200310290929100319100H00000020190H02",
  "0400551I1J1900000400062124321102160407060H2F0D010F2K0K0H240K0H26070F0L0M12020D070H2604",
  "2N041D0D36060E072E08544E0702060D1N0L0N08032604260F06086D0D082O0M0H2F0F0H2O03060D0F375N",
  "0D0F0608400H040710007002070H300H16090904092439140F0F000706022904090700093007060E0L1909",
  "02070H20042M04120230000D072D08544K0H39091909090904090000040000000009090909090919000002",
  "0202020219040939011904030909090202070723090008040920092912021505050215051606060503000H",
  "02000002021902191909010912021000000200000505070202220305070909070505020902130210030507",
  "090907050500090019151202090900191909T0000000014G2021020214G191010454GYE5YK9YIJYGI16501",
  "0134GYGIYE50300015YK9YE54GYIJYGI10501016YK9YE54GYIJYGIZ00060005AZLK4GZ86YK9YIJZB6YE5YG",
  "IZ00ZGD0Am50038YK9YE54GYIJYGIZ00ZRKZLK08a0004AYK9YE54GYIJYGIZ00ZRKZLKa2La1F12Aa0110CYK",
  "9YE54GYIJYGIZ00ZRKZLKa2La1FaGNa3M12Ca0118AYK9YE54GYIJYGIZ00bDBZRKZLKbC21NAe0110FYK9YE5",
  "4GYIJYGIZ00bDBZRKZLKbC2bEDbEAbAEbHLbRC4PF6NFe0482Gc2NYK9YE54GYIJYGIZ00bDBZRKZLKbC2bEAb",
  "AEbHLbVPbRC36DFGm132544GYGIYE5YQ604000054GYE5YQ6YK9YGI105010054GYE5YQ6YK9YGI125010634G",
  "YGIYE51K3010144GYGIYE5eBK04000884GYGIYE5eBKf5EeIFeHFf46198Y0110A4GYGIYE5eBKf5EeIFeHFf4",
  "6fJMf6L19AY011514G01000014G010002000000114G191010124Gi222902020414G101010224Gk5A122010",
  "224GkLP102010G02052dV233062340123060231792280D43292A0022A242284322B1322B36231672243g84",
  "032303J2314J2241IQ5l/////////++D16XC6mN616265636E62625AC5l/////////++D16H5l/////////++",
  "D16B65636XaXaWWWWWWWWWWfWamWWWoYgoWWWWWedYWYWWWWWWXYWWWyWxnmkWiiWmXuWiWYuiWYWuWbgrWWWW",
  "dWWkuWucXmuXnmYWWdWcyiZmZZWaWuWZWiWuWWehXoWYrgqYoXegawYramWWWYYH0aWWWXWWWWWYYWmYYWWWWW",
  "WWWWeWWaWWWaWWWWWWWWWWWWWWeWWWWeWmWWWWYaWWWWWWWYWmWWWWWWWWWXWWWWWWWWWWXXWeWWWWWXWWWWWW",
  "WWWWWWWWWmWWWWWWWW80fWWWfWWWWYWWWWmWWWWXXYeXXWWWWWWWXWaWWYWWWYWaaWXXXeWmWfWeaWmYWaWgWW",
  "WWfYWWWmWYWXWeaWmabWYWWWmXXWWeegWaWmmaWaWmnWmYaXWWWWWWWXWWWeWWWWYeWe40YWYWZeWWZeWXYZWW",
  "eWemcWuWWWWWXWWZWaWWWWmmWWWWWWiWfmmcmaaWWWuWWWWeWWWWeXWWWaWWWZWWceWeYWmeWmmWWWZWYiaXqX",
  "XWWWWWXWaWeWWWWWWWWWWWWWeWWWeWWWWwWWeW00Z////ucbxucby///x//+c/////rzvlbz/l/////z/t//v/",
  "//x/tt/zzyl+//j/lt+/x/p/X////bv//+l/xZz/lt+ltn/x//+/zz//llZ/t+Y/t/t+cj+/xtz///yl/dz///",
  "l//+Xnl/lN0YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00515"]
  { h with crossData := CrossOracleS36.cd_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_restarting, hint_kissat_restart,
    hint_kissat_switch_search_mode]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
