module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X20))]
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
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 1 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_restarting : armIsa.Hints := _decH #[
  "XA200110120310041012151601011701212101382003000000100305070202070505000200110002001004",
  "600190010314A1010100549LBNCJ2H005000244ALBNCJ2104010144ALBU0NC124010414A101010FN434033",
  "142302040322233430232404032242023022231304042231543243130201202312040322216222052042I2",
  "2207XP5116462625l/////////++D1686mWWWWWmWWWWWXgnYH0aWWWWWWaWWWWWeWeW00YWWWXaWWWgYYXaWa",
  "e40jWWaWWWWWWWWWW00lx/lWutp/lhxwzt/tlN0005000"]
@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_log10_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_restart : armIsa.Hints := _decH #[
  "XA290911360315041D10041E29100000072007130F2202020722071E29100000072007130F220202072207",
  "50000000014G191010114G101010364GR9OED6JDG5106210564GXM9XJED6JDG5106010102052326XF6X56c",
  "XmWiYwWucWXmheqYXW10YWWWWWWWeWWWWWmeY00mmXXXWWYYWaaaWYWeaX00YamWaeeWeoWWnXWWWWW00Z++/z",
  "zz//xx/ttt/x/ltzV00001500"]
@[expose] def ext_kissat_restart : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 64),
   (("kissat_next_decision_variable", [i64], [i64]), 48),
   (("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hint_kissat_switch_search_mode : armIsa.Hints :=
  let h := _decH #[
  "fO290119100319090920030207090907020200090920091929200310290929100319100H00000020190H02",
  "0400551I1J190000040006062124321102160407060H2F0D010F2K0K0H240K0H26070F0L0M12020D070H26",
  "042N041D0D36060E072E08544E0702060O1N0L0N08032604260F06086D0D082P0M0H2F0F0H2Q03060D0F37",
  "5N0D0F0608400H040710007002070H300H160909040900000606002439140F0F0007060229040907000930",
  "07060E0L190902070H20042M04120230000D072D08544K0H390919090O0904090905050H05290409000004",
  "00000000090909090909090000020202020219040939011904030909090202070723090008040920092910",
  "00120202000112021000000200000505070202220300070909070000020902130210030507090907050500",
  "090019151202090900191909T0000000014G2021020214G191010454GYE5YK9YIJYGI165010134GYGIYE50",
  "300015YK9YE54GYIJYGI10501016YK9YE54GYIJYGIZ10060005AZMK4GZ96YK9YIJZC6YE5YGIZ10ZHD0Am50",
  "038YK9YE54GYIJYGIZ10ZSKZMK08a0004AYK9YE54GYIJYGIZ10ZSKZMKa3La2F12Aa0110CYK9YE54GYIJYGI",
  "Z10ZSKZMKa3La2FaHNa4M12Ca0118AYK9YE54GYIJYGIZ10bERZSKZMKbD21NAe0110EYK9YE54GYIJYGIZ10b",
  "ERZSKZMKbD2bFObBEbILbSS4AF6NEe0482Gc3NYK9YE54GYIJYGIZ10bERZSKZMKbD2bFObBEbILc0AbSS36DF",
  "Gm132544GYGIYE5YR604000054GYE5YR6YK9YGI105010054GYE5YR6YK9YGI125010634GYGIYE51K3010144",
  "GYGIYE5eHK04000884GYGIYE5eHKfBEeOFeNFfA6198Y0110A4GYGIYE5eHKfBEeOFeNFfA6fPMfCL19AY0115",
  "44GgTOgL0gM204000114G01000014G010002000000114G191010124GiH22902020524GjRO122010224GkBA",
  "102010E02052e023106232022306T227232280322816230972241bT430331404230241ZU20A2J2304J2240",
  "XUE6562625l/////////++D1676X4616R636XC6XI6XS6D6U6G6C6F606A676361606X26X06X867636166616",
  "E656361616161616361616N6C696N6062625A662625l/////////++D16B62625l/////////++D16B626263",
  "6XaXaWWWWWWWWWWfWaraWWWWWmkaWWWWWWWXeWWYaWWXuXtZWyWuuXWZmWuWbmuWWaXmWgrgWWWWkWWzmXmiZX",
  "mZZWaWWkWjuudWccWeXmWcWuXmWWmsZaWYrgqYoXegawYramWWWYYH0eWWWaaXWaaWWWWWWWWXWWWeWWeWWWeW",
  "WWWWWWWWWWWWWmWWWWWmXWWWWWaeWWWWWWWaXWWWWWWWWWWYWWWWWWWWWWYYWmWWWWWYWWWWWWWWWWWWWWWmWW",
  "WWWWWW80fWWWfWWWWaWWWYYamYYWWWWWWWaWmWWaWWaWWWaWeeWYYYmXWWoWmeXWWaWeWqWWWWoaWWXWWaWYWm",
  "eXWegWaWWXWYYWWmmqWeXXWeWeXXYXWaeXWWWWWWWXWWWeWWWWYeWe40YWYWZeWWZeWXYZWXmWWWWWYWWcWeWW",
  "WYYWWWWWWWWWWuWpXWjWeeWWXmWWWWmWeWWWmYWWWeWWWcWWimWmaXWmXXWWWWcWaueZeYYWWWWWYWeWmWWWWW",
  "WWWWWWWWeWWWeWWWWwWWeW00Z////ucbxucby///p///hxo+hx+//////t+/x/t//p///t/ll/xxu/z/+x+/lz",
  "//t/d+Z///+hp//y//sdx+/ly/lZ/t//z/xx/+++d/lyb/l/lyixz/tlz///yl/dz///l//+Xnl/lN0aWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWW00325A00"]
  { h with crossData := CrossOracleS16.cd_arm_kissat_switch_search_mode }
@[expose] def ext_kissat_switch_search_mode : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32),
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
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_swap_averages", [i64, i64, i64], []), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
