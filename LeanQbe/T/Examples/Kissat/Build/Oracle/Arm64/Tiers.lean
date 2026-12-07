module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X21)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : armIsa.Hints := _decH #[
  "N10110171020304310411010201010101010101010101053025045020000250451120100250451220100G0",
  "626F606A66606361616161616161616YWuWbgr00eWmWWW00aWgWWW00XWWeXWWW40d/////p/X///V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : armIsa.Hints := _decH #[
  "311010610000000010600804000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : armIsa.Hints := _decH #[
  "F220206120612021206023001050201200000000251450200025431030104201210506C6962616ZnYa0080",
  "m40XmWW00Z//t+/N0002000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : armIsa.Hints := _decH #[
  "91101060101020207021014501000252301022103066616XeW00804000dx/N0001000"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : armIsa.Hints := _decH #[
  "XU28050606090A0B0B0B42000C05050104460D210402030505000E0105030E12010F0C6G0H0C02020C0G0H",
  "0F0G0H010C0004400F00270065060505010107018034I685B0300014EB4I68A9154010044IA9EB68251402",
  "0134I68A92F03020154I68A9VDEB1E5010234I68A94F0153040064I68A9XEEVDEB40F216040314I0100010",
  "4020031E06B6461616H6261616G616A6P616XeWWzuWWWWZWWWWWWkWXmW00eWWWeWWWWWWWWYWeWWW80aWWWa",
  "mWWYWWXaXWaWWW40iuWWWXfWWYmWWcWqoW00dx/t/x/o/alu/lytz/od+tN000052435600"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_compute_and_set_tier_limits : armIsa.Hints := _decH #[
  "321060100010000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 64)]

@[expose] def hint_kissat_update_tier_limits : armIsa.Hints := _decH #[
  "J1505060205110415060101050004000A00010020000000014B01000302021H2307A227040666B686mm00a",
  "W80YW4000Z+dxx/N00011200"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64)]

@[expose] def hint_kissat_record_glue_used : armIsa.Hints := _decH #[
  "H22020612060203010A000120040031040130000000024551020001245C20200025430131004210201406E",
  "66696dWcWa00XWXWWW80mWmWW40ZWZWW00X+/+/g/N0002000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : armIsa.Hints := _decH #[
  "92200061106010205453001500100362455103000114511101025631730132006271210202206C6kWe0080",
  "40cWW00Z/z/N0003000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : armIsa.Hints := _decH #[
  "92202060202013507051024551020002543013100421020120666dW008040ZW00Y//N0002000"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : armIsa.Hints := _decH #[
  "72302020632060230015001000000001245510200027430131004210201226D6Zm00mX00eWH0Xm00Z/l+T0",
  "002000"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : armIsa.Hints := _decH #[
  "82302020632040002200000001245510200027430131004210201226B51yZm00X00H0inm00l+l+T0002000"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : armIsa.Hints := _decH #[
  "6230202063202200000001245510200027430131004210201126dZm00X00H0ZXm00Z//+T0002000"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : armIsa.Hints := _decH #[
  "523020206352001500101245510200027430131004210201126Zm00X00H0Xm00X/+T0002000"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : armIsa.Hints := _decH #[
  "43300000620000000136245510300027632730131006272210201126Zm00X00H0Xm00X/+T0003000"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : armIsa.Hints := _decH #[
  "H110106010202061202020201010101010520000000014501000252301022109066666361616161616aW00",
  "80XW40XWm00d///z/N0001000"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : armIsa.Hints := _decH #[
  "YM1505060501010611010101050505050505120005000011011G060D06010101310305054I390353050I02",
  "010A0301030505050I0I0I0G0G11060001050100010003050201050005030501030501020I010I030I361A",
  "0550000000014B01000014B01000234BX3DQ503000134BX3DXN91I3010502021YA203122001XJ203112031",
  "R06666636161616161646161626I6R6262636561616460606263616eWWWWWkyXuWYeaWWWaW00YWWWWWWWW8",
  "0eWWWWWWWWfeWXWWWWXWWWWWWXW40mWWcWWWWWcimueWYWWWXWm00+/lz/a+lz//bklz/+l/zl/////z/N0000",
  "4243500"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_decision_rate_allow : armIsa.Hints := _decH #[
  "G1101060101010A110601323106041A14300150010000000001450100035230102210L231720666dkaW008",
  "0mmWXW40ZcWm00dsw/+z/N0002000"]
@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_tiers_init,
    hint_kissat_tiers_ensure_init, hint_kissat_add_ticks, hint_kissat_sync_tier_limits,
    hint_kissat_compute_tier_limits_mode, hint_kissat_compute_and_set_tier_limits,
    hint_kissat_update_tier_limits, hint_kissat_record_glue_used, hint_kissat_get_tier1_limit,
    hint_kissat_get_tier2_limit, hint_kissat_delaying, hint_kissat_bump_delay,
    hint_kissat_reduce_delay, hint_kissat_get_watermark, hint_kissat_set_watermark,
    hint_kissat_decision_rate_init, hint_kissat_decision_rate_update,
    hint_kissat_decision_rate_allow]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
