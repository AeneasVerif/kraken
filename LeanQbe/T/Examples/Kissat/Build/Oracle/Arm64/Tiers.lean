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
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 1 .w64), (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : armIsa.Hints := _decH #[
  "N101101710203043104110102010101010101010101010530250450200002504511201002504512201000Y",
  "WuWbgr00eWmWWW00aWgWWW00XWWeXWWW40d/////p/X///V00000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : armIsa.Hints := _decH #[
  "3110106100000000000804000dN00000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : armIsa.Hints := _decH #[
  "F2202061206120212060230010502012000000002514502000254310301042012100ZnYa0080m40XmWW00Z",
  "//t+/N00020"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : armIsa.Hints := _decH #[
  "91101060101020207021014501000252301022100XeW00804000dx/N00010"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : armIsa.Hints := _decH #[
  "ZJ28050606090A0B0B0B400C0D01010204460E0305050203000C050203000C050203000C050203000C0502",
  "03050502040C000C0C010C0C070A16000301050200220005050102010521040203050503020F01050F1201",
  "0G0D6C0H0D02020D0C0H0G0C0H010D0004400G0527056506050501010701B034I68510300014EB4I68A911",
  "4010044IA9EB682124020134I68A92G53020154I68A9VEEB155010154I68A9VEEB2205020084I68A9VEEBX",
  "R2XQ5XU008000354I68A9VJEK1F5010234I68A94G0153040064I68A9Z6FVEEB40G216040314I0100090202",
  "14230002200YS6323314305E223202232022320225002241AJ6K5G458454452351P5XW0N5l/////////++D",
  "16H6qWWkyWWWWXmWWWWWWWWYWWWWWWWWWkWXmW00aWWWaWWWWWWWWWWWWWmWWWWWWWYWeWWW80YWWWYeWWXWWW",
  "oWWWWagWaWWWWWXWaWWW40ciWWWWqmWcmWWeXWWWsWmWWWXWcWqoW00Zz/x/z/vlodylmih//udtZ/seeeeez/",
  "od+tN0003226"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_compute_and_set_tier_limits : armIsa.Hints := _decH #[
  "321060100010000000XN00000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 64)]

@[expose] def hint_kissat_update_tier_limits : armIsa.Hints := _decH #[
  "J1505060205110415060101050400000A05010520000000014I01000302021H2307A22700mm00aW80YW40a",
  "WWW00Z+pxx/N000112"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64)]

@[expose] def hint_kissat_record_glue_used : armIsa.Hints := _decH #[
  "H22020612060203010A000120040031040130000000024551020001245C202000254301310042102010dWc",
  "Wa00XWXWWW80mWmWW40ZWZWW00X+/+/g/N00020"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : armIsa.Hints := _decH #[
  "922000611060102054530015001003624551030001145111010256317301320062712102020kWe008040cW",
  "W00Z/z/N00030"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : armIsa.Hints := _decH #[
  "9220206020201350705102455102000254301310042102010dW008040ZW00Y//N00020"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : armIsa.Hints := _decH #[
  "72302020632060220015001012455102000274301310042102010Zm00mX00eWH0Xm00X/l+T00020"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : armIsa.Hints := _decH #[
  "823020206320400022000000012455102000274301310042102011E51yZm00X00H0inm00l+l+T00020"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : armIsa.Hints := _decH #[
  "62302020632022000000012455102000274301310042102010dZm00X00H0ZXm00Z//+T00020"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : armIsa.Hints := _decH #[
  "5230202063520015001012455102000274301310042102010Zm00X00H0Xm00X/+T00020"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : armIsa.Hints := _decH #[
  "433000006200000001362455103000276327301310062722102010Zm00X00H0Xm00X/+T00030"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : armIsa.Hints := _decH #[
  "H110106010202061202020201010101010520000000014501000252301022100aW0080XW40XWm00d///z/N",
  "00010"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : armIsa.Hints := _decH #[
  "aC1505060501010611010101050505050505100105010C110112060206310305050A03010100030C0G0100",
  "030C0G0100030C0G0100030C0G010003010100040G0C0G0G050G0G070A160C030G01050125010101050005",
  "01453003530005010C0A030C03000000050G0G0B0B1C060G0C00030C0G0C0G00010C000G0003000C03000C",
  "0003000C0005361A0101010170000000014I01000014I01000324IX32112010224IX322512020054IX32Y8",
  "0Y71YBC05000334IX3KZDL153010E02021ZU231142328023070200102001123070200104001211XM220212",
  "270223110400121214211270AXL695G458454452351P5XW0XQ6151F6ZmWWWWWWWWWmWWWWWzuWWWWmWWWWWW",
  "WWWyYeaWWWaW00YWWWWWWWW80mWWWWWWWWomWYWWWWWXYmXWWWWWXWXWWWWWWXW40XnWWWWWXWWWiWWWWWiuYW",
  "eWWbmaWWWWeeiWYWWWXWm00//z+/ucfyWx/+gy/x///+Xzu/zoYYYYXdzl/////z/N000312"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_decision_rate_allow : armIsa.Hints := _decH #[
  "G1101060101010A110601323106041A1420015001001450100035230102210L23170dkaW0080mmWXW40ZcW",
  "m00Zsw/+z/N00020"]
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
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
