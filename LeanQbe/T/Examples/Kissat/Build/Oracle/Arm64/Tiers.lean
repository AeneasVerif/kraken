module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.eq)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : armIsa.Hints := _decH #[
  "M101101720303320311010201010101010101010101043025044020000250441220100250441220100F062",
  "6F6A66606361616161616161616XWiWbgr00aWgWWW00YWbWWW00mWaWWWW40Z/////v/m///V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : armIsa.Hints := _decH #[
  "311010510000000010600004000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : armIsa.Hints := _decH #[
  "G2200051005100014050404200104020120000000035144620300025630031132206200211222606C65636",
  "2616ZXYa0000m40XWWW00Z//t+/N0003000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : armIsa.Hints := _decH #[
  "91101050101020206021014401000252300022003066616XeW00004000dx/N0001000"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : armIsa.Hints := _decH #[
  "YR270405050804090A0A3102000B020210040B020210040B020210040B02040C030342000B04040C031125",
  "0D2103020E0404000F01040E0F190902010A0B6C040B02020B040C0A040C010B0003400A00260001282405",
  "040401010601903674G5D030001467C94GA81440100567A8EAC94G24C50200567A8EAC94G24C5020334G67",
  "A82A03020154G67A8XTDC91F5010234G67A84A0143040064G67A8YCFXTDYE940A216040314G01000104031",
  "040S06B626161636163616361616A6161646C626161676A616A6B6369616XeWWvmWWWWZWWWWWWZWWiWWeaY",
  "WmW00eWWWWWWWWWmYWWgWWWWWWW00aWWWamWWYWWWfWeXWWbWWWWWWW40emWWWXfWYWrWWXWbaWbYneqoW00dx",
  "/t/x/o/alu/x/b/lyn/mnuykd/dN000055436700"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_compute_and_set_tier_limits : armIsa.Hints := _decH #[
  "321050100010000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_update_tier_limits : armIsa.Hints := _decH #[
  "J1404050G04110314050101040203020H0201022000000001470100010205040666B686mm00aW00YW4000Z",
  "+dxx/N000025400"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_record_glue_used : armIsa.Hints := _decH #[
  "I2200051404000E01040401240304002103013000000003625144030001262C00200025630231132006220",
  "211202506E6662666cWcWa00XWXWWW00mWmWW40YWYWW00X+/+/x/N0003000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : armIsa.Hints := _decH #[
  "A220005140504020414243001400100362445103000116214101025630231132006220211202306C626iWe",
  "000040aWW00Z/z/N0003000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : armIsa.Hints := _decH #[
  "A2200050404010121060410362514403000256302311320062202112023066626cW000040YW00Y//N00030",
  "00"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : armIsa.Hints := _decH #[
  "82E02000501240504300140010000000012725102000274301312042102213266666ZW0020eWH0XW00Z/l+",
  "T0002000"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : armIsa.Hints := _decH #[
  "A2E0200050024030C04012000000012725102000274302311042202114266645126uZW0020H0enW00l+l+T",
  "0002000"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : armIsa.Hints := _decH #[
  "82E020005042000012000000012725102000274302311042202113266656cZW0020H0YXW00Z//+T0002000"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : armIsa.Hints := _decH #[
  "62E0200050124200140010127251020002743013120421022122666ZW0020H0XW00X/+T0002000"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : armIsa.Hints := _decH #[
  "53E000C05012000000013628051030002763013123280621022128222666ZW0020H0XW00X/+T0003000"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : armIsa.Hints := _decH #[
  "H110105010202051202020201010101010420000000014401000252300022009066666361616161616aW00",
  "00XW40Xmm00d///z/N0001000"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : armIsa.Hints := _decH #[
  "YP110105010202051202020201010101010107000C010C0C12021405090502020204220E0101182G092D0E",
  "5E040G01020H0E020E04001G0G0G0C0C1205040404020002000E0401020400040E04020E0402010G020G0E",
  "0G351H045000000001440100001440100023N7X39Q10300014N7XK9XG8XND1G401065230002200Y4204022",
  "010XJ204012040V0666663616161616163606161626C6562636K6262636561616460606263616eaWWWWiuX",
  "mWYeWWWWaW00YWWWWWWWW00eWWWWWWWWfeWXWWWWXWWWWWWXW40eWuXWYfWWWWaemmeWYWWWXmm00+/lz/a+lz",
  "//bklz/+l/zl/////z/N000155436700"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_decision_rate_allow : armIsa.Hints := _decH #[
  "I1102050202020H1405020424022105031H1330014001000000000251440200045430031104200211L2300",
  "02010406668636ciaW0000mmWXW40YaWm00dsw/+z/N0002000"]
@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_tiers_init,
    hint_kissat_tiers_ensure_init, hint_kissat_add_ticks, hint_kissat_sync_tier_limits,
    hint_kissat_compute_tier_limits_mode, hint_kissat_compute_and_set_tier_limits,
    hint_kissat_update_tier_limits, hint_kissat_record_glue_used, hint_kissat_get_tier1_limit,
    hint_kissat_get_tier2_limit, hint_kissat_delaying, hint_kissat_bump_delay,
    hint_kissat_reduce_delay, hint_kissat_get_watermark, hint_kissat_set_watermark,
    hint_kissat_decision_rate_init, hint_kissat_decision_rate_update,
    hint_kissat_decision_rate_allow]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
