module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.r14, Reg64.r12, Reg64.r15, Reg64.rbp, Reg64.rdx,
  Reg64.rax, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rdi),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.flag CondCode.z),
  (.gpr Reg64.rbx), (.gpr Reg64.rdx), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.gpr Reg64.r14)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : x64Isa.Hints := _decH #[
  "AC001020330031000100030144010000144101010014410101000rgreoWuWbgrD0eWmWWW00aWgWWW00XWWe",
  "XWWW40d/////p/X///V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : x64Isa.Hints := _decH #[
  "135100000000030804000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : x64Isa.Hints := _decH #[
  "4452555002000000002445602000254300311042002110klpki3080m40XmWW00Z//t+/N0002000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : x64Isa.Hints := _decH #[
  "535101103011014401000252300022000Xeq30804000dx/N0001000"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : x64Isa.Hints := _decH #[
  "XQ27150508090A0A0A410B020B040003450C21030B02000006040100020411000D02660E020E0102060E0D",
  "060E00020B034B0D0B230B75101103018034F675A0300014EA4F67A8144010044FA8EA672404020134F67A",
  "82DB3020154F67A8VCEA145010234F67A84DB013040064F67A8XE4VCEA4BD106040314F010001040210300",
  "XeqYzuWWWWZWWWWWWkWXmW20eWWWeWWWWWWWWYWeWWW80aWWWamWWYWWXaXWaWWW40iuWWWXfWWYmWWcWqoW00",
  "dx/t/x/o/alu/lytz/od+tN000052435600"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_compute_and_set_tier_limits : x64Isa.Hints := _decH #[
  "2350600030000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 80)]

@[expose] def hint_kissat_update_tier_limits : x64Isa.Hints := _decH #[
  "C35300325061001030109011120000000014A010001020200aWnmy30aW80YW4000Z+dxx/N00001200"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 80)]

@[expose] def hint_kissat_record_glue_used : x64Isa.Hints := _decH #[
  "E452500020609010621030131030130000000024456020001244C002000254300311042002110dWcWi30XW",
  "XWWW80mWmWW40ZWZWW00X+/+/g/N0002000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : x64Isa.Hints := _decH #[
  "54525001040300100010024456020001144101010254300311042002110keu308040cWW00Z/z/N0002000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : x64Isa.Hints := _decH #[
  "6451001310300102445602000254300311042002110da308040ZW00Y//N0002000"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : x64Isa.Hints := _decH #[
  "52225300500300100010000000012445602000274300311042002110ZmC0mX00eWH0Xm00Z/l+T0002000"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : x64Isa.Hints := _decH #[
  "62225300301002000000012445602000274300311042002111E51yZmC0X00H0inm00l+l+T0002000"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : x64Isa.Hints := _decH #[
  "4222530002000000012445602000274300311042002110dZmC0X00H0ZXm00Z//+T0002000"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : x64Isa.Hints := _decH #[
  "322253020010001012445602000274300311042002110ZmC0X00H0Xm00X/+T0002000"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : x64Isa.Hints := _decH #[
  "2322520000000136B445603000276327300311062722002110ZmC0X00H0Xm00X/+T0003000"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : x64Isa.Hints := _decH #[
  "8351000051000000020000000014401000252300022000greaa3080XW40XWW00d///z/N0001000"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : x64Isa.Hints := _decH #[
  "YB3510000510000000810401011000250C05000000300104044F380252040F0100090200020404040F0F0F",
  "060610050B00000B060B060200010B00060002000B02000B010F0B0F020F35190050000000014A01000014",
  "A01000234AX3CQ403000134AX3CXN81F3010402020YA2038XM2038120380eWWWWWkyXuWceigreaa30YWWWW",
  "WWWW80eWWWWWWWWfeWXWWWWXWWWWWWXW40mWWcWWWWWcimueWWWWWXWW00+/lz/a+lz//bklz////zl/////z/",
  "N00004243500"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_decision_rate_allow : x64Isa.Hints := _decH #[
  "C351000092500313605031913300100010000000001440100035230002200L23190dkia3080mmWXW40ZcWW",
  "00dsw/+z/N0002000"]
@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_tiers_init,
    hint_kissat_tiers_ensure_init, hint_kissat_add_ticks, hint_kissat_sync_tier_limits,
    hint_kissat_compute_tier_limits_mode, hint_kissat_compute_and_set_tier_limits,
    hint_kissat_update_tier_limits, hint_kissat_record_glue_used, hint_kissat_get_tier1_limit,
    hint_kissat_get_tier2_limit, hint_kissat_delaying, hint_kissat_bump_delay,
    hint_kissat_reduce_delay, hint_kissat_get_watermark, hint_kissat_set_watermark,
    hint_kissat_decision_rate_init, hint_kissat_decision_rate_update,
    hint_kissat_decision_rate_allow]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
