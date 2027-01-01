module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.r14, Reg64.r12, Reg64.r15, Reg64.rbp, Reg64.rdx,
  Reg64.rax, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.vec RegMm.mm0), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.flag CondCode.nz),
  (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.r15), (.gpr Reg64.rbp), (.flag CondCode.z),
  (.gpr Reg64.r12), (.gpr Reg64.rdx), (.flag CondCode.nc), (.gpr Reg64.r8), (.gpr Reg64.rbx),
  (.gpr Reg64.r9), (.gpr Reg64.r14)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : x64Isa.Hints := _decH #[
  "A306102023102110111013014301000014311101002437011201000rgreoWuWgs50eWqWW00aWgWW00XWWeW",
  "WY00d/////p/X//V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : x64Isa.Hints := _decH #[
  "134100000000030004000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : x64Isa.Hints := _decH #[
  "4442454012000000002435502000254300311042002110klpki3000m40XmWW00Z//t+/N0002000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : x64Isa.Hints := _decH #[
  "534111602061014301000252300022000Xeq30004000dx/N0001000"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : x64Isa.Hints := _decH #[
  "YJ27140408090A06064B050C05051B0D0C0D0B150D0C0D0D150B0C03030102024B050C05030102440E2602",
  "0B0C0101050306010C031A0A06010D0C650F0C0F060C050F0D050F010C0B024B0D0B220B74111602069034",
  "G675E030001467CA4GA8134010054GA8E667CA2315020054GA8E667CA2315020334G67A82DB3020154G67A",
  "8XTECA135010234G67A84DB163040064G67A8YC3XTEYEA4BD616040314G010001040210300XeqYzuWWWWZW",
  "WWWWWZmWiWWeaYXmW20eWWWWWWWWWmYWWgWWWWWWW00aWWWamWWYWWWfWeXWWbWWWWWWW40iuWWWXfWYWqWWXm",
  "baWbYneqoW00dx/t/x/o/alu/x/b/lyn/mnuykd+dN000052435600"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_compute_and_set_tier_limits : x64Isa.Hints := _decH #[
  "2340500030000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_update_tier_limits : x64Isa.Hints := _decH #[
  "C34310224051106020609061620000000014E010001020200aWnmy30aW00YW4000Z+dxx/N00001200"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_record_glue_used : x64Isa.Hints := _decH #[
  "E4421060C0501010521020131020130000000024355020001243C602000254300311042002110dWcWi30XW",
  "XWWW00mWmWW40ZWYWW00X+/+/x/N0002000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : x64Isa.Hints := _decH #[
  "54424011141300110010024355020001143111010254300311042002110keu300040cWW00Z/z/N0002000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : x64Isa.Hints := _decH #[
  "6441106360201102435502000254300311042002110da300040ZW00Y//N0002000"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : x64Isa.Hints := _decH #[
  "52C24310401300110010000000012435502000274310301042012100ZmC020eWH0Xm00Z/l+T0002000"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : x64Isa.Hints := _decH #[
  "62C24310206012000000012435502000274310301042012101E51yZmC020H0inm00l+l+T0002000"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : x64Isa.Hints := _decH #[
  "42C2431012000000012435502000274310301042012100dZmC020H0ZXm00Z//+T0002000"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : x64Isa.Hints := _decH #[
  "32C243120011001012435502000274310301042012100ZmC020H0Xm00X/+T0002000"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : x64Isa.Hints := _decH #[
  "23C2420000000136B435503000276327310301062722012100ZmC020H0Xm00X/+T0003000"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : x64Isa.Hints := _decH #[
  "8341101041101010120000000014301000252300022000greaa3000XW40XWW00d///z/N0001000"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : x64Isa.Hints := _decH #[
  "YB3411010411010101860306061101240A04010101310603034G370C5C030G0601090C010C0303030G0G0G",
  "050511040B01010B050B050C01060B0105010C010B0C010B060G0B0G0C0G34190150000000014E01000014",
  "E01000234EX3AQ303000134EX3AXN71G3010402020YA2038XM2038120380eWWWWWkyXuWceigreaa30YWWWW",
  "WWWW00eWWWWWWWWfeWXWWWWXWWWWWWXW40mWWYWWWWWcimueWWWWWXWW00+/lz/a+lz//bklz////zl/////z/",
  "N00004243500"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_decision_rate_allow : x64Isa.Hints := _decH #[
  "C341101092401363504021912300110010000000001430100035230002200L23190dkia3000mmWXW40ZcWW",
  "00dsw/+z/N0002000"]
@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_tiers_init,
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

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
