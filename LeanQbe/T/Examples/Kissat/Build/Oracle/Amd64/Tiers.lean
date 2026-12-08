module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.rdx,
  Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.vec RegMm.mm0), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.flag CondCode.nz),
  (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.rcx), (.gpr Reg64.r15), (.gpr Reg64.rbp),
  (.flag CondCode.z), (.gpr Reg64.rdx), (.flag CondCode.nc), (.gpr Reg64.rsi), (.gpr Reg64.r8),
  (.gpr Reg64.r9), (.gpr Reg64.r14)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : x64Isa.Hints := _decH #[
  "A306102023102110111013014301000014311101002437011201000rgreoWuWgs50eWqWW00aWgWW00XWWeW",
  "WY00d/////p/X//V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : x64Isa.Hints := _decH #[
  "134100000000030804000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : x64Isa.Hints := _decH #[
  "44424540120000000024556020001040010230klpki3080m40XmWW00Z//t+/N000022000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : x64Isa.Hints := _decH #[
  "5341117020710145010001020230Xeq30804000dx/N00001200"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : x64Isa.Hints := _decH #[
  "XQ281404090A050505470B0C0B030102440627020B0C01010D0307010C0317010E0C6D0F0C0F070C0D0F0E",
  "0D0F010C0B024B0E0B220B74111702078034G68550300014E54G68A9134010044GA9E5682314020134G68A",
  "92EB3020154G68A9V6E5135010234G68A94EB173040064G68A9XE3V6E54BE716040314G010001040210430",
  "XeqYzuWWWWZWWWWWWkWXmW20eWWWeWWWWWWWWYWeWWW80aWWWamWWYWWXaXWaWWW40iuWWWXfWWYmWWcWqoW00",
  "dx/t/x/o/alu/lytz/od+dN000052045600"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_compute_and_set_tier_limits : x64Isa.Hints := _decH #[
  "2340D00030000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_update_tier_limits : x64Isa.Hints := _decH #[
  "C343102240D110702070A0717200000000145010001020230aWnmy30aW80YW4000Z+dxx/N00001200"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_record_glue_used : x64Isa.Hints := _decH #[
  "E4421070C0601010621020131020130000000024556020001245C7020001040010230dWcWi30XWXWWW80mW",
  "mWW40ZWZWW00X+/+/x/N000022000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : x64Isa.Hints := _decH #[
  "544240111413001100100245560200011451110101040010230keu308040cWW00Z/z/N000022000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : x64Isa.Hints := _decH #[
  "64411073702011024556020001040010230da308040ZW00Y//N000022000"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : x64Isa.Hints := _decH #[
  "52C243104013001100100000000124556020001040010230ZmC0mX00eWH0Xm00Z/l+T000022000"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : x64Isa.Hints := _decH #[
  "62C243102070120000000124556020001040010231E51yZmC0X00H0inm00l+l+T000022000"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : x64Isa.Hints := _decH #[
  "42C24310120000000124556020001040010230dZmC0X00H0ZXm00Z//+T000022000"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : x64Isa.Hints := _decH #[
  "32C2431200110010124556020001040010230ZmC0X00H0Xm00X/+T000022000"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : x64Isa.Hints := _decH #[
  "23C2420000000136B45560300030400102362307022700ZmC0X00H0Xm00X/+T000122000"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : x64Isa.Hints := _decH #[
  "83411010411010101200000000145010001020230greaa3080XW40XWW00d///z/N00001200"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : x64Isa.Hints := _decH #[
  "YB3411010411010101870307071101240604010101310703034G380C5C030G07010A0C010C0303030G0G0G",
  "0D0D11040B01010B0D0B0D0C01070B010D010C010B0C010B070G0B0G0C0G341A0150000000014501000014",
  "5010002345X36Q3030001345X36XN81G3010402023YA2048XM2048120480eWWWWWkyXuWceigreaa30YWWWW",
  "WWWW80eWWWWWWWWfeWXWWWWXWWWWWWXW40mWWcWWWWWcimueWWWWWXWW00+/lz/a+lz//bklz////zl/////z/",
  "N00004204500"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_decision_rate_allow : x64Isa.Hints := _decH #[
  "C3411010A2401333D04021A123001100100000000014501000202023R23030dkia3080mmWXW40ZcWW00dsw",
  "/+z/N00011200"]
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
