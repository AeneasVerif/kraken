module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.r12, Reg64.r9, Reg64.rbp, Reg64.r13, Reg64.r14,
  Reg64.rdx, Reg64.rax, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rdi),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.r14), (.gpr Reg64.r13), (.flag CondCode.z),
  (.gpr Reg64.r9), (.gpr Reg64.rdx), (.gpr Reg64.rbp), (.gpr Reg64.r8), (.gpr Reg64.rbx),
  (.gpr Reg64.r12), (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : x64Isa.Hints := _decH #[
  "AC001020330031000100030144010000144101010014410101000rgreoWuWbgrD0eWmWWW00aWgWWW00XWWe",
  "XWWW40d/////p/X///V00000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : x64Isa.Hints := _decH #[
  "135100000000030804000dN00000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : x64Isa.Hints := _decH #[
  "4452555002000000002445602000254300311042002110klpki3080m40XmWW00Z//t+/N00020"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : x64Isa.Hints := _decH #[
  "535101103011014401000252300022000Xeq30804000dx/N00010"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : x64Isa.Hints := _decH #[
  "ZF27150508090A0A0A4B060600000103450C0B01010B06040D010B06040D010B06040D010B06040D010B02",
  "01010B0304060404000404030915060004010B062B060B01000B000B21030B0200000B060E01000E11000D",
  "0266040401010206040D060400020B034B0D0023007510110301B034F675E0300014EA4F67A8104010044F",
  "A8EA672014020134F67A82D03020154F67A8VCEA1B5010154F67A8VCEA2B65020084F67A8VCEAXRBXQ1XU6",
  "08000354F67A8VCEG1E5010234F67A84DB013040064F67A8Z6EVCEA4BD106040314F01000304021030Z223",
  "04H22401XR51qgXkyWWWWXmWWWWWWWWYWWWWWWWWWkWXmW20aWWWaWWWWWWWWWWWWWmWWWWWWWYWeWWW80YWWW",
  "YeWWXWWWoWWWWagWaWWWWWXWaWWW40ciWWWWqmWYmWWeXWWWsWmWWWWWcWqoW00Zz/x/z/vlptyl/yh///ttZ/",
  "sl////z/pt+tN0001525367"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_compute_and_set_tier_limits : x64Isa.Hints := _decH #[
  "2350600030000000XN00000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 96)]

@[expose] def hint_kissat_update_tier_limits : x64Isa.Hints := _decH #[
  "C353003250610010B0B09001020000000014E010001020200aWnmy30aW80YW40aWWW00Z+/xx/N000012"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96)]

@[expose] def hint_kissat_record_glue_used : x64Isa.Hints := _decH #[
  "E452500020609010621030131030130000000024456020001244C002000254300311042002110dWcWi30XW",
  "XWWW80mWmWW40ZWZWW00X+/+/g/N00020"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : x64Isa.Hints := _decH #[
  "54525001040300100010024456020001144101010254300311042002110keu308040cWW00Z/z/N00020"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : x64Isa.Hints := _decH #[
  "6451001310300102445602000254300311042002110da308040ZW00Y//N00020"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : x64Isa.Hints := _decH #[
  "5222530050020010001012445602000274300311042002110ZmC0mX00eWH0Xm00X/l+T00020"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : x64Isa.Hints := _decH #[
  "62225300301002000000012445602000274300311042002111E51yZmC0X00H0inm00l+l+T00020"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : x64Isa.Hints := _decH #[
  "4222530002000000012445602000274300311042002110dZmC0X00H0ZXm00Z//+T00020"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : x64Isa.Hints := _decH #[
  "322253020010001012445602000274300311042002110ZmC0X00H0Xm00X/+T00020"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : x64Isa.Hints := _decH #[
  "2322520000000136B445603000276328300311062822002110ZmC0X00H0Xm00X/+T00030"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : x64Isa.Hints := _decH #[
  "8351000051000000020000000014401000252300022000greaa3080XW40XWW00d///z/N00010"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : x64Isa.Hints := _decH #[
  "a13510000510000000810001061B0B2501053B06000009060B0B06040D0A0B06040D0A0B06040D0A0B0604",
  "0D0A0B06020B0B06030D040D0D000D0D030915040D0A0B000B200B000B000600064430025200040B060902",
  "0602000000040D0D0A0A16050D0600060D0A0D0A000B06000D00020006020006000B0006000035190B0B0B",
  "0B70000000014E01000014E01000324EX31162010224EX3120B2020054EX31Y86Y7BYB405000334EX3GZDH",
  "103010B02020ZU2310423290230A3230A14089201XM2202122A02231902089142912A01YI51ZmWWWWWWWWW",
  "mWWWWWzuWWWWmWWWWWWWWWyceigreaa30YWWWWWWWW80mWWWWWWWWomWYWWWWWXYmXWWWWWXWXWWWWWWXW40Xn",
  "WWWWWXWWWiWWWWWiuYWeWWbmaWWWWWeiWWWWWXWW00//z+//sf/+x/+gy/x////zzu/zp////v/zl/////z/N0",
  "00312"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_decision_rate_allow : x64Isa.Hints := _decH #[
  "C35100009250031360503191320010001001440100035230002200L231A0dkia3080mmWXW40ZcWW00Zsw/+",
  "z/N00020"]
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
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
