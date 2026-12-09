module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.eq)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_tiers_init : armIsa.Hints := _decH #[
  "M101101720303320311010201010101010101010101043025044020000250441220100250441220100F062",
  "6F6A66606361616161616161616XWiWbgr00aWgWWW00YWbWWW00mWaWWWW40Z/////v/m///V0000000"]
@[expose] def ext_kissat_tiers_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tiers_ensure_init : armIsa.Hints := _decH #[
  "311010510000000010600804000dN0000000"]
@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_add_ticks : armIsa.Hints := _decH #[
  "G26040514051404140504042107080407200000000357486603000104001023606C656362616ZXYa0080m4",
  "0XmWW00Z//t+/N0000324000"]
@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_sync_tier_limits : armIsa.Hints := _decH #[
  "914040504040101090110148010001020233066616XeW00804000dx/N00001200"]
@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_compute_tier_limits_mode : armIsa.Hints := _decH #[
  "YR280405050A040B0C0C3102000D020210040D020210040D020210040D02040E030342000D04040E031125",
  "072103020F0404000G01040F0G1B0B0201040D6E0C0D02020D0E0C040E0C010D00034004002900022A2405",
  "040401010901903684657030001468CB46AA1440100568AAECCB4624E50200568AAECCB4624E5020334668",
  "AA2403020154668AAXT7CB1G5010234668AA440123040064668AAYCGXT7YEB404216040314601000104001",
  "043S06B626161636163616361616A6161646C626161676A616A6B6369616XeWWvmWWWWZWWWWWWZWWiWWeaY",
  "WmW00eWWWeWWWWWWWWWmYWWgWWWWWWW80aWWWamWWYWWWfWeXWWbWWWWWWW40iuWWWXfWYWrWWXmbaWbYneqoW",
  "00dx/t/x/o/alu/x/b/lyn/mnuykd/dN000052405600"]
@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_compute_and_set_tier_limits : armIsa.Hints := _decH #[
  "321050100010000000XN0000000"]
@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_update_tier_limits : armIsa.Hints := _decH #[
  "J1404050604110314050101040203020H0201022000000001480100010202340666B686mm00aW80YW4000Z",
  "+dxx/N000022400"]
@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def hint_kissat_record_glue_used : armIsa.Hints := _decH #[
  "I2804051404020F07040407240304022103013000000003685746030001268C202000104001043506E6662",
  "666cWcWa00XWXWWW80mWmWW40ZWZWW00X+/+/x/N0000324000"]
@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier1_limit : armIsa.Hints := _decH #[
  "A2804051405040804142430014001003684657030001168141010104001043306C626iWe008040cWW00Z/z",
  "/N0000324000"]
@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_tier2_limit : armIsa.Hints := _decH #[
  "A28040506040101210904103685746030001040010433066626cW008040ZW00Y//N0000324000"]
@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_delaying : armIsa.Hints := _decH #[
  "82F080105062405043001400100000000127856020001020413266666ZW00mX00eWH0Xm00Z/l+T00002240", "0"]
@[expose] def ext_kissat_delaying : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_bump_delay : armIsa.Hints := _decH #[
  "A2F08010501240302040620000000127856020001020414266645126uZW00X00H0inm00l+l+T000022400"]
@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_delay : armIsa.Hints := _decH #[
  "82F0801050421010620000000127856020001020413266656cZW00X00H0ZXm00Z//+T000022400"]
@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_get_watermark : armIsa.Hints := _decH #[
  "62F08010506242001400101278560200010204122666ZW00X00H0Xm00X/+T000022400"]
@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_set_watermark : armIsa.Hints := _decH #[
  "53F08010506200000001362885603000302041623070227022666ZW00X00H0Xm00X/+T000122400"]
@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_init : armIsa.Hints := _decH #[
  "H1404050401010511010101040404040408200000000148010001020239066666361616161616aW0080XW4",
  "0Xmm00d///z/N00001200"]
@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_decision_rate_update : armIsa.Hints := _decH #[
  "YP140405040101051101010104040404040406020004000011011E050B0501010101220F04041A280B270F",
  "5F040801020H0F020F04001808080E0E1205040404020002000F0401020400040F04020F0402010802080F",
  "08351H045000000001480100001480100023N6X3BQ40300014N6XKBXGAXN7184010502023YA202322013XJ",
  "202312023V0666663616161616163606161626C6562636K6262636561616460606263616eaWWWWiuXmWYeW",
  "WWWaW00YWWWWWWWW80eWWWWWWWWfeWXWWWWXWWWWWWXW40eWuXWcfWWWWaemueWYWWWXmm00+/lz/a+lz//bkl",
  "z/+l/zl/////z/N000052405600"]
@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_decision_rate_allow : armIsa.Hints := _decH #[
  "I1604050404040H1405010428012105031H13300140010000000002564802000102023406668636ciaW008",
  "0mmWXW40ZcWm00dsw/+z/N000022400"]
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
