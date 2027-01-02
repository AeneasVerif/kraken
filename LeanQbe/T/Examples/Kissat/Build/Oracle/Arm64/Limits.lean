module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X8)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : armIsa.Hints := _decH #[
  "J100011001203040234050607080306010209014001100101143111010014311101020336100301020014E",
  "656061600mWWae00eWYYa5000Xzi/xxtL0000000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : armIsa.Hints := _decH #[
  "9110404080821030A0020011001011742131020019600XaW80oX4000kxzN0100000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : armIsa.Hints := _decH #[
  "XD230913091402140204140216150904050904050606070B09070B08070608070609070605140C0B0D0302",
  "070603200000003241930200004H6G60606YWWWWYnWaeH0XWW00aWnY40mWWWWW00X/+WlWololt+zxN00000",
  "00"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : armIsa.Hints := _decH #[
  "Y5291416010C0404080404100108580E010406090806080E0E110101030316020106060103010308060401",
  "060306080301080301040E010E080E530004080101060603010801400110010115F111010115F1E1010301",
  "10010302020YB203112031K661625AL6262636561616460606263616E6261616meWWWWWWK000XaWWWWWWWW",
  "WomWYWW10YqWWWmXmYWaoWWWWYg00X/lyt/x+fy/x/+gy/wvZT000023200"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_update_smooth : armIsa.Hints := _decH #[
  "Z634022F1G1H1I0858010F03040908040801061F0F0F050514020104040106010608040301040604080401",
  "0804010304010108013219010858010H03040908040801061H0H0H05051402010404010601060804030104",
  "060408040108040103040101080132190140000000154EHIFH9JDG115010444EHIFH9J04000124EHI11201",
  "040203142041F2001Y72001QU6262636561616460606263616X36262636561616460606263616eaWWWWWWW",
  "WWWWWYXWWWWYr10XWWWWWWWWWWWWWWeWWWWWWWWWWWWWW00mWWWWWWWWfeWXWaWWWWWWWWYgWWeW40eWuXWYfW",
  "WWWWWWYWcWeWoeWWWWW00lk/z/a+lz//bklzxt/lvdp/l/vhp/l/N0000632546700"]
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_scale_delta : armIsa.Hints := _decH #[
  "Y5291416010C0404080404100108580E010406090806080E0E110101030316020106060103010308060401",
  "060306080301080301040E010E080E530004080101060603010801400110010115F111010115F1E1010301",
  "10010302020YB203112031K661625AL6262636561616460606263616E6261616meWWWWWWK000XaWWWWWWWW",
  "WomWYWW10YqWWWmXmYWaoWWWWYg00X/lyt/x+fy/x/+gy/wvZT000023200"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_fill_u64 : armIsa.Hints := _decH #[
  "F383636081C060807082635080C350C5035364411530100353644125730202000000035364411530102453",
  "6441L715401007567676365676A6iWbfWWWYqG0aWgWWWenWW00YWbWWYaemW10aWWXWYWWWG0Xv/m//xpkl/T",
  "0000000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : armIsa.Hints := _decH #[
  "X223000908060404080815050C12140D0C3B0C0416081C0726084K0C0405050203140C8000000022634115",
  "201013C46341153010326341152010136341L5030000441NDL5631K40101641NDL563PKSB146X0100641ND",
  "L563PKSB146X01005I69696A6D6XWWZXZWWmuWWWWW00eYXWWWWWWWWXWYY00aXWmWeaYYWmemfXA0XWWWWWWa",
  "WaWW00/tz+l/ltxx+/klbz30eWWWWWWWWWWWe000000"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : armIsa.Hints := _decH #["22C010000000000050000000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : armIsa.Hints := _decH #[
  "J24040904042600060608011314031101010801200110010024153142010050646569626aqWe008040mWYW",
  "00x/+v/N0000000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : armIsa.Hints := _decH #[
  "421010101010200113610000040ZV0000000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : armIsa.Hints := _decH #[
  "92811110303110101011001100100156eK00010ZWG0X//T0000000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : armIsa.Hints := _decH #[
  "63811110414041000000003560636eK00010mG0//T0000000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dec_clause_count : armIsa.Hints := _decH #[
  "8321213020313020320000000100000002B676mY90aWm00YWeI090/x/kR0000000"]
@[expose] def ext_kissat_dec_clause_count : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mark_added_literal : armIsa.Hints := _decH #[
  "M3604040A1625120307071911130314040403030303031000000003V60626YgaYw10mWW00eWWG0muWaYe40",
  "////lt+V0000000"]
@[expose] def ext_kissat_mark_added_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : armIsa.Hints :=
  let h := _decH #[
  "YE231404160606040913020303041313030313041313031304131303130413130313041313030323232333",
  "04131303130413130313041313031304131303032323232333030413130303230113130320000000114101",
  "0000NL6367636563656365636Q636563656365636T626369636anefYqggggYfYfYfYfbbbbXanananamfWmX",
  "5000aWWXW00eWWmWWWWWWaWaWaWaWWWWWYWYWYWYWWmWWi00l//////////////////////////////uWZy/V0",
  "000000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_mode_state_init }
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : armIsa.Hints :=
  let h := _decH #[
  "Z33F0H0J0G1F01131414031303041308040413130304130804041313030413080404131303031101140404",
  "0401040J010612131308030323080303230803032404130606150505060608160615050506160816061505",
  "05061108110113030301111414048054EAG9J8HD105000154EAG9J8HD105000144EAG9J8H04000114E1410",
  "10144EY34Y66Y5104000144EY34Y66Y510400024Y344EZ13Y5116401014Y344EZ13Y51164010102031SF60",
  "636165616363656163636561636P63636663666369686D6D6G636fWXaWYeWamXYXeWqWgWoWmWoWoXWfWmam",
  "eerWG000XWWYWWaWWWWmWeWaWXWWWWWaWWYWWXWWWW00mWiWmuWXmWiYWWeWWWWWWmsWXWWWmWWeWWmWW00d//",
  "/y//x//t///+l/l/t/z/////t//x//z////V000053254600"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_swap_averages }
@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_isqrt, hint_kissat_ilog10,
    hint_kissat_tick_reluctant, hint_kissat_scale_delta_probe, hint_kissat_update_smooth,
    hint_kissat_scale_delta, hint_kissat_fill_u64, hint_kissat_sort_u32, hint_kissat_max_u64,
    hint_kissat_elim_delta_ticks, hint_kissat_lcg_next, hint_kissat_ext_get64,
    hint_kissat_ext_set64, hint_kissat_dec_clause_count, hint_kissat_mark_added_literal,
    hint_kissat_mode_state_init, hint_kissat_swap_averages]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits
