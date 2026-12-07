module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X7))), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X8)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : armIsa.Hints := _decH #[
  "J100011001203040235060107080301040209014001100101143111010014311101020331400301020014E",
  "656061600mWWae00eWYYa5000Xzi/xxtL0000000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : armIsa.Hints := _decH #[
  "9140101080824030A0020014001011712431020019600XaW80oX4000kxzN0100000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : armIsa.Hints := _decH #[
  "XD230913091102110201110215160901060901060505070B09070B08070508070509070506110C0B0D0302",
  "070503200000003244930200004H6G60606YWWWWYnWaeH0XWW00aWnY40mWWWWW00X/+WlWololt+zxN00000",
  "00"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : armIsa.Hints := _decH #[
  "Y6291115040C01010801011004085804060501090801080404040606060707110206010401060106080405",
  "01040604080401080401040501050804530001080404050503040804400140010115E141010115E1410103",
  "01400104D2310A2021XM230102001K661625AL6262636561616460606263616E6261616mWWWWWWWK000XaW",
  "WWWWWWWWomWYWW10YmWWWWXWWWiWWWWWYg00X/lyt/x+fy/x/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_update_smooth : armIsa.Hints := _decH #[
  "Z831022F1G1H1I0858040F0301090801080404040F0F0F0606110205010401050105080403010405040804",
  "010804010403010308043219040858040H0301090801080404040H0H0H0606110205010401050105080403",
  "0104050408040108040104030103080432190440000000154JHIFH9KDG145010444JHIFH9K04000124JHI1",
  "4201040203142041F2001Y72001QU6262636561616460606263616X36262636561616460606263616eWWWW",
  "WWWWWWWWWYWWWWWYr10XWWWWWWWWWWWWWWeWWWWWWWWWWWWWW00mWWWWWWWWfeWXWaWWWWWWWWYgWWeW40mWWc",
  "WWWWWWWWWWaWWXmWWWWWW00lk/z/a+lz//bklzxt/lvdp/l/vhp/l/N0000634567800"]
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_scale_delta : armIsa.Hints := _decH #[
  "Y6291115040C01010801011004085804060501090801080404040606060707110206010401060106080405",
  "01040604080401080401040501050804530001080404050503040804400140010115E141010115E1410103",
  "01400104D2310A2021XM230102001K661625AL6262636561616460606263616E6261616mWWWWWWWK000XaW",
  "WWWWWWWWomWYWW10YmWWWWXWWWiWWWWWYg00X/lyt/x+fy/x/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_fill_u64 : armIsa.Hints := _decH #[
  "G38270735081C050815053506080C350C50000000035361441630100353614426730202353614415301003",
  "53614416301007567676567606A6XmWgmWWYq00mXWWWWnWW00eWqWWaemW10mYWYYWWWG0dd+Z//pkl/T0000",
  "000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : armIsa.Hints := _decH #[
  "X223000908050101080816060C12110D0C3B0C0115081C0725084L0C0106060203110C8000000022634416",
  "201013C16344163010326344162010136344L6030000444NDL6631L40101644NDL663PLSB116X0100644ND",
  "L663PLSB116X01005I69696A6D6XWWZXZWWmuWWWWW00eYXWWWWWWWWXWYY00aXWmWeaYYWmemfXA0XWWWWWWa",
  "WaWW00/tz+l/ltxx+/klbz30eWWWWWWWWWWWe000000"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : armIsa.Hints := _decH #["22C040000000000050000000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : armIsa.Hints := _decH #[
  "J21010901012500050508041311031404040804200140010024453112010050646569626aqWe008040mWYW",
  "00x/+v/N0000000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : armIsa.Hints := _decH #[
  "424040404010200113610000040ZV0000000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : armIsa.Hints := _decH #[
  "A281403030404130303041001400100156e400010ZWG0X//T0000000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : armIsa.Hints := _decH #[
  "7381403040111011000000003560636e400010mG0//T0000000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dec_clause_count : armIsa.Hints := _decH #[
  "8321213020313020320000000100000002B676mY90aWm00YWeI000/x/kR0000000"]
@[expose] def ext_kissat_dec_clause_count : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mark_added_literal : armIsa.Hints := _decH #[
  "M3501010A1526120307071914130311010103030303031000000003V60626YgaYw10mWW00eWWG0muWWWe40",
  "////lt+V0000000"]
@[expose] def ext_kissat_mark_added_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : armIsa.Hints :=
  let h := _decH #[
  "YE231101150505010913020301051111010913011313031301131303130113130313011313030323232333",
  "01131303130113130313011313031301131303032323232333030113130303230413130320000000114401",
  "0000NL6367636563656365636Q636563656365636T626369636anefYqggggYfYfYfYfbbbbXanananamfWmX",
  "5000aWWXW00eWWmWWWWWWaWaWaWaWWWWWYWYWYWYWWmWWi00l//////////////////////////////t/xy/V0",
  "000000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_mode_state_init }
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : armIsa.Hints :=
  let h := _decH #[
  "ZL3205020619031108170B07011101071108170B07111101071108170B0711110107110817030711110111",
  "13031707070305050903061208070111080107012108010701210801030123030806060707160606071608",
  "0606170716060607160806061707160606071608030113031101010314131303B0444A685D3040001444A6",
  "85D3040001444A685D3040001344A6850300011441310101444YB5YE6YD3040001444YB5YE6YD304000144",
  "4YB5YE6YD30400024YB544Y11YD317401014YB544Y11YD317401014YB544Y11YD317401036630132231904",
  "22221002291VH60636367616363676163636761636S6564666466646B6A636B636B636E636YeWfWWamWYeW",
  "XWWgWYmWqWaWXWXbWoaeYenWfYaXWnWG000YWWXWWWmWWmWYWWmWaWaYWWWWWXWWWaWWWmWWaW00aWZWfXmaWu",
  "YWiYWWnWaWXWWmWXiWXWmWaYWWmeWYYWW00X////v//z//+//+//v/+//t/txt////z///t//+///tlL000300", "0"]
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
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits
