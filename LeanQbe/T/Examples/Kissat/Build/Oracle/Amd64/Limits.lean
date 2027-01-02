module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.rdi, Reg64.rax, Reg64.rdx, Reg64.rbx, Reg64.r14, Reg64.r15,
  Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.c), (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.rdi), (.gpr Reg64.rax),
  (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nc), (.flag CondCode.z),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r14), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.gpr Reg64.r13)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : x64Isa.Hints := _decH #[
  "J100011001203040235060107080301040209014001100101143111010014311101020331400300000mWWa",
  "e00eWYYa5000Xzi/xxtL0000000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : x64Isa.Hints := _decH #[
  "914050508082401080020014001011752411020010300XaW80oX4000kxzN0000000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : x64Isa.Hints := _decH #[
  "X9391409221102012215160901060901060505070A09010A0801070806010906010520070A040206010420",
  "0000003243940200000cWWWWYpWauJ0XWW00aWnY40mWWWWW00X/+WlWololt+zxN0000000"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : x64Isa.Hints := _decH #[
  "Y6291411050003030803031004085803050104090804080303030505050606140205040405060506080401",
  "05040604080405080405010B050B080B510005080404060601040804400140010115C131010115C1B10103",
  "0140010602001I20231202322043XJ2053120531B5AmWWWWWWWK000XaWWWWWWWWWomWYWW10YmWWWWXWWWaW",
  "WWWWYg00X/lyt/x+fy/x/+gy/wvZT000025000"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_update_smooth : x64Isa.Hints := _decH #[
  "Z7422D1E1F1G0858030D0401090801080303030D0D0D060611020501010506050608010405010601080105",
  "0801050104050408043219040858030F0401090801080303030F0F0F060611020501010506050608010405",
  "01060108010508010501040504080432190440000000154BHGFF9CDE145010444BHGFF9C04000124BHG142",
  "010202052420030eWWWWWWWWWWWWWYWWWWWYr30XWWWWWWWWWWWWWWeWWWWWWWWWWWWWW00mWWWWWWWWfeWXWa",
  "WWWWWWWWYgWWeW40mWWYWWWWWWWWWWaWWWmWWWWWW00lk/z/a+lz//bklzxt/lvdp/l/vhp/l/N00006506789",
  "00"]
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_kissat_scale_delta : x64Isa.Hints := _decH #[
  "Y6291411050003030803031004085803050104090804080303030505050606140205040405060506080401",
  "05040604080405080405010B050B080B510005080404060601040804400140010115C131010115C1B10103",
  "0140010602001I20231202322043XJ2053120531B5AmWWWWWWWK000XaWWWWWWWWWomWYWW10YmWWWWXWWWaW",
  "WWWWYg00X/lyt/x+fy/x/+gy/wvZT000025000"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def hint_kissat_fill_u64 : x64Isa.Hints := _decH #[
  "D38D1081004080108C40800340050356654317301003566543274302020000000356654314301024566543",
  "R114401000XmWzxsWWWdkzG0mXeWWWWnYWWW00eWqWWWaenWWW10mWivoWaWZciG0dd+Z///tcy///T0000000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : x64Isa.Hints := _decH #[
  "X22C0009080104040808150500121406003A00041108100721084B000405050204110080000000226C4315",
  "201013C46C43153010326C43152010136C43L5030000443N6L56C1B40101643N6L56CPBSA146X0100643N6",
  "L56CPBSA146X010102001283XR3XWWZXZWWmuWWWWW00eYXWWWWWWWWXWYY00aXWmWeaYYWmemfXA0XWWWWWWa",
  "WaWW00/tz+l/ltxx+/klbz3000025000"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : x64Isa.Hints := _decH #["22004010203200000000050000000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : x64Isa.Hints := _decH #[
  "E491421050101080434042404080420014001002435614201000iyWf308040mWYW00x/+//N0000000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : x64Isa.Hints := _decH #["42404040400010000040ZV0000000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : x64Isa.Hints := _decH #[
  "8281421013404040410014001000XvK00010iuG0d//T0000000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : x64Isa.Hints := _decH #[
  "5381425350510000000026656XvK00010uG0Z//T0000000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dec_clause_count : x64Isa.Hints := _decH #[
  "8321214020414020420000000100000000mY90aWm00YWeI000/x/kR0000000"]
@[expose] def ext_kissat_dec_clause_count : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mark_added_literal : x64Isa.Hints := _decH #[
  "L4404081125120607071914110115050501010101011000000002X0626YgaYw30mWW00eWWG0uWWWe00////",
  "lt+V0000000"]
@[expose] def ext_kissat_mark_added_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : x64Isa.Hints :=
  let h := _decH #[
  "YD241101150505010924010105111101041401141404140114140414011414041401141404042424243401",
  "14140414011414041401141404140114140404242424243404011414040424011414042000000011430100",
  "00ML6367636563656365636Q636563656365636X06369636anefYqggggYfYfYfYfbbbbXanananamfXmX500",
  "0aWWXW00i00l/////////////////////////////////y/V0000000"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_mode_state_init }
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : x64Isa.Hints :=
  let h := _decH #[
  "YQ3C0D0F0E1C0411152131010511080521310105110805213101051108052131010114041505050504050F",
  "04061251080151080151080154042606330303060608260633030306160826063303030616082606340404",
  "06111414048054BAE9F8DD405000154BAE9F8DD405000144BAE9F8D04000114B141010144BYB5YE6YD4040",
  "00144BYB5YE6YD40400024YB54BY11YD416401014YB54BY11YD4164010102052AG6569656B656B656aA636",
  "XaWdcWXvmWkiWkiZsWkuXxWzmaWamdcYWyueZpXXvrWG000mWWaWWXWWWWWeWXWWaWWeWWWWWeWWXWWWaWWWW0",
  "0XpYWiumZcaZcaXoWceWvWimWbmWZYWWieWXnWWumW00////+l//t//z/////d/z//t//l/////l//z///t///",
  "/V000055067800"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_swap_averages }
@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_isqrt, hint_kissat_ilog10,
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

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
