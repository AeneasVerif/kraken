module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rsi, Reg64.rdi, Reg64.rax, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rbp,
  Reg64.r13, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.c), (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.gpr Reg64.r9), (.slot 1 .w64), (.gpr Reg64.r14), (.gpr Reg64.rbp), (.gpr Reg64.r15),
  (.gpr Reg64.r13), (.gpr Reg64.rbx), (.gpr Reg64.r12)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : x64Isa.Hints := _decH #[
  "O1000110012030405030102060334070401080501030206034001300101145111010014511101020351300",
  "300000mWWWae00eWWmYa50XWW00Xzlzw/htL0000000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : x64Isa.Hints := _decH #[
  "9130404090920030109200130010117423110200000XXW80mn4000k+zN0000000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : x64Isa.Hints := _decH #[
  "X936130622110201221417060107060107040406080401040901080907010607010420080A030207010320",
  "0000003245930200001X551cWWWWYpWauJ0XWW00aWnY40mWWWWW00X/+WlWoXolt+zxN0000000"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : x64Isa.Hints := _decH #[
  "Y6261311040005050905051003095905070103060903090505050704040808130204030304050805080301",
  "04030503090304090304030103040305510004090303040707010303400130010115B151010115B1510103",
  "01300107D2310520121201222002XJ201212012023011B5AmWWWWWWWK000XaWWWWWWWWWomWYWW10bWWWWWX",
  "WWWiWWWWWYg00X//ut//sf/+x/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_update_smooth : x64Isa.Hints :=
  let h := _decH #[
  "Z7422C1D1E1F0959050C0301060901090505050C0404070711020401010407050705010304010701090104",
  "0901040103010401033216030959050E0301060901090505050E0404070711020401010407050705010304",
  "01070109010409010401030104010332160340000000154GHFFE9HDD135010444GHFFE9H04000124GHF132",
  "010202031420420eWWWWWWWWWWWWWYWWWWWYr30XWWWWWWWWWWWWWWeWWWWWWWWWWWWWW00mWWWWWWWWfeWXWa",
  "WWWWWWWWYgWWeW40mWWcWWWWWWWWWWaWWXmWWWWWW00lk//xa//j//bklzxt/+vd/xl/vhp/l/N00006345678",
  "00"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_update_smooth }
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_scale_delta : x64Isa.Hints := _decH #[
  "Y6261311040005050905051003095905070103060903090505050704040808130204030304050805080301",
  "04030503090304090304030103040305510004090303040707010303400130010115B151010115B1510103",
  "01300107D2310520121201222002XJ201212012023011B5AmWWWWWWWK000XaWWWWWWWWWomWYWW10bWWWWWX",
  "WWWiWWWWWYg00X//ut//sf/+x/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_fill_u64 : x64Isa.Hints := _decH #[
  "C39D109100309C301091033006000000003576445183010035764452833020235764451330100357644513",
  "30100357644513301000iWXxtiWWdkzG0aWnWWWWXYWWW00YWemWWWenWWW10aWevpaaWZciG0Xv/kl///cy//",
  "/T0000000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : x64Isa.Hints := _decH #[
  "X22C000609010303090914040012130G003700031109200A21094H000304040203110080000000226C4514",
  "201013C36C45143010326C45142010136C45L4030000445NGL46C1H40101645NGL46CPHS7136X0100645NG",
  "L46CPHS72386X0201020500aWWiXZWWmuWWWWW00XWeaWaWWWWWWXWYY00maYWWeaYYWmemfXA0aWWWWWWaWWW",
  "W00Z+/tv//ltxx+/klbz30000334500"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : x64Isa.Hints := _decH #["22003010202100000000050000000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : x64Isa.Hints := _decH #[
  "E461321040101090333032303090320013001002455713201000iyWf308040mWYW00x/+//N0000000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : x64Isa.Hints := _decH #["42303030300010000000ZV0000000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : x64Isa.Hints := _decH #[
  "8291321013303030310013001000XvK00010iuG0d//T0000000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : x64Isa.Hints := _decH #[
  "5391324340410000000026656XvK00010uG0Z//T0000000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dec_clause_count : x64Isa.Hints := _decH #[
  "8321213020313020320000000100000000mY90aWm00YWeI000/x/kR0000000"]
@[expose] def ext_kissat_dec_clause_count : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mark_added_literal : x64Isa.Hints := _decH #[
  "L4303091124120708081613110114040401010101011000000002X0626YgaYw30mWW00eWWG0uWWWe00////",
  "lt+V0000000"]
@[expose] def ext_kissat_mark_added_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : x64Isa.Hints := _decH #[
  "YD231101140404010622030104111101061301131303130113130313011313031301131303032323233301",
  "13130313011313031301131303130113130303232323233303011313030323011313032000000011450100",
  "00ML6367636563656365636Q636563656365636X06369636anefYqggggYfYfYfYfbbbbXanananamfXmX500",
  "0aWWXW00i00l//////////////////////////////t/xy/V0000000"]
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : x64Isa.Hints :=
  let h := _decH #[
  "YT320702041603110918213101081109182131010811091821310108110918213101111303180808030707",
  "06030412095109015109015109015303092404380808041409240438080804140924043808080414092404",
  "3303030411131303B0445A487D3040001445A487D3040001445A487D3040001345A4870300011451310101",
  "445YG7YJ4YI3040001445YG7YJ4YI3040001445YG7YJ4YI30400024YG745Y61YI314401014YG745Y61YI31",
  "4401014YG745Y61YI31440103663013293100429221002201AI656C656C656C656aJ636YeWkiWZpWWyuWdc",
  "WkuXxWdiWzmXWXbWywaXvqeZpemdcnWG000XWWWeWWYWWWmWXWWaWWmWaYWWWWWWmWWXWWWYWWWaW00ZcaWvnW",
  "cieXpYWceWvWZaWimWXiWWieWWumWXnWWZYWW00X////y///l//x//+//y//t/+//txt////+///z///x///tl",
  "L0003000"]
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
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
