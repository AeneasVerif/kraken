module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rsi, Reg64.rax, Reg64.rdi, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14,
  Reg64.r15, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.c), (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.gpr Reg64.rbp)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : x64Isa.Hints := _decH #[
  "O1000110012030405030102060334070401080501030206034001300101145111010014511101020351300",
  "300000mWWWae00eWWmYa50XWW00Xzlzw/htL00000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : x64Isa.Hints := _decH #[
  "9130404090920030109200130010117423110200000XXW80mn4000k+zN00000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : x64Isa.Hints := _decH #[
  "X936130622110201221417060107060104070707080401040901080907010607010420080A030207010320",
  "0000003245930200000cWWWWYpWauJ0XWW00aWnY40mWWWWW00X/+WlWpzolt+zxN00000"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : x64Isa.Hints := _decH #[
  "ZR261311040403030903031003095905070103060903090505050704040707130204030304070507050301",
  "04030703090304090304030103040305330101030407080103040708010304070801030407080103090101",
  "0300070407070B0707000612040708010304230403010B030B032100040903030407070103037001300101",
  "15B171010115B15101031YB513101011YB5234102004YB5Z73Z61ZA40400030130010602001I2012120122",
  "2012XJ2032120322B5AYS51YWWWWWWWWWWWWWWWmWWWWWWWK0mWWWWWWWWWWWWWWWWWWWWWW00oWWWWagWaWWW",
  "WWWWWWWWWWWomWYWW10YmWWeXWWWsWmWWWWWWWXWWWiWWWWWYg00//yh///ttZ/sl//////sf/+x/+gy/wvxT0",
  "00010"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_update_smooth : x64Isa.Hints := _decH #[
  "aT420601030301040508030104050803010405080301040508030109030301000504050507050500061204",
  "070503010421040103070107012C1D1E1F0959050C0301060901090505050C040407071102040101040705",
  "07050103040107010901040901040103010401033216030959050E0301060901090505050E040407071102",
  "040101040705070501030401070109010409010401030104010332160370000000114B1G1010214B214102",
  "0044BX51X43X8404000354BYAFY8EY2GY6D135010444BYAFY8EY2G04000124BYAF1320101020031V51XWWW",
  "WWWWWWWWWWWeWWWWWgqWWWWeWWWWWWWW30aWWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWYWWWWWWWW00YWWWWWW",
  "WWXbWWaWmWWWWWWWWfeWXWWWWWWneWmWWWWWK0YWWWuWWWWWWWWWWmWWcWWWWWWWXWaWWYuYWWWWW00Xzx//ip",
  "/zt/yrv/tk//xa//j//bklz////++yl+v////yN00006045678"]
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_scale_delta : x64Isa.Hints := _decH #[
  "ZR261311040403030903031003095905070103060903090505050704040707130204030304070507050301",
  "04030703090304090304030103040305330101030407080103040708010304070801030407080103090101",
  "0300070407070B0707000612040708010304230403010B030B032100040903030407070103037001300101",
  "15B171010115B15101031YB513101011YB5234102004YB5Z73Z61ZA40400030130010602001I2012120122",
  "2012XJ2032120322B5AYS51YWWWWWWWWWWWWWWWmWWWWWWWK0mWWWWWWWWWWWWWWWWWWWWWW00oWWWWagWaWWW",
  "WWWWWWWWWWWomWYWW10YmWWeXWWWsWmWWWWWWWXWWWiWWWWWYg00//yh///ttZ/sl//////sf/+x/+gy/wvxT0",
  "00010"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_fill_u64 : x64Isa.Hints := _decH #[
  "C39D109100309C301091033006000000003576445183010035764452833020235764451330100357644513",
  "30100357644513301000iWXxtiWWdkzG0aWnWWWWXYWWW00YWemWWWenWWW10aWevpaaWZciG0Xv/kl///cy//",
  "/T00000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : x64Isa.Hints := _decH #[
  "X22C000609010303090914040012130B003700031109200A21094G000304040203110080000000226C4514",
  "201013C36C45143010326C45142010136C45L4030000445NBL46C1G40101645NBL46CPGS7136X0100645NB",
  "L46CPGS72386X0201020510aWWiXZWWmuWWWWW00XWeaWaWWWWWWXWYY00maYWWeaYYWmemfXA0aWWWWWWaWWW",
  "W00Z+/tv//ltxx+/klbz300003045"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : x64Isa.Hints := _decH #["220030102023000000000500000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : x64Isa.Hints := _decH #[
  "D3311040303090333032303090310013001000ckW500000eWX00j//lV00000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : x64Isa.Hints := _decH #["42303030300010000000ZV00000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : x64Isa.Hints := _decH #[
  "8291321013303030310013001000XvK00010iuG0d//T00000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : x64Isa.Hints := _decH #[
  "5391324340410000000026656XvK00010uG0Z//T00000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : x64Isa.Hints := _decH #[
  "YD231101140404010622030104111101061301131303130113130313011313031301131303032323233301",
  "13130313011313031301131303130113130303232323233303011313030323011313032000000011450100",
  "00ML6367636563656365636Q636563656365636X06369636anefYqggggYfYfYfYfbbbbXanananamfXmX500",
  "0aWWXW00i00l//////////////////////////////t/xy/V00000"]
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : x64Isa.Hints := _decH #[
  "YT320702041603110918213101081109182131010811091821310108110918213101111303180808030707",
  "06030412095109015109015109015303092404380808041409240438080804140924043808080414092404",
  "3303030411131303B0445A487D3040001445A487D3040001445A487D3040001345A4870300011451310101",
  "445YG7YJ4YI3040001445YG7YJ4YI3040001445YG7YJ4YI30400024YG745Y61YI314401014YG745Y61YI31",
  "4401014YG745Y61YI31440103663033293110429223002211AI656C656C656C656aJ636YeWkiWZpWWyuWdc",
  "WkuXxWdiWzmXWXbWywaXvqeZpemdcnWG000XWWWeWWYWWWmWXWWaWWmWaYWWWWWWmWWXWWWYWWWaW00ZcaWvnW",
  "cieXpYWceWvWZaWimWXiWWieWWumWXnWWZYWW00X////y///l//x//+//y//t/+//txt////+///z///x///tl",
  "L00030"]
@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_isqrt, hint_kissat_ilog10,
    hint_kissat_tick_reluctant, hint_kissat_scale_delta_probe, hint_kissat_update_smooth,
    hint_kissat_scale_delta, hint_kissat_fill_u64, hint_kissat_sort_u32, hint_kissat_max_u64,
    hint_kissat_elim_delta_ticks, hint_kissat_lcg_next, hint_kissat_ext_get64,
    hint_kissat_ext_set64, hint_kissat_mode_state_init, hint_kissat_swap_averages]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
