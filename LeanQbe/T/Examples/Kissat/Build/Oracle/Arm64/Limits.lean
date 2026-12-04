module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : armIsa.Hints := _decH #[
  "O1000110012030404050102060537030704080104050206054001500101145111010014511101020314500",
  "3003F6B61600mWWWae00eWWmYa50XWW00XziXwuhtL00000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : armIsa.Hints := _decH #[
  "9150404030320050109200150010117425110200000XXW80mn4000k+zN01000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : armIsa.Hints := _decH #[
  "XD2106110614021402041402171806040806040708080608070407030408030408060A0708140B0C0D0102",
  "0A0701200000003245910200001X551YWWWWYnWaeH0XWW00aWnY40mWWWWW00X/+WlWoXolt+zxN00000"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : armIsa.Hints := _decH #[
  "ZR261115040B05050305051005035305010704060304030505050101010808140201040503010401040504",
  "01050705030501030501050305010505330101040307080104030708010403070801040307080104030104",
  "0100080708080E08080B0612070308040107210701040E010E012100040305050304040105057001500101",
  "15E151010115E15101031YB511101011YB5217102004YB5Z71Z64ZA70400030150010202001N2012D8625A",
  "X86151F6E5G458454452351P5XW0N5l/////////++D16YWWWWWWWWWWWWWWWmWWWWWWWK0mWWWWWWWWWWWWWW",
  "WWWWWWWW00oWWWWagWaWWWWWWWWWWWWWWomWYWW10cmWWeXWWWsWmWWWXWWWXWWWiWWWWWYg00/mih//udtZ/s",
  "eeeee/ucfyWx/+gy/wvZT000010"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_update_smooth : armIsa.Hints := _decH #[
  "aU3502060305050403070805040307080504030708050403070805040305050400080708080108080B0612",
  "07030105040724070F050104010F2G1H1I1J0353050G0104060304030505050G0707080814020704050304",
  "0704070501040507050305040305040503050405053216050353050I0104060304030505050I0707080814",
  "02070405030407040705010405070503050403050405030504050532160570000000114E1F1010214E2471",
  "020044EX54X45X8704000354EYAJY8IY2FY6H155010444EYAJY8IY2F04000124EYAJ152010302002YN2012",
  "Y72012CC5G458454452351P5XW0XQ6151F6XL6151F6XWWWWWWWWWWWWWWeWWWWWgqWWWWeWWWWWWWW10aWWWW",
  "WWWWWWWWWXWWWWWWWWWWWWWWWWWWWYWWWWWWWW00YWWWWWWWWXbWWaWmWWWWWWWWfeWXWWWWWWneWmWWWWWK0Y",
  "WWWuWWWWWWWWWWmWWcWWWWWWWXWaWWYuYWWWWa00Xzx/mipuXt/yrv/tk/yZa+Wj//bklz////W+yl+vXXXXWN",
  "00006034567"]
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_scale_delta : armIsa.Hints := _decH #[
  "ZR261115040B05050305051005035305010704060304030505050101010808140201040503010401040504",
  "01050705030501030501050305010505330101040307080104030708010403070801040307080104030104",
  "0100080708080E08080B0612070308040107210701040E010E012100040305050304040105057001500101",
  "15E151010115E15101031YB511101011YB5217102004YB5Z71Z64ZA70400030150010202001N2012D8625A",
  "X86151F6E5G458454452351P5XW0N5l/////////++D16YWWWWWWWWWWWWWWWmWWWWWWWK0mWWWWWWWWWWWWWW",
  "WWWWWWWW00oWWWWagWaWWWWWWWWWWWWWWomWYWW10cmWWeXWWWsWmWWWXWWWXWWWiWWWWWYg00/mih//udtZ/s",
  "eeeee/ucfyWx/+gy/wvZT000010"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_fill_u64 : armIsa.Hints := _decH #[
  "G33280898031B070318089708031B370B60000000035164451A3010035164452A730202351644517301003",
  "5164451730100351644517301000iWXxtWWWdky00aWnWWWWXYWWW00YWemWWWenWWW10aWevpaaWZciG0Xv/k",
  "l///cy///T00000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : armIsa.Hints := _decH #[
  "X221000603070404030318080B12140K0B3D0B0417032B0C27034L0B0408080201140B8000000022614518",
  "201013C46145183010326145182010136145L8030000445NKL8611L40101645NKL861PLSD146X0100645NK",
  "L861PLSD24A6X02000aWWiXZWWmuWWWWW00XWeaWaWWWWWWXWYY00maYWWeaYYWmemfXA0aWWWWWWaWWWW00Z+",
  "/tv//ltxx+/klbz30XWWWWWWWWWWWWe0000"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : armIsa.Hints := _decH #["22B0500000000000500000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : armIsa.Hints := _decH #[
  "F34170B0404030511140115050503051001500100156YgW500000eWX00j//iV00000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : armIsa.Hints := _decH #["4250505050102012010000000ZV00000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : armIsa.Hints := _decH #[
  "8231524043505050510015001000XvK00010iuG0d//T00000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : armIsa.Hints := _decH #[
  "5331524340410000000026656XvK00010YuG0Z//T00000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : armIsa.Hints := _decH #[
  "YE211404170707040611020104071414040611041111011104111101110411110111041111010121212131",
  "04111101110411110111041111011104111101012121212131010411110101210511110120000000114501",
  "0000ML6367636563656365636Q636563656365636X06369636anefYqggggYfYfYfYfbbbbXanananamfWmX5",
  "000aWWXW00eWWmWWWWWWaWaWaWaWWWWWYWYWYWYWWmWWi00l//////////////////////////////t/xy/V00",
  "000"]
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : armIsa.Hints := _decH #[
  "YT32070208160114031A2434040A14031A2434040A14031A2434040A14031A2434041411011A0A0A010707",
  "060108120354030454030454030451010328083A0A0A08180328083A0A0A08180328083A0A0A0818032808",
  "3101010815111101B0445A887D1040001445A887D1040001445A887D1040001345A8870300011451110101",
  "445YG7YJ8YI1040001445YG7YJ8YI1040001445YG7YJ8YI10400024YG745Y64YI118401014YG745Y64YI11",
  "8401014YG745Y64YI11840103663023283190428222002291AI656C656C656C656aJ636YeWkiWZpWWyuWdc",
  "WkuXxWdiWzmXWXbWywaXvqeZpemdcnWG000XWWWeWWYWWWmWXWWaWWmWaYWWWWWWmWWXWWWYWWWaW00aWZcaWv",
  "nWcieXpYWceWvWZaWimWXiWXieWYumWbnWWhYWW00X////y///l//x//+//y//t/+//txt////+///z///x///",
  "tlL00030"]
@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_isqrt, hint_kissat_ilog10,
    hint_kissat_tick_reluctant, hint_kissat_scale_delta_probe, hint_kissat_update_smooth,
    hint_kissat_scale_delta, hint_kissat_fill_u64, hint_kissat_sort_u32, hint_kissat_max_u64,
    hint_kissat_elim_delta_ticks, hint_kissat_lcg_next, hint_kissat_ext_get64,
    hint_kissat_ext_set64, hint_kissat_mode_state_init, hint_kissat_swap_averages]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits
