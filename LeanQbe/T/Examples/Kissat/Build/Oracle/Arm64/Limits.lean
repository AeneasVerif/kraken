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
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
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
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_isqrt : armIsa.Hints := _decH #[
  "O1000110012030404050102060537030704080104050206054001500101145111010014511101020314500",
  "3004F696161600mWWWae00eWWmYa50XWW00XziXwuhtL0000000"]
@[expose] def ext_kissat_isqrt : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ilog10 : armIsa.Hints := _decH #[
  "91504040303200501092001500101174251102001C600XXW80mn4000k+zN0100000"]
@[expose] def ext_kissat_ilog10 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_tick_reluctant : armIsa.Hints := _decH #[
  "XD2106110614021402041402171806040806040708080608070407030408030408060A0708140B0C0D0102",
  "0A0701200000003245910200004H6G606151YWWWWYnWaeH0XWW00aWnY40mWWWWW00X/+WlWoXolt+zxN0000",
  "000"]
@[expose] def ext_kissat_tick_reluctant : List (SigEntry × Nat) := []

@[expose] def hint_kissat_scale_delta_probe : armIsa.Hints := _decH #[
  "Y6261417050B04040304041005035305010704060304030505050108080A0A140208040503040804080507",
  "04050805030504030504050305040505510004030505030404010505400150010115E151010115E1510103",
  "01500104D2310A2001XM230102001K661625AL62626365626151360606263626D62625l/////////++D16m",
  "WWWWWWWK000XaWWWWWWWWWomWYWW10jWWWWWXWWWiWWWWWYg00X/Wut/ucfyWx/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_update_smooth : armIsa.Hints :=
  let h := _decH #[
  "Z834022F1G1H1I0353050F0104060304030505050F07070808140207040503040704070501040507050305",
  "040305040503050405053216050353050H0104060304030505050H07070808140207040503040704070501",
  "0405070503050403050405030504050532160540000000154JHIFH9KDG155010444JHIFH9K04000124JHI1",
  "5201040202142031F2001Y72001QU62626365626151360606263626X262626365626151360606263626eWW",
  "WWWWWWWWWWWYWWWWWYr10XWWWWWWWWWWWWWWeWWWWWWWWWWWWWW00mWWWWWWWWfeWXWaWWWWWWWWYgWWeW40mW",
  "WcWWWWWWWWWWaWWXmWWWWWW00lk/yZa+Wj//bklzxt/WvdmZl/vhp/l/N0000623456700"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_update_smooth }
@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_scale_delta : armIsa.Hints := _decH #[
  "Y6261417050B04040304041005035305010704060304030505050108080A0A140208040503040804080507",
  "04050805030504030504050305040505510004030505030404010505400150010115E151010115E1510103",
  "01500104D2310A2001XM230102001K661625AL62626365626151360606263626D62625l/////////++D16m",
  "WWWWWWWK000XaWWWWWWWWWomWYWW10jWWWWWXWWWiWWWWWYg00X/Wut/ucfyWx/+gy/wvZT0002000"]
@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0)]

@[expose] def hint_kissat_fill_u64 : armIsa.Hints := _decH #[
  "G33280898031B070318089708031B370B60000000035164451A3010035164452A730202351644517301003",
  "516445173010035164451730100756D67656D606B6iWXxtWWWdky00aWnWWWWXYWWW00YWemWWWenWWW10aWe",
  "vpaaWZciG0Xv/kl///cy///T0000000"]
@[expose] def ext_kissat_fill_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_u32 : armIsa.Hints := _decH #[
  "X221000603070404030318080B12140L0B3D0B0417032B0C27034M0B0408080201140B8000000022614518",
  "201013C46145183010326145182010136145L8030000445NLL8611M40101645NLL861PMSD146X0100645NL",
  "L861PMSD24A6X02005I69696A6F6aWWiXZWWmuWWWWW00XWeaWaWWWWWWXWYY00maYWWeaYYWmemfXA0aWWWWW",
  "WaWWWW00Z+/tv//ltxx+/klbz30XWWWWWWWWWWWWe000000"]
@[expose] def ext_kissat_sort_u32 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_max_u64 : armIsa.Hints := _decH #["22B050000000000050000000"]
@[expose] def ext_kissat_max_u64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_delta_ticks : armIsa.Hints := _decH #[
  "J24040604042700070703051114011505050305200150010024551142010050646569626aqWe008040mWYW",
  "00x/+v/N0000000"]
@[expose] def ext_kissat_elim_delta_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lcg_next : armIsa.Hints := _decH #[
  "425050505010200113610000000ZV0000000"]
@[expose] def ext_kissat_lcg_next : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_get64 : armIsa.Hints := _decH #[
  "8231524043505050510015001000XvK00010iuG0d//T0000000"]
@[expose] def ext_kissat_ext_get64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_ext_set64 : armIsa.Hints := _decH #[
  "5331524340410000000026656XvK00010YuG0Z//T0000000"]
@[expose] def ext_kissat_ext_set64 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dec_clause_count : armIsa.Hints := _decH #[
  "8321211020111020120000000100000002B676mY90aWm00YWeI000/x/kR0000000"]
@[expose] def ext_kissat_dec_clause_count : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mark_added_literal : armIsa.Hints := _decH #[
  "M37040409172812010A0A1615110114040401010101011000000003V60626YgaYw10mWW00eWWG0muWWWe40",
  "////lt+V0000000"]
@[expose] def ext_kissat_mark_added_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_mode_state_init : armIsa.Hints := _decH #[
  "YE211404170707040611020104071414040611041111011104111101110411110111041111010121212131",
  "04111101110411110111041111011104111101012121212131010411110101210511110120000000114501",
  "0000NL6367636563656365636Q636563656365636T626369636anefYqggggYfYfYfYfbbbbXanananamfWmX",
  "5000aWWXW00eWWmWWWWWWaWaWaWaWWWWWYWYWYWYWWmWWi00l//////////////////////////////t/xy/V0",
  "000000"]
@[expose] def ext_kissat_mode_state_init : List (SigEntry × Nat) := []

@[expose] def hint_kissat_swap_averages : armIsa.Hints :=
  let h := _decH #[
  "YT32070208160114031A2434040A14031A2434040A14031A2434040A14031A2434041411011A0A0A010707",
  "060108120354030454030454030451010328083A0A0A08180328083A0A0A08180328083A0A0A0818032808",
  "3101010815111101B0445A887D1040001445A887D1040001445A887D1040001345A8870300011451110101",
  "445YG7YJ8YI1040001445YG7YJ8YI1040001445YG7YJ8YI10400024YG745Y64YI118401014YG745Y64YI11",
  "8401014YG745Y64YI11840103663013283190428221002291JI656368656368656368656X46C6C6U6G6G6J",
  "636YeWkiWZpWWyuWdcWkuXxWdiWzmXWXbWywaXvqeZpemdcnWG000XWWWeWWYWWWmWXWWaWWmWaYWWWWWWmWWX",
  "WWWYWWWaW00aWZcaWvnWcieXpYWceWvWZaWimWXiWXieWYumWbnWWhYWW00X////y///l//x//+//y//t/+//t",
  "xt////+///z///x///tlL0003000"]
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
