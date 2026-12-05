module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS16

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.r8), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.flag CondCode.z), (.flag CondCode.l), (.gpr Reg64.r9), (.gpr Reg64.rsi), (.gpr Reg64.rdi),
  (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.r15),
  (.gpr Reg64.rbp), (.flag CondCode.g), (.flag CondCode.nc)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_weaken_binary : x64Isa.Hints := _decH #[
  "L4000011213010400452617101204020412280837072001000100349A15813361000ZmwWqZZuYH0eXW00oW",
  "aaWm00XmeeWWWuW00Z///+h/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : x64Isa.Hints := _decH #[
  "XR4A010024320200041B0B191C081A0D2033030D0004030401000407450100042601000400041113100400",
  "041E20030D2130000D000407452623110460010001027P9RCNBS8UA4FH2117Y810074FH2S8P9RCNBUA2107",
  "622C8P9RCNBS8UA4FH2YBE2138Y82119P9RCNBS8UA4FH2YBEYH1139g8101BP9RCNBS8UA4FH2YH1YI3YO0YB",
  "E0Bs8001020010Xmu+WXuWjWgWWZWZuWWWkWooXvH0YWWYWemWWWWWaaWaWWmXWWWWWWW00XWXXWaeWaWfWYYa",
  "YaWemoWYWWmY00mWcWWyWaaWWWWWWuWWWdWmWiu00/y/zz/tl/t/b/vvtvt/ccf/x/+XvV000052345000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : x64Isa.Hints :=
  let h := _decH #[
  "Y6231712180D5D350004011110041B0F0D2D014D1A0A0E1D04390907070401043G01040E0000042E2E0E00",
  "000H0H0D172000040D0119011B01111D24300015001019040709040DE00000000463C8A2490400005C8496",
  "387A210501016C8496387A2E00600044X2F63C8A21B401015X2F63C8X4BA21C501005X2F63C8X4BA210501",
  "025XDCX2F63C8A20500016XDCX2F63C8A2XGE06X00007XDCX2F63C8A2XGEX4B117X01087XFAC8YEEXDC63X",
  "2FA20700007XDCX2F63C8XFAYEEA219701047XFAC8YEEXDC63X2FA2279702019XFAC8YEEXDC63X2FA2Z89Z",
  "7710901000fWkWWofWXmWWZcWWZmWcWmZuWYWoWXvyYL0aeaWWWmaWWYWWamWWmYWYWWWWWXWWeWXWWWW00YaY",
  "WaWeYWWXeWoeWWeXaXaWbWaWmmaWWoYWe00cWWWWWWmWcXYaWWmYYWYWeWWWWWWeaW00Xxpv/t/lx//zl+vd//",
  "lytyt/r/t++/p/+hx/lV000052345000"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : x64Isa.Hints :=
  let h := _decH #[
  "Z62005241102030D020218040304100D0H0D1A290904360917071B29090436091A0A1A29090436091B0B19",
  "23030436031A0A130H041327070436071909140D0H1101181G0808010101181G0808010101181G08080101",
  "01181G080803010H141101181G08080304C000000053H2O0G20340005O0J8C1G2H219581005O0J8C1G2H21",
  "3581047O0J8C1G2H2S3TA19781018O0J8C1G2H2S3XCBTA19881018O0J8C1G2H2XRAS3XCB19881017YA9O0J",
  "8C1G2H2XRA137G1037YT3O0J8C1G2H2YS9177G1022H2O013201002H2O013201002H2O013201005aS6A6A6A",
  "6J6XeWWXeWqWgWbWWWedWuWaZmimkXoXucedWuWWeYWfH0eWWemWWWWWWWWWWYWWeWeWWaWWWmWWYWWWeWWWWW",
  "WW00aWWaeWWWWWWWWWmXWWaWbWWYWWWeWWXWWWaWbWYeaY40aWXWWmWeWWWWYXWeWnWmaaYWmmeYYXWeWWXWWW",
  "00Z/pt/tdt/x/z/+/+iz/lt/q/tx/+/l/xz//lt/mvvYpvN000022300"]
  { h with crossData := CrossOracleS16.cd_x64_kissat_unpermute_model }
@[expose] def ext_kissat_unpermute_model : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend : x64Isa.Hints := _decH #["0010230100000000070001000"]
@[expose] def ext_kissat_extend : List (SigEntry × Nat) :=
  [(("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 24)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_weaken_binary,
    hint_kissat_weaken_clause, hint_kissat_extend_stack, hint_kissat_unpermute_model,
    hint_kissat_extend]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
