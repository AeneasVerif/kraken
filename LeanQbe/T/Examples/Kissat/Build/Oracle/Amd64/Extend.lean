module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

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
  "L400001121301040045261710120402041228083707400100010000000000000000349A15813361000ZmwW",
  "qZZuYH0eXW00oWaaWm00XmeeWWWuW00l///+h/tt+/V0000000"]
@[expose] def ext_kissat_weaken_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_weaken_clause : x64Isa.Hints := _decH #[
  "XR4A010024320200041B0B191C081A0D2033030D0004030401000407450100042601000400041113100400",
  "041E20030D2130000D00040745262311048001000100000000000000027P9RCNBS8UA4FH2117Y810074FH2",
  "S8P9RCNBUA2107622C8P9RCNBS8UA4FH2YBE2138Y82119P9RCNBS8UA4FH2YBEYH1139g8101BP9RCNBS8UA4",
  "FH2YH1YI3YO0YBE0Bs8001020010Xmu+WXuWjWgWWZWZuWWWkWooXvH0YWWYWemWWWWWaaWaWWmXWWWWWWW00X",
  "WXXWaeWaWfWYYaYaWemoWYWWmY00mWcWWyWaaWWWWWWuWWWdWmWiu00Z/y/zz/tl/t/b/vvtvt/ccf/x/+XvV0",
  "00052345000"]
@[expose] def ext_kissat_weaken_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_extend_stack : x64Isa.Hints :=
  let h := _decH #[
  "YD271811120D5D350004031310041A0F0D204D0D18080C1D04380809090403043G03040D0C0303040D2C2D",
  "0C0C03030H0D0H0D0D1A2B0B040D0913091E09191D0D243B0B1503131A040D090A040DD00000000467C2A1",
  "490400005C2496788A110501016C2496788A1E00600044X2F67C2A11A401015X2F67C2A1X4A10501005X2F",
  "67C2A1X4A13501036XD0X2F67C2A1XGC06X00007XD0X2F67C2A1XGCX4A137X010D7XF8C2YHCXD067X2FA10",
  "700007XD0X2F67C2XF8YHCA113701047XF8C2YHCXD067A1X2F29A702029XF8C2YHCXD067A1X2FZEAZD91B9",
  "01000YeZmWWofWXmWWWWciWWWZmWcWmWlWYWoWXvyYL0YWaWWWaaaWWYWWYXWXWWmXYWYWWWWaWWWeWXWWWW00",
  "XeYmXWYYYWWXeWneqWmWgWnaXaWbWYmWmaWWoYWe00XmWWWWWWmWWZWYaXWWWmYYWYWXWWWWWWeaW00Xzdwlz/",
  "xxx//zl+zcp+//h+ytyt/r/w/+/p/+hx/lV000052345000"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_extend_stack }
@[expose] def ext_kissat_extend_stack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unpermute_model : x64Isa.Hints :=
  let h := _decH #[
  "Z72005241102030D020218040304100D0H0D1A290904360917071B29090436091A0A1A29090436091B0B19",
  "23030436031A0A130H041327070436071909140D0H0D1101181G0808010101181G0808010101181G080801",
  "0101181G080803010H041101181G08080304B000000053H2O0G20340005O0J8C1G2H219581005O0J8C1G2H",
  "213581047O0J8C1G2H2S3TA19781018O0J8C1G2H2S3XCBTA19881018O0J8C1G2H2XRAS3XCB19881017YA9O",
  "0J8C1G2H2XRA137G1037YT3O0J8C1G2H2YS9177G1022H2O013201002H2O013201005aV6A6A6A6I6bWWWgWb",
  "WYmXeWWWedWuWaZmimkXoXucedWuWWeYWfH0XWWWmWWWWWWWWWWWYWWeWeWWaWWWmWWYWWWeWWWWWWW00mWWgW",
  "WWWWWWWWYmXWWaWbWWYWWWeWWXWWWaWbWYeaY40XWWeWaWYWWWWWYXWeWnWmaaYWmmeYYXWeWWXWWW00l+k//X",
  "z/+//l/t/uiz/lt/q/tx/+/l/xz//lt/mvvYpvN000022300"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_unpermute_model }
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
