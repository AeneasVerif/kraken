module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rsi, Reg64.r12, Reg64.rdi, Reg64.rax, Reg64.r8, Reg64.r14, Reg64.r15,
  Reg64.rdx, Reg64.rcx, Reg64.rbp]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.z), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi),
  (.gpr Reg64.r8), (.gpr Reg64.r9), (.slot 0 .w64), (.gpr Reg64.r14), (.gpr Reg64.rbx),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.rbp)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : x64Isa.Hints := _decH #[
  "R100102000304010200030401020003040102000304010300010300001P51000000XWWWW00appppJ000000", "0"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : x64Isa.Hints := _decH #[
  "X9250106011003060002001003031207030200250600020105170205110302010517020102000120020280",
  "0120010000000010202002032R0S2020002012001001X020100050202002002R0XA2020001040010230eWW",
  "WaWWWaWWW00YWYWWWXWfWWWWf00XXWnemmeqamWWWaL0XWWW00Z/yy+yk+lkds+//Zs5000020200"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def hint_f64u_add_slow : x64Isa.Hints := _decH #[
  "S2505060008020103090303040908080203010700001307080818110020010001043L2H4I918301000aWWW",
  "W00eWWW00aWWbWWe50XWWWW00d/pk/q//i50000000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_add : x64Isa.Hints := _decH #[
  "XD210208030005010001020202080404080810070400000408040801000304000800010004010004000304",
  "0301001001000101020430XWWW0000Xb00YWWWeWW00X/typv/t/yrP0000000"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_f64u_sub : x64Isa.Hints := _decH #[
  "XF2105000A01030903030409080908080309000A0301070202130709091201130204020104030104030002",
  "030201020220012001043N0F4GB1930103F2305K2210420340XWWWWW00aWYWWWW00eWXeWWY50XWWWeWWWW0",
  "0X/x+f/Ztzd//xH0001000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_mul : x64Isa.Hints := _decH #[
  "YE25050C030101020D040D080E0F0E0C030C100D010C300E010C200D030E040D0E000D080D170300040017",
  "030003040304010C00060C01030004000100030100030C0003000100030104041807000850010001000000",
  "00000000042JEIF2DC202021SD2EC102000aWWWWWWWeaWWWWWWWWW00YWYWWW00eWWWamWWWWWYWYWWWg50XW",
  "WWaWWWWWWWWWWWWWW00Z/+/dlvdop+/l//x/x///hL00004026700"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_div : x64Isa.Hints := _decH #[
  "YQ2505000402080710030902000209033714020002360307080A0009300403030809030803090A03080903",
  "080A03090803090A0308090308020309080207080100010308040801040301040300040304010004040100",
  "0013070808600100010000000000000002294B83309203012O9M33204203012V2X14330920308A63183413",
  "03122305428121448325309334341020840221402243042522902X35l///////////V051mWWWWWWWWWWWWW",
  "WWWWWW00YWaWWm00XWWWWfWWWWWWWWXWYWWe50aeWWeWXeqgbXaWWWWWWW00Z/xy+/olbl//////mz/x//lL00",
  "05000"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_inv_u64 : x64Isa.Hints := _decH #[
  "YG1505131501030903030D03030605170903040100093D06030904040607310004080A0409090307280708",
  "14080204090800070810000802000307083D0A00043100040802040A0A0307280708130301008001000103",
  "0332000300020900201270D90200051X0D294102002X0DU23394203021YGD2A4102002YGDYF933A4203010",
  "20030mWWY00mWWWWWWWXWWWWWWWaWXW00eWWWWWWWWmWYmeWXYmWq50aWXeYWambWWYmWaWWWWbmW00+/ld+/z",
  "lz/++lzw/klzu/+tH00001000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_from_u64 : x64Isa.Hints := _decH #[
  "R151306080408080D0808060517040800010304230403000D030D03300130010202340020037360A403000",
  "1020030eWW00YWW00neWH0XWWWWYu00d//d+yl+T00001000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def hint_f64u_to_u64 : x64Isa.Hints := _decH #[
  "C100603010202040400020104100140010000000I0Xe00dt+B0000000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : x64Isa.Hints := _decH #["22004001030000000030000000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64s_add : x64Isa.Hints := _decH #[
  "XP2D0302080505061010010008040305010301000000080808020213070803000308030801000403000800",
  "0100030100030004030401003D0500200100010316D1010102A2309022900aWWWWWW0000aqWWgG0eWWXWWW",
  "WWW00Zl+/old+//otd/YP00011000"]
@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_f64u_log10_u64 : x64Isa.Hints :=
  let h := _decH #[
  "Y3161303040D06033302020303080209010308040610080003000F0304000D080D080D0F080F030004000D",
  "0D0506100D03030D0F020510030D050D02300703000D0708085001000100000000116018101002602Y0aWW",
  "WWWWWWWWW0A33842030103DF200301020031A300YWWWWWaWWW00aWXeWWWWYWWW10YWYWWXWWWWWWX80X/k/l",
  "t/yl////vd/tT000020200"]
  { h with crossData := CrossOracleS00.cd_x64_f64u_log10_u64 }
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_nlogpown : x64Isa.Hints := _decH #[
  "721020217315D06200100010134G5C9E2FD30204040610A3320745202462024115900mWX00eXWG020/dz+P",
  "000050267A00"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_get_watermark4 : x64Isa.Hints := _decH #[
  "337100010010001000J0004000/N0000000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : x64Isa.Hints := _decH #[
  "64710000808001000000000J00040e00l/N0000000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128, hint_f64s_add,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
