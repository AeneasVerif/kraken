module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.r8, Reg64.rsi, Reg64.r9, Reg64.rcx, Reg64.rbx, Reg64.r12,
  Reg64.r15, Reg64.r14]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.flag CondCode.nz), (.gpr Reg64.r9), (.slot 0 .w64), (.gpr Reg64.rbx), (.gpr Reg64.r15),
  (.gpr Reg64.r12), (.gpr Reg64.r14)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : x64Isa.Hints := _decH #[
  "R100102000304010200030401020003040102000304010300010300001P51000000XWWWW00appppJ000000", "0"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : x64Isa.Hints := _decH #[
  "YR250106010301030402070103040207010304020701030402070103040103030304060308020304010304",
  "02070103040207010304020701030401020202030314090808022506000801051908051100080105190801",
  "080201220808800180010000000010228002032YB2YC8020002018001001YG80100050228002002YB2YQ80",
  "20001020012X351T51YWWWXWWWXWWWWWWWWWWWWW00mWmWWWeYeWWWWWWWWWWWWWf00eeagaaYbXaWWWWWWWWW",
  "WWWWaL0vWWWWWXWWWWWW00//ddtZtpxnzttypppp+appppps50000000"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := []

@[expose] def hint_f64u_add_slow : x64Isa.Hints := _decH #[
  "S2505060008020103070303040708080203010900001309080818110020010001043L2H4I718301000aWWW",
  "W00eWWW00aWWbWWe50ZWWWW00d/pk/q//i50000000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_add : x64Isa.Hints := _decH #[
  "XD210208030005010001020202080404080810090400000408040801000304000800010004010004000304",
  "0301001001000101020010XWWW0000Xb00YWWWuWW00X/typv/t/yrP0000000"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_sub : x64Isa.Hints := _decH #[
  "XF2105000A01030703030407080708080307000A0301090202130907071201130204020104030104030002",
  "030201020220012001043N0F4GB1730103F2302K2230420100XWWWWW00aWYWWWW00eWXeWWY50XWWWuWWWW0",
  "0X/x+f/Ztzd//xH0001000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_mul : x64Isa.Hints := _decH #[
  "a425050003010102070402080A0708000303000100040A0A0100040A0A0100040A0A0100040A0A01000401",
  "00000002010320010004070A010004070A010004070A010004070A01000401000000080103200204080702",
  "08000804081904000200190400040804080103000603010400080001000401000403000400010003010404",
  "180900085001000100000000000000042J8I7223202021XM22831020CS2304143142400224112304143142",
  "40022411230414314240022411230414314240022412XG51X351mWWWWWWXWmWWWWWWWWWWWWWWWWWWW00aWW",
  "WWWWYWWW00XWWWWoWWWWWWeWWWWWWaWWWWWWWWg50iWWWmWWWWWWWWmWWWWWWeWWWWWWWW00l/xyz/a+glxz//",
  "/kfvvvv/tayyyy///hL0002000"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_div : x64Isa.Hints := _decH #[
  "aG2505030702080900010003040A010003040A010003040A010003040A01000301000000040A0300030204",
  "39000100070A0A0100070A0A0100070A0A0100070A0A01000701000007000300360409070A030233080404",
  "0207040204070A04020704020A04070204070A040207040200040702000902010301000204020104000104",
  "00030400000100080801000018090008600100010000000000000002297B83432203012XI2XG4303820301",
  "2YJ0YL834322030CXM23041431424002241123041431424002241123041431424002241123041431424002",
  "2414X351X651C5l///////////V051YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00eWWWWWWWWWWWWWWW00aWWWX",
  "aWWWWWWWWaWWWWWWaWWWWWWWe50XnWWXWWbYneqamWWWmWWWWWWXWWWWWW00l/lpx+fyr//////+Zt+fvvvvt/",
  "yppppplL0002000"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_inv_u64 : x64Isa.Hints := _decH #[
  "ZB150500010003040801000304080100030408010003040801000301000003150103070303020303060519",
  "0703040100073306030704040609310004080A040707030928090814080204070800090810000802000309",
  "08320A00043100040802040A0A030928090813030100800100010303320003000207002012X10X77020005",
  "1XQB274102002XQBXO23374203021ZAB2A4102002ZABZ9733A420303Y22305XB2305823011T51XWWWaWWWW",
  "W00XWWWWWWWWYWWWWWWWeWYWWWWWW00mWWWWWWWXWWbWmWYbWXeWWWWW50eWYmaWfWgWWbWWeWWWWhWYmWWWW0",
  "0Xz++lz/w/x/zy/xr+y/xn/zkfvvvvH0001000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_from_u64 : x64Isa.Hints := _decH #[
  "XM150001000304080100030408010003040801000304080100030100000306080408080208080605190408",
  "00010304230403000203020330013001020234002003X13X00X440300001R51mWWWWWWW00aWWWWWWW00XYm",
  "XWWWWW10YWWWWbmaWWWW00l/+lzu/zokkkkD0000000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_to_u64 : x64Isa.Hints := _decH #[
  "C100603010202040400020104100140010000000I0Xe00dt+B0000000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : x64Isa.Hints := _decH #[
  "M20020308040003020708070807040804000203020702000000000mW00d///V0000000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64s_add : x64Isa.Hints := _decH #[
  "XP200302080505061010010308020405010401030303080808070714090804030408040801030804030203",
  "01030401030403080408010330050020010001031601310108A2315022511230004050200XL23000405020",
  "002300040502000aWWWWWW0000aqWWgG0eWWZWWWWWW00Zl+/old+//otd/YP0002000"]
@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_log10_u64 : x64Isa.Hints :=
  let h := _decH #[
  "b316000100030408010003040801000304080100030408010003010C0C00000302060033000403000A080A",
  "08040A04030000080000040002040301000207061C020C000C0300040C0802080208030203000004000800",
  "05060401040802070104080207010408020701040802070104080104040400080800030205000100040802",
  "01000408020100040802010004080201000401000004000005000234090304000908085001000100000000",
  "11X0C12101001X0C30271030103032003003R51YS51X45100eWWWWWmWWWWWWWWWWW00XWWWWWWWbWWWWWeWW",
  "WWWWWWWWW10XaWWWWWWnWWWWWWWaWWWWWaoeWYqWWWW00/tltokkkkj/ypppppn/////a/////lokkkkD00001",
  "600"]
  { h with crossData := CrossOracleS00.cd_x64_f64u_log10_u64 }
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_nlogpown : x64Isa.Hints := _decH #[
  "721020219315C06200100010134D5E9F22C302050407308132090520606201022301115900mWX00eXWG020",
  "/dz+P00014679800"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_get_watermark4 : x64Isa.Hints := _decH #[
  "339100010010001000J0004000/N0000000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : x64Isa.Hints := _decH #[
  "64910000808001000000000J00040e00l/N0000000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128, hint_f64s_add,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
