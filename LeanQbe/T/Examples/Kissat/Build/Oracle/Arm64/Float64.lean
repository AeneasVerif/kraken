module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X19))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : armIsa.Hints := _decH #[
  "R10010200030401020003040102000304010200030401020001020200556464646451000000XWWWW00appp",
  "pJ0000000"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : armIsa.Hints := _decH #[
  "YR250106010201020407080102040708010204070801020407080102040102020204060200020204010204",
  "07080102040708010204070801020401020202040417090000022506020001051900051103000105190001",
  "000201220000800100010000000010220002032YB2YC0020002010001001YG00100050220002002YB2YQ00",
  "2000102001LF646464645116063676464645116165676C676C64656YWWWXWWWXWWWWWWWWWWWWW00mWmWWWe",
  "YeWWWWWWWWWWWWWf00eeagaaYbXaWWWWWWWWWWWWWaL0vWWWWWXWWWWWW00//ddtZtpxnzttypppp+appppps5",
  "0000000"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := []

@[expose] def hint_f64u_add_slow : armIsa.Hints := _decH #[
  "S2505060007020103080303040807070203010900001309000010110220012001043L2H4I8103010102023",
  "5A656266666aWWWW00eWWW00aWWbWWe50ZWWWW00d/pk/q//i50000000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_add : armIsa.Hints := _decH #[
  "XD210200040305010301020202000000070713090003020003000301020300020402010200010200020300",
  "030102100120010102001D96262636561616460606263616XWWW0000Xb00YWWWuWW00X/typv/t/yrP00000",
  "00"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_sub : armIsa.Hints := _decH #[
  "XF2A050B08010C0D0C0C040D000700000C070B080301090202100907071D01100D030D0102000102000B02",
  "000201020220012001043NBF4GD1730100B8656766666660606263616XWWWWW00aWYWWWW00eWXeWWY50XWW",
  "WuWWWW00X/x+f/Ztzd//xH0000000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_mul : armIsa.Hints := _decH #[
  "a425050304010102080702000C0800030404030103070C0B0103070C0B0103070C0B0103070C0B01030701",
  "030303020A0423010307080C010307080C010307080C010307080C01030701030303000A04230207000802",
  "00030002001902030703190202000300030104020604010002030201020001020004020002010200010303",
  "100902005001200100000000000000042J0I8224202021XM220410200X1A63656764646464511636964646",
  "46451163636164616565616563606062636165636mWWWWWWXWmWWWWWWWWWWWWWWWWWWW00aWWWWWWYWWW00X",
  "WWWWoWWWWWWeWWWWWWaWWWWWWWWg50iWWWmWWWeaWWWmWWWWWWeWWWWWWWW00l/xyz/a+glxz///kfvvvv/tay",
  "yyy///hL0000000"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_div : armIsa.Hints := _decH #[
  "aG2505070802000903010304070C010304070C010304070C010304070C0103040103030403060704070403",
  "39020102080C0B0102080C0B0102080C0B0102080C0B01020801020208020002360309070C000430040303",
  "0708030703080C03070803070C03080703080C0307080307020308070209070A0001020703070103020103",
  "02000302020102040401020210090200600120010000000000000002298B03374203012XI4XG3320820301",
  "2YJ2YL8330420300X5660676464646451162605l///////////VC6464646451161685l///////////V0513",
  "60606364656565676360606263616560636YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00eWWWWWWWWWWWWWWW00",
  "aWWWXaWWWWWWWWaWWWWWWaWWWWWWWe50XnWWXWWbYneqamWWWmWWWWWWXWWWWWW00l/lpx+fyr//////+Zt+fv",
  "vvvtmyppppplL0000000"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_inv_u64 : armIsa.Hints := _decH #[
  "ZB1505000100030407010003040701000304070100030407010003010000031501030803030203030E0519",
  "0802030100083B06030804040609310004070C040808030920090014000204080002090010030002030209",
  "00320C0004310004070B040C0C030920090012020102800120010303320003000208002012X10X78020005",
  "1XQB284102002XQBXO23384203021ZA22C4102002ZA2Z9833C420300P964646464511666260606C6164626",
  "26B616D6165696266616A6XWWWaWWWWW00XWWWWWWWWYWWWWWWWeWYWWWWWW00mWWWWWWWXWWbWmWYbWXeWWWW",
  "W50eWYmaWfWgWWbWWeWWWWhWYmWWWW00Xz++lz/w/x/zy/xr+y/xn/zkfvvvvH0000000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_from_u64 : armIsa.Hints := _decH #[
  "XM150001000304070100030407010003040701000304070100030100000306070407070207070E05190402",
  "00010304230403000203020330013001020234002003X13X00X44030000F764646464511626260606C6165",
  "62626mWWWWWWW00aWWWWWWW00XYmXWWWWW10YWWWWbmaWWWW00l/+lzu/zokkkkD0000000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_to_u64 : armIsa.Hints := _decH #[
  "C10060301020204040002010210012001004362616160000I0Xe00dt+B0000000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : armIsa.Hints := _decH #[
  "M2302040007030402000800080007080703020402000000A06166606060606361616000000XgmW00d///V0",
  "000000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64s_add : armIsa.Hints := _decH #[
  "XP2304020005050E1212010400070205010201040404000000080812090002020004000401020400020702",
  "01020001020002040004010433050220012001031631410108A2314022411230002200XL23000404120002",
  "30004041200H06060606M6262636561616460606263616aWWWWWW0000aqWWgG0eWWZWWWWWW00Zl+/old+//",
  "otd/YP0002000"]
@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_log10_u64 : armIsa.Hints :=
  let h := _decH #[
  "b316000100030407010003040701000304070100030407010003010B0B00000302060230020300020C040C",
  "04030C03000202040202030207030001020708061B070B020B0002030B0407040704000700020203020402",
  "05060301030407080103040708010304070801030407080103040103030402030302030405020102030407",
  "01020304070102030407010203040701020301020202030305000234090304000903005001200100000000",
  "11X0B17101001X0B3278103010303200300XA7646464645116164656060606360616967666060606063616",
  "16A6464646451161636864646464511606362600eWWWWWmWWWWWWWWWWW00XWWWWWWWbWWWWWeWWWWWWWWWWW",
  "10XaWWWWWXnWWWWWWgqWWeWWsoeWYqWWWW00/tltokkkkj/ypppppn/////a/////lokkkkD0000000"]
  { h with crossData := CrossOracleS00.cd_arm_f64u_log10_u64 }
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_nlogpown : armIsa.Hints := _decH #[
  "721020219315F0E200120010134G5H9I22F3020504053061320715208192301020312159F600mWX00eXWG0",
  "20/dz+P00014857600"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_get_watermark4 : armIsa.Hints := _decH #[
  "610000902020210012001002063600004000/N0000000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : armIsa.Hints := _decH #[
  "9230309020303000003100000000406361606000040e00l/N0000000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128, hint_f64s_add,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64
