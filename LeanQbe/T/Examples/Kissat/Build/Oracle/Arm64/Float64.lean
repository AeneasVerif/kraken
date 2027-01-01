module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X23))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X23)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : armIsa.Hints := _decH #[
  "R10010200030401020003040102000304010200030401020001020200556464646451000000XWWWW00appp",
  "pJ0000000"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : armIsa.Hints := _decH #[
  "X9250106011200060207021200001308070702250602070105180705110007010518070107020122070780",
  "0170010000000010227002032R2S7020002017001001X070100050227002002R2XA702000104001023CB60",
  "63626165676C676C64656eWWWaWWWaWWW00YWYWWWXWfWWWWf00XXWnemmeqamWWWaL0XWWWeWWWaWWWXWWW00",
  "Z/yy+yk+lkds+//Zs5000020200"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def hint_f64u_add_slow : armIsa.Hints := _decH #[
  "S25050604000201030903030A0900000203010804041308000010110220012001043L2HAI910301005A656",
  "266666aWWWW00eWWW00aWWbWWe50XWYWW00d/pk/q//i50000000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_add : armIsa.Hints := _decH #[
  "XC210200030405010401020A10020200001408020202000400040102030002040201020001020002030003",
  "0102100120010102043D96262636561616460606263616XWmW0000Xb00XWZWaWfaW00X/typv/t/yrP00000",
  "00"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_f64u_sub : armIsa.Hints := _decH #[
  "XF2B050309010C0A0C0C040C000A00000D0A0309000108020210080A0A1C01100C040C0102000102000302",
  "000201020220012001043N3F4GC1A30100B8656766666660606263616XWWWWW00aWYWWWW00eWXeWWY50mXm",
  "WWeWWWW00X/x+f/Ztzd//xH0000000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_mul : armIsa.Hints := _decH #[
  "YD25050E04010102070A07000F0G0F0E040E10070B0E300F0B0E2007030F04070F00070A07180213031802",
  "0200030003010E02060E01000203020102000102000E020002010200010303100802005001200100000000",
  "000000042JFIG27E202021S72FE10200NA636563636563636164616565616563606062636165636aWWWWWW",
  "WfaWWWWWWWWW00YWYWWW00eWWWamWWWWWYWYWWWg50XWYWcWWegbWWWWWWWWW00Z/+/dlvdop+/l//x/x///hL",
  "00004025600"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_div : armIsa.Hints := _decH #[
  "YQ2505000A020C08190306000900090338140200023603080C040004300403030A09030A03090C030A0903",
  "0A0C03090A03090C030A09030A0203090A0208020B00010302040201020301020300020302010204040100",
  "001308000060012001000000000000000229ABC3309203012O9M3320A203012V2X1A330420309020719631",
  "332733802013022315427228348309314327341122720221404290241R6606362605l///////////V86168",
  "5l///////////V051360606364656565676360606263616560636mWWWWWWWWWWWWWWWWWWW00YWaWWm00XWW",
  "WWfWWWWWWWWXWYWWe50aeaWiWXeqgbXaWWWWWWW00Z/xy+/olbl//////mz/xullL0005000"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_inv_u64 : armIsa.Hints := _decH #[
  "YG1505101501000900000700000H05180900030102093D06030C040406083100040A09040C0C0308200800",
  "140007040C000208001203000703020800320D00043100040A0C040D0D0308200800100001028001200103",
  "0337200300022900201272D90200051X0D2C4102003X0DU72Y0BI33C4303021YG22D4102003YG2YF92Y0BI",
  "33D43030102003K5666260606C616462626B616D6165696266616A6mWWY00mWWWWWWWXWWWWWWWaWXW00eWW",
  "WWWWWWmWYmeWXYmWq50aWXeYWambWWYmWaWWWmbmY00+/ld+/zlz/++lzw/klzu/+tH00001000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_f64u_from_u64 : armIsa.Hints := _decH #[
  "R151006040304040704040H05180304020100032003000207000700300100010202030020037062A303000",
  "102003A3626260606C616562626eWW00YWW00neWH0faWWeYu00d//d+yl+T00001000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def hint_f64u_to_u64 : armIsa.Hints := _decH #[
  "C10060301020204040002010210012001004362616160000I0Xg00dt+B0000000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : armIsa.Hints := _decH #["222000000000000030000000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64s_add : armIsa.Hints := _decH #[
  "XO2703020005050H121201030002040501040103031000000A0A1408000000030403040100020300040001",
  "000301000302000303010337050220012001031671310104A230402240XP204312043H06060606M6262636",
  "561616460606263616aYWWWWW0000aqWWgG0aWiWmXamWWWW00Zl+/old+//otd/YP00011000"]
@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def hint_f64u_log10_u64 : armIsa.Hints :=
  let h := _decH #[
  "Y316100003070600300A0A0000040A090100040306120404000407000304020A020A02070A070004030402",
  "020506100203030207030510020205020330080400020800005001200100000000116214101002622Y0aWW",
  "WWWWWWWWW0I304320301032730030402003XK23030201302230J3616E67666060606063616166616364606",
  "362600YWWWWWaWWW00aWXeWWWWYWWW10YWcWYrbWYWWaX80X/k/lt/yl////vd/tT00011000"]
  { h with crossData := CrossOracleS00.cd_arm_f64u_log10_u64 }
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_nlogpown : armIsa.Hints := _decH #[
  "721020218315G0H200120010134E5F9J27G3020404061053320A352003620032159F600mWX00eXWG020/dz",
  "+P000050256A00"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_get_watermark4 : armIsa.Hints := _decH #[
  "610000802020210012001002063600004000/N0000000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : armIsa.Hints := _decH #[
  "9230308020303000003100000000406361606000040i00l/N0000000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128, hint_f64s_add,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64
