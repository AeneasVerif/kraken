module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X19))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X19)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : armIsa.Hints := _decH #[
  "R10010201000304020100030402010003040201000304020100020200565G458454452351000000XWWWW20",
  "ammmmH00000"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : armIsa.Hints := _decH #[
  "YR250006000002020400070802040007080204000708020400070802040002020204060201020200040204",
  "00070802040007080204000708020400020202040417090101022506020100051901051003010005190100",
  "01020022010270012001010221002032YB2YC1020002012001001YG10100050221002002YB2YQ102000102",
  "0019G5G458454452351F58454452351YWWWXWWWXWWWWWWWWWWWWW00mWmWWWeYeWWWWWWWWWWWWWf00eeagaa",
  "YbXaWWWWWWWWWWWWWaL0vWWWYWXWWWWYW00l/ddtZtpxnzttymmmn+ammmmns500000"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := []

@[expose] def hint_f64u_add_slow : armIsa.Hints := _decH #[
  "S2505060107020004030803030807070203000901011309010111100220012001043L2D4I8113010102023",
  "0aWWWW00eWWW00aWWbWWe50ZWWmW00d/pk/q/+i500000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_add : armIsa.Hints := _decH #[
  "XD200201040305000300020202010101070713090103020001030103020301020402000201000201020002",
  "0102021001200101020013S6151F6XWWW0000Xb00YWWWuWW00X/mipuXt/yrP00000"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_sub : armIsa.Hints := _decH #[
  "U2A050B080004070C07070C0D01070101070B080300090202110907071C1220012001043NBB4GC17301000",
  "XWWWWW00aWYWWWW00XeWWY50uWeaW00Z//tzd//pH00000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_mul : armIsa.Hints := _decH #[
  "ZJ2505030400000702080208010D0103040400030307000D0B0307000D0B0307000D0B0307000D0B030700",
  "030303020A042003030700080D030700080D030700080D030700080D030700030303010A04230207010802",
  "01030201021901030703190101000302030202010602120003031209010130012001042J1G8224202021XM",
  "221410200CT5G458454452351G5G458454452351V6151YWWWXWmWWWWWWWWWWWWWWWWWWW00aWWWWWWYWWW00",
  "aYWWWWWWeWWWWWWaWWWWWWWWg50XmWeWeaWWWmWWWXWWeWWWWmWWW00l/lpwWhz///keeeee/taaaaal//hL00",
  "000"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_div : armIsa.Hints := _decH #[
  "ZE25050B0D0402030308010707010D00020204000B0C0204000B0C0204000B0C0204000B0C020400020202",
  "03000402040B3002020100080C020100080C020100080C020100080C02010002020107012603090204020B",
  "320B340A080D04010103062901040A021B0B0002021109020160012001023JDH7E8334B303013JDXOBXM32",
  "71302012YN7JD312B203012Z4BZ32241202003Z4BZ32YN7341330300FO5G4584544523514606B5G4584544",
  "52351A5l///////////V05186XWWWWWWWWWWWWWWWWWWWWWWWW00eWWWaWWWWWWeWWWWWWYWW00YWmaWWWYWWW",
  "WWWWWWWWWWWWW50umWWWWWWXWWWWYWWeWWWWmWW00X/tv+ppX/Xxymmmmnydaaaaal//L00000"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_inv_u64 : armIsa.Hints := _decH #[
  "YQ1505000101030004070103000407010300040701030004070103000101031500040304040204040E0519",
  "0300020404023B06030804040609300104070D040808030929010114010204080109020111030102030902",
  "0110020202500120010303421003012X11X730200051XQB284102002XQBXO23384203007A5G45845445235",
  "1T51XO6XWWWaWWWWW00YWWWWWWWeWYWWWWWW00XWWbWmWYbWXeWWWWW50cWnWeWWaWWWWmWWhWYmWWWX00dnu/",
  "v/yy/xr+yZxn/zkeeeee100000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_from_u64 : armIsa.Hints := _decH #[
  "XM150001010300040701030004070103000407010300040701030001010306070407070207070E05190400",
  "02010304230402010203020230012001020234002003X13X01X44030000685G458454452351P5XW0mWWWWW",
  "WW00aWWWWWWW00XYmXWWWWW10YWeWWbmaWWWW80l/+Xzu/zoYYYY100000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_to_u64 : armIsa.Hints := _decH #[
  "C1106030002020003030102021001200100295l/////////++D160000I0cm00dmiB00000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : armIsa.Hints := _decH #[
  "M23020401070304020108010801070807030204020101000000000XgmW00d///V00000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_log10_u64 : armIsa.Hints := _decH #[
  "b316000101030004070103000407010300040701030004070103000B0B06010103020231020301020D040D",
  "04030D03010202040202030207000301020708061B070B020B0102030B0407040704010701020203020402",
  "05060003030400070803040007080304000708030400070803040003030402030302030405000202030004",
  "070203000407020300040702030004070203000202020303050102340903040109030140012001011X0B17",
  "101001X0B3278103010313200300H85G4584544523512615l//////////+3Y45G458454452351H5G458454",
  "45235100eWWWWWmWWWWWWWWWWW00XWWWWWWWbWWWWWeWWWWWWWWWWW10XaWWWWeXnWWWWYWgqWWeWmsoeWjaWW",
  "WW80ltltoYYYYX/ymmmmmn/////ad////WoYYYY100000"]
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_nlogpown : armIsa.Hints := _decH #[
  "XS20020219330E150001010300040701030004070103000407010300040701030001010306070407070F07",
  "070E0519040007010301230103110F030F03500120010014F121010034F5G9H22I302041G2231102004G2X",
  "D3XC1XG404000204043051320617159K5G458454452351P5XW0eWWWWWWWWWW00YWWWWWWWWYW00neWmWWWWW",
  "nWG0YWaWWYuYWWWWaWW20X///W+yl+vXXXXWy+P000047465"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_get_watermark4 : armIsa.Hints := _decH #[
  "511010902021001200100000004000lN00000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : armIsa.Hints := _decH #[
  "423030902100000000000004000lN00000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64
