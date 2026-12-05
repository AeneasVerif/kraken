module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.r8, Reg64.rcx, Reg64.r12, Reg64.rbx, Reg64.rsi, Reg64.r15,
  Reg64.r14]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.rsi),
  (.flag CondCode.nc), (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.flag CondCode.nz), (.slot 0 .w64), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r15),
  (.gpr Reg64.r14)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_f64u_msb64 : x64Isa.Hints := _decH #[
  "R100102000103040200010304020001030402000103040300050100001P51000000XWWWW00a////V000000", "0"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : x64Isa.Hints := _decH #[
  "YR260507050301010302080901030208090103020809010302080901030501010103070104000103020103",
  "020809010302080901030208090103050202020101130A0404022607000405061A040615000405061A0405",
  "04020522040070010001010224002032YB2YC4020002010001001YG40100050224002002YB2YQ402000102",
  "0012X351T51YWWWXWWWXWWWWWWWWWWWWW00mWmWWWeYeWWWWWWWWWWWWWf00eeagaaYbXaWWWWWWWWWWWWWaL0",
  "vWWWWWXWWWWWW00l/ddtZtpxnztty////+a/////s50000000"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := []

@[expose] def hint_f64u_add_slow : x64Isa.Hints := _decH #[
  "S2606070004020503010801010804040201050A0000110A040414150020010001043L2D3I814301000aWWW",
  "W00eWWW00aWWbWWe50ZWWmW00d/pk/q/+i50000000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_add : x64Isa.Hints := _decH #[
  "XD2502040100060500050202020403030404100A0300000304020402000103000400050003050003000100",
  "0300001001000101020010XWWW0000Xb00YWWWuWW00X//ip/zt/yrP0000000"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_sub : x64Isa.Hints := _decH #[
  "U2506000905030108010108010408040408000901050A0404120A0808141020010001043N0B3GB1830102G",
  "2302J22300XWWWWW00aWYWWWW00XeWWY50uWeaW00Z//tzd//pH0001000"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_mul : x64Isa.Hints := _decH #[
  "ZF260600010505030208020804090400010003000003090101000309010100030901010003090101000305",
  "00000002050123000008030910090308100803091009030810080500000004050120020304080204000203",
  "021A040003001A040400030203020204070210050101100A040430010001042J4G8221202021XM22411020",
  "EO2300423130432323102232223130432323102232223130432323102232223130432323102232722302XG",
  "51X351YWWWXWmWWWXXXXWWWWWWWWWWWW00aWWWWWWYWWW00aYWWWWWWeWWWWWWaWWWWWWWWg50XmWeWWWWWWmW",
  "WWWWWeWWWWWWWW00l/lpx/hz///kl/////td///////hL0003000"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_div : x64Isa.Hints := _decH #[
  "ZE2606010C0002030203040808010C0400000C040D090D0C0004090D0C0004090D0C000409040C05000000",
  "02090400040C31000001030D090001030D090001030D090001030D09000105000001080127000A0D030D0C",
  "3D0C330409020300000107200103050D1C0C050000140A000460010001023JBH8E3324C303013JBXOCXM22",
  "81302012YN8JB30DC203012Z4CZ3D230202003Z4CZ3DYN8330130301G23044XB51X451A5l///////////V0",
  "51XWWWWWWWWWWWWWWWWWWWWWWWW00eWWWaWWWWWWeWWWWWWYWW00YWmaWWWYWWWWWWWWWWWWWWWW50umWWWWWW",
  "XWWWWWWWeWWWWWWW00X/tv+/p//Xxy///////d///////L000125400"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_inv_u64 : x64Isa.Hints := _decH #[
  "YQ16060100000103040800010304080001030408000103040800010500000116050301030302030307061A",
  "010302040002300701080003070A3500030409030808010A20040413040203080400010414000402000001",
  "0411000000500100010303024003012X10X710200051XQB283102002XQBXO2318320302Y42300X523001T5",
  "1XWWWaWWWWW00YWWWWWWWeWYWWWWWW00XWWbWmWYbWXeWWWWW50cWnWeWWaWWWWmWWhWYmWWWW00d/+////y/x",
  "r+/xxn/zkl////10001000"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_from_u64 : x64Isa.Hints := _decH #[
  "XM1601000001030408000103040800010304080001030408000105000001070403040402040407061A0304",
  "02000103210300000201020030010001020213002003X11X00X430300001R51mWWWWWWW00aWWWWWWW00XYm",
  "XWWWWW10YWeWWbmaWWWW00l//zzu/zp////P0000000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_to_u64 : x64Isa.Hints := _decH #[
  "C100701050202010303000200100100010000000I0Ym00d/yB0000000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : x64Isa.Hints := _decH #[
  "M20020104030001020804080408030403000201020802000000000mW00d///V0000000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64s_add : x64Isa.Hints := _decH #[
  "XP2001020406060710100501040203060503050101010404040808130A0403010304080408010203010401",
  "05010305010301040103010231000020010001031601210108A2313022311230004030200XL23000401020",
  "002300040102000aWWWWWW0000aqWWgG0eWWZWWWWWW00Z//zol/s//otd/YP0002000"]
@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_log10_u64 : x64Isa.Hints := _decH #[
  "b317010000010304080001030408000103040800010304080001050D0D0001010302003100030100090409",
  "04030903010000040000030002040301000208071D020D000D0100030D0402040204010201000003000400",
  "06070403030402080903040208090304020809030402080903040503030300040404010206030000030402",
  "080003040208000304020800030402080003050000000304060402300A0100040A000440010001011X0D12",
  "101001X0D30281030103412003003R51YS51X45100eWWWWWmWWWWWWWWWWW00XWWWWWWWbWWWWWeWWWWWWWWW",
  "WW10XaWWWWWWnWWWWWWWaWWWWWaoeWbaWWWW00ltltp////v/y////+n/////d//////p////P00001500"]
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_nlogpown : x64Isa.Hints := _decH #[
  "72502021A355107200100010134E5C9F22D302050404607132080520506201022301115900mWX00eXWG020",
  "/dz+P00014548700"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_from_u64", [i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_get_watermark4 : x64Isa.Hints := _decH #[
  "33A100010010001000J0004000/N0000000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : x64Isa.Hints := _decH #[
  "64A10000404001000000000J00040e00l/N0000000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128, hint_f64s_add,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
