module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS03

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.r15, Reg64.rax, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r13,
  Reg64.rsi, Reg64.rdx, Reg64.r8, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r12), (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rdx), (.flag CondCode.c),
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r13), (.gpr Reg64.rdi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.rsi),
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.vec RegMm.mm0), (.slot 0 .w64), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_rescale_scores_impl : x64Isa.Hints := _decH #[
  "H2011024304050604270405121819481A0440000000034B8160153010034B81602563020254BL7OC81601A",
  "5010202001M20230iWWWeWu50mWWWWXWW00eWYWeWmWG0aWWWWWe00/d/x/j+h+V0000645620700"]
@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_rescale_scores : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_variable : x64Isa.Hints := _decH #[
  "YA2B291A231609080305060D0906090808080303030E0E1602030606030E030E09060503060E0609060309",
  "0603050703070907520A091F100625051309043211021G0G330309390542152950000000146B5B4CBA1742",
  "10324CY1702000564CY17YA06B5BY8F156G11094CY17YA06B5BY8FYB6YP1Y5A159G11304008021XV207312",
  "0730ZWZikZmYkXcgWuWWWWWWaWWWXj60XWWWmWWWWWWWWWYWWWWWWWWWWWWW00mWWeWmmWemqWWnWWWWWWWWWa",
  "qWW80XmXcYXqWYWYWWWWWWeWWZWWWWW00X+///l++//k+d/+z/+/old+//otd/F0000645620700"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_score_increment : x64Isa.Hints := _decH #[
  "2281910000000102041010X00G000+V00001400"]
@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_reassign_queue_stamps : x64Isa.Hints := _decH #[
  "G2E1F1G16043536060403041526042606300000000348AG6E1530110448AG6E8F3563403100pXeWYuYL0eW",
  "nWWW00aWemWe00XWWWWWW00d/t/Y//lV0000000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : x64Isa.Hints :=
  let h := _decH #[
  "XM360E092D15131110322D2G0G041G0G042G0G3G0G3A1G0A092G1G092A1G0G09460906160G0F0A16043536",
  "0604030415160426064D2606800000002848I18EK05EG376E508G004A48I18EK05EG376E5XHAXJG0AuG001",
  "848I18EK05EG376E508G001448I18EK0040001448I18EK0040001648I18EK0YEAYCG1560110748I18EK0YE",
  "AYCGYDF3563703101Z96aqkfmmWYuYWmfcWmiYcWsfncWmuuzgp10XWWaWnWWWWYWWWWWWWWWWWWeWYYWWW00m",
  "WYWemWeWXWWmWXWWmWWWWaaXXWWa80YWmWWWWWWWWYWWaWYWWWmYWWWWaWW00d/+//x/Y//l/z/+//z/+/////",
  "mtzz//pF0000345600"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_move_to_front }
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : x64Isa.Hints := _decH #[
  "P530F09560604201604230304231406004F0F04231923030F0960000000044A685E8G33F54030174A685EE",
  "5DFC38G107011154A685E8GE52605022184A685E8GE5N0O6DF138X01118X664A685E8GXAFE5X70138b0111",
  "040410190XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J000024500"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : x64Isa.Hints :=
  let h := _decH #[
  "bI24160415131G1C04290C021C0F0A09025G0G042018042G0G042G1408004A0A042G192G0F0A0902020E02",
  "1E2G0408025G0G04201E042G0G042G140E004A0A042G192G0F0A09080208020F0F042B510104201C0C0F20",
  "0001000A043512620H660404360438080846041G0G0G2G0G024G0806040608082G0F680F0F2A0G36043104",
  "0G080218656565650609046506043808042F3F0F080F0A043C000206250804520A250F0431040908656565",
  "65060904650604X8000000044D3B5865E04000045ED3B5861C401015PC5EB586D33FA1503028PC5EB586D3",
  "X01VAUF10801116PC5EB586D3X01280602219PC5EB586D3X01X90XA8VA1G9Y01119PC5EXO8B586D3XSAX01",
  "XP01G9g01153D3B58618301014B586D3YE83FA1403027B586D3YO1YNAYMFYE810701115D3YE8B586YO12E0",
  "502218D3YE8B586YO1Z10Z2EYNA1G8X01118D3YE8ZGEB586ZKAYO1ZH01G8b01157B586D3FGHI485E1B7011",
  "15FGHI5ED3482BA502008B586D3FGHI485EaCB2FA8a0200BB586D3FGHI485EaEAaH1aDFaCB10BXe011225E",
  "D310201004b655Eb3BD35860C1405015b655Eb3BD3bD1360C503017bB0bCCb655Eb3BbD1D30700007b65bB",
  "0bCC5Eb3BbD1D316701008b65bGHbB0bCC5Eb3BbD1D316801037bCCb65bD1bB05Eb3BD316701007bB0bCCb",
  "655Eb3BbD1D316701027bCCbB0b655Eb3BbD1D30700007bCCb65bD1bB05Eb3BD3268702217bCCbB0b655Eb",
  "3BbD1D3167010335ED3dT0163010045ED3dT0dU816401033FG5ED30300005B586D35EFG1A501007B586D35",
  "Ef7AFGfA81F7Y011235ED3FG0300003FG5ED311301005FG5ED3fP1fSC16501006FG5EfP1fSCfT0D3365860",
  "30535ED3FG163010145ED3FGgN81640101bL23020lmWlv/dy/WWiXmiXmcWWvmiWlmWlv/dy/WWWZnnpnmWcW",
  "uWlZWcWYrmYYmWiZWuuWWWWuiZWiZWiZWWiWWWWuiZWiZWiZWWWcbg40eWXeWWWWWWYaWmYWWYWaWWaWeWXeWW",
  "WWWWXXXWWWWWWeWeWaWWYWbWWWeWYWWWeWYXXWWaXWWXWeXWaeWWemWaXWWXWeXWamWWWW00aWWqWWWWWWXYWe",
  "XWeXWYWWYWaWWqWWWWWWWmmmWWWWWaWaWYWWXWYmWWaaXWWWaWXWmnWYWmWWmaWmYaWaafWYWmWWmaWmYeYemW",
  "H0YmWYmgXebWWaWmaWmYWbemaWYmWYmgXebWaWXmmnmmWYYeWXXWYWWWmWWWYrXWeeWWWWeaXWaXWaXWWaWWWW",
  "eaXWaXWaXWWWWWW00lp/+Z//////zv/lz/lz/v//x/p/+Z//////++kl/////p/t/v//y/ul//tty///t/z+ki",
  "/x+/p+/p+/vt/tti/x+/p+/p+/xdxkbg5000154562000"]
  { h with crossData := CrossOracleS02.cd_x64_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints :=
  let h := _decH #[
  "a0421C171615131811101G221602062216060D22063B3E02041D1408160406220509460606042612120606",
  "0604322D04054605193E090E05093B03092536060604322D0403450403090G040509060422160614152606",
  "0404160422160405061B2D023E0E0401044201040104181909020E0E04094209093E0E0401044201040104",
  "M0000000144AKJO0AC040001AEKO0GLQM4AACM1C7IIKJ0A0000A4AKJO0ACEKGLQMM1C7II0A0002AEKO0GLQ",
  "M4AACM1C7IIKJ0A0000AEKO0GLQM4AACM1C7IIKJ0A000674AQMM1O0ACKJXR8070000CEKO0GLQM4AXR8XVNA",
  "CM1C7IIKJ25GC0202EEKO0GLQM4AXR8XVNACM1C7IIKJY6GY5516E0111DEKO0GLQM4AXR8XVNACM1C7IIKJY6",
  "G0D0000F4AACM1O0C7EKGLQMXR8XVNY6GIFIIKJYG60FmW0009F4AACM1O0C7ZKBEKGLQMXR8XVNY6GZCEIIKJ",
  "235FaW0221G4AACM1O0C7ZKBEKGLQMXR8XVNY6GZCEIIKJZO50GXaW000944AKJO0AC04000144AKJO0AC0400",
  "0074AQ3QMM1O0ACKJ167010444AKJO0AC040001000000114A01000064AbKBK7KJO0AC11601075bKB4AKJO0",
  "AC0500016bKB4AK7KJO0AC116010702041L23514831A30933B343Y123232229372284dE22351eF51lWXmWd",
  "mWWWWmWXyWcWumecWmXmXYXmWWWXsWcdWkWhWXumxWZZmWmiXmXnWWWZtcYXmYXngrgJ0meWaWWWWWWmmmYXWW",
  "mWWWWWmeYWWWWaeemnWWammeWWWeeYWWYeeaYaXWWaWWWWWWWWaWmaaWWW00eamYeXXeXeeeeXWoWfWbWWWeaX",
  "eWeWYaaeemWYeeaWYWaaXWWXaaYXYWmXYWWfXeWWmYWeYWWWW40XWWmWWmWWWWWWWaWYWWYWWWWWmWWWWWWWWY",
  "WWXWdWeZWuWXWWWmWWaWmWWWWWXpWWWWWWWWWW00/do/vlzzlzlllly+h/b/r/v/ltzl/l/xttdkl/xllt/x/p",
  "ty//zttxzx+/zxt/jzl/k/x/lx////N0006645620700"]
  { h with crossData := CrossOracleS03.cd_x64_kissat_bump_analyzed }
@[expose] def ext_kissat_bump_analyzed : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("kissat_bump_variable", [i64, i32], []), 208),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144),
   (("kissat_sort_bump_queue", [i64, i64], []), 56),
   (("kissat_move_to_front", [i64, i32], []), 24)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_rescale_scores_impl,
    hint_kissat_rescale_scores, hint_kissat_bump_variable, hint_kissat_bump_score_increment,
    hint_kissat_reassign_queue_stamps, hint_kissat_move_to_front, hint_kissat_bump_queue_sift,
    hint_kissat_sort_bump_queue, hint_kissat_bump_analyzed]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump
