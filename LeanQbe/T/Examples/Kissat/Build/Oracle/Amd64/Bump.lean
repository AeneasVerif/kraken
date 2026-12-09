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
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.vec RegMm.mm0), (.slot 5 .w64), (.slot 4 .w64),
  (.slot 3 .w64), (.slot 1 .w64), (.slot 0 .w64), (.slot 2 .w64)]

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
  "bP241604131A151B04290C021C0G0809025E0E042F15042E0E042E14050F4E0E042819280G080902020002",
  "152E0400025E0E042F15042E0E042E14050F4E0E042819280G0809000200020E0E04275101042G1C0C0F2G",
  "0G010G0E043612620H65040435043505054304150505250502B80G0F0E050404430E05040503032E086E08",
  "082G0533043C04050E021E636363630609046306043808042G3G0G080G0E043C0F0206230E04520G230804",
  "3104090E63636363060904630604X9000000044DAB38650040000450DAB3861C401015PC50B386DA3G8150",
  "3028PC50B386DAX01V8UG1F801116PC50B386DAX0125F602219PC50B386DAX01X9FXA5V81E9Y01119PC50X",
  "O5B386DAXSEX01XPF189g01153DAB38610301014B386DAYE03G81403027B386DAYO1YN8YMGYE01F701115D",
  "AYE0B386YO125F502218DAYE0B386YO1Z1FZ25YN81E8X01118DAYE0ZG5B386ZKEYO1ZHF188b01157B386DA",
  "F5HB485017701115F5HB50DA4827E502008B386DAF5HB4850aC72FE8a0200BB386DAF5HB4850aEEaH1aDFa",
  "C71GBXe0112250DA11201004b6650b37DA5E31BC405015b6650b37DAbDC331B503017bB1bCBb6650b37bDC",
  "DA0700007b66bB1bCB50b37bDCDA15701008b66bGHbB1bCB50b37bDCDA15801037bCBb66bDCbB150b37DA1",
  "3701007bB1bCBb6650b37bDCDA13701027bCBbB1b6650b37bDCDA0700007bCBb66bDCbB150b37DA25E7022",
  "07bCBb66bDCbB150b37DA253702237bCBbB1b6650b37bDCDA1370103350DAeF11630100450DAeF1eGE1640",
  "1033F550DA0300005B386DA50F51E501007B386DA50fPEF5fS81G7Y0112350DAF50300003F550DA1130100",
  "5F550DAgB1gEC16501006F550gB1gECgFFDA363E60305350DAF51630101450DAF5h9E1640101020580lmWl",
  "v/dy/WWiXmiXmcWWvmiWlmWlv/dy/WWWZnnpnmWcWWW/+WuWlZWcWYrmYYmWiZWuuWWWWuiZWiZWiZWWiWWWWu",
  "iZWiZWiZWWWcbg40eWXeWWWWWWYaWmYWWYWaWWaWeWXeWWWWWWXXXWWWWWWeWbWWWWeWaWWYWbWWWeWYWWWeWY",
  "XXWWaXWWXWeXWaeWWemWaXWWXWeXWamWWWW00aWWqWWWWWWXYWeXWeXWYWWYWaWWqWWWWWWWmmmWWWWWaWYmWW",
  "WaWYWWXWYmWWaaXWWWaWXWmnWYWmWWmaWmYaWaafWYWmWWmaWmYeYemWH0YmWYmgXebWWaWmaWmYWbemaWYmWY",
  "mgXebWaWXmmnmmWYWWWWYYeWXXWYWWWmWWWYrXWeeWWWWeaXWaXWaXWWaWWWWeaXWaXWaXWWWWWW00lp/+Z///",
  "///zv/lz/lz/v//x/p/+Z//////++kl/////p/ul///t/v//y/ul//tty///t/z+ki/x+/p+/p+/vt/tti/x+/",
  "p+/p+/xdxkbg50000645620700"]
  { h with crossData := CrossOracleS02.cd_x64_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints :=
  let h := _decH #[
  "a0421C171615131811101G221602062216060D22063B3E02041D1408160406220509460606042612120606",
  "0604322D04054605193E090E05093B03092536060604322D0403450403090G040509060422160614152606",
  "0404160422160405061B2D023E0E0401044201040104181909020E0E04094209093E0E0401044201040104",
  "M0000000144AKIO0AC040001AEJO0GKQL4AACM1C7IMKI0A0000A4AKIO0ACEJGKQLM1C7IM0A0002AEJO0GKQ",
  "L4AACM1C7IMKI0A0000AEJO0GKQL4AACM1C7IMKI0A000674AQLM1O0ACKIXR8070000CEJO0GKQL4AXR8XVNA",
  "CM1C7IMKI25GC0202EEJO0GKQL4AXR8XVNACM1C7IMKIY6GY5516E0111DEJO0GKQL4AXR8XVNACM1C7IMKIY6",
  "G0D0000F4AACM1O0C7EJGKQLXR8XVNY6GIFIMKIYG60FmW0009F4AACM1O0C7ZKBEJGKQLXR8XVNY6GZCEIMKI",
  "235FaW0221G4AACM1O0C7ZKBEJGKQLXR8XVNY6GZCEIMKIZO50GXaW000944AKIO0AC04000144AKIO0AC0400",
  "0074AQ3QLM1O0ACKI167010444AKIO0AC040001000000114A01000064AbKBK7KIO0AC11601075bKB4AKIO0",
  "AC0500016bKB4AK7KIO0AC116010702041L23514831A30933B343Y123232229372284dE22351eF51lWXmWd",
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
