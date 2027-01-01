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

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.r15, Reg64.rax, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r13,
  Reg64.rsi, Reg64.rdx, Reg64.rcx, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r12), (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rdx), (.flag CondCode.c),
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r13), (.gpr Reg64.rdi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.rsi),
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.vec RegMm.mm0), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 4 .w64)]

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
  "0730ZWZikZmYkXcgWuWWWWWWaWWWXj60mWWWWWWWWWYWWWWWWWWWWWWW00mWWeWmmWemqWWnWWWWWWWWWaqWW8",
  "0XWXaYXqWYWYWWWWWWeWWXWWWWW00X+///l++//k+d/+z/+/old+//otd/F0000645620700"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def hint_kissat_bump_score_increment : x64Isa.Hints := _decH #[
  "228191000000010204101000G000+V00001400"]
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
  "bJ241604131A151B04290102110G0E095505042F15042G0G042G14050F4E0E042G192G0G0E09020002152E",
  "045505042015042G0G042G1405004E0E042G192G0G0E0901020E0E04275101042G1C0C0F2G0G010G0E0436",
  "12620H65040435043505054304150505250502B80G0F0E050404430E05040503032E086E08082G0533043C",
  "04050E021E636363630609046306043808042G3G0G080G0E043C0F0206230E04520G2308043104090E6363",
  "6363060904630604XB000000044DAB38650040000450B386DA11401015P150B386DA0500005P150B386DA3",
  "GE8503018P150B386DAV8UETG1F801116P150B386DAV825F602219P150B386DAV8X8FX95UE1G9Y01119P15",
  "0XN5B386DAXREV8XOF1G9g01143DAB38611301014DAB386YC10400004B386DAYC13GE8403017B386DAYK8Y",
  "JEYIGYC110701115DAYC1B386YK8250502218DAYC1B386YK8YT0YU5YJE1G8X01118DAYC1ZC5B386ZGEYK8Z",
  "D01G8b01147B386DAF5HB485017701115F5HB50DA4827E502008B386DAF5HB4850a672FE8a0200BB386DAF",
  "5HB4850a8EaB1a7Fa671GBXe0112250DA11201004b0650aT7DA5E31BC405015b0650aT7DAb7C331B503017",
  "b51b6Bb0650aT7b7CDA0700007b06b51b6B50aT7b7CDA15701008b06bAHb51b6B50aT7b7CDA15801037b6B",
  "b06b7Cb5150aT7DA13701007b51b6Bb0650aT7b7CDA13701027b6Bb51b0650aT7b7CDA0700007b6Bb06b7C",
  "b5150aT7DA25E702207b6Bb06b7Cb5150aT7DA253702237b6Bb51b0650aT7b7CDA1370103350DAe9116301",
  "00450DAe91eAE16401033F550DA0300005B386DA50F51E501007B386DA50fJEF5fM81G7Y0112350DAF5030",
  "0003F550DA11301005F550DAg51g8C16501006F550g51g8Cg9FDA363E60305350DAF51630101450DAF5h3E",
  "1640101020580ZyWZ+lv/duWZWiZWiXmWciZWZyWZ+lv/duWWWyiiyiWXmWWd/mcWZuuXmWriWmqWZWuccWWWX",
  "mucWucWucWiWWWZXmiXmiXmiWWcbg40YWWgWWWWWWWnWaWmWWmXWWXWYWWgWWWWWWWeeeWWWWWYWXeWWWYWXWW",
  "WmXeWWYWWmWWYWWmeWWWYWWYWmYWWWWeWWWaWWaXWaWWWWWW00XWWbWWWWWWWemYWeYWeWmWWmXWWbWWWWWWWa",
  "aaWWWWWXWWqWWWXWWmWWeWqWWXXWeWWXWWeaYWaXWWXWeXWaWaaaWeYWWYWmYWeYemWH0qWWqYmgXeWXWaXWaW",
  "mXgaXWWqWWqYmgXeXWWiaaiaWWmWWWWmoWWeeWmWWaWWWWreeYYWWWWmeYWeYWeYWaWWWXWmaWmaWmaWWWWW00",
  "Zy//m///////klx/lx/l+l/+/y//m///////tpp/////y/+Z///z/+l//d+Z//zz/d//z//lpv/tz/dz/dz/t/",
  "ttp/lx+lx+lx/dxkbg50000645620700"]
  { h with crossData := CrossOracleS02.cd_x64_kissat_sort_bump_queue }
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints :=
  let h := _decH #[
  "ZL421C1F161518131G1011221602062216060D2206313E02041D1401160406220509460606042612120606",
  "0604322D04054605193E090E05093B03092536060604322D04034504030907040509060422160614152606",
  "04160422160405061B2D023E0E04420104181909020E0E0442093E0E04420104Q0000000144AKIO0AC0400",
  "01BEJO0GKQL4AACMGCFI8IMKI0B0000B4AKIO0ACE6G5Q1MGCFI8IM0B0002AEJO0GKQL4AACMGCFIMKI0A000",
  "0AEJO0GKQL4AACMGCFIMKI0A00067MGO0AC4AQLKIXR1070000CEJO0GKQL4AXR1XVNACMGCFIMKI257C0202F",
  "EJO0GKQL4AXR1XVNACMGCFI8IMKIY67Y5516F0111DEJO0GKQL4AXR1XVNACMGCFIMKIY670D0000F4AACMGO0",
  "CFEJGKQLXR1XVNY67I8IMKIYG60FmW0009F4AACMGO0CFZKBEJGKQLXR1XVNY67ZCEIMKI235FaW0221G4AACM",
  "GO0CFZKBEJGKQLXR1XVNY67ZCEIMKIZO50GXaW000944AKIO0AC04000144AKIO0AC0400006MGO0AC4AQLKI1",
  "6601017MGO0AC4AQ3QLKI07000244AKIO0AC040001000000114A01000064AK7KIO0ACbJB116010174AK7KI",
  "O0ACbJBbO107000454AKIO0ACbJB05000164AK7KIO0ACbJB116010164AK7KIO0ACbJB06000374AK7KIO0AC",
  "bJBcK107000I02041L2379423211A33635A36330B31C062B02C1212123632435A3368430B31C042B02C1N4",
  "30B31C642B02C1042B02C1F234322295422122228602212d122371eD51XyZWXyWWWXWW+XmcaYXmYXmXYXmW",
  "WWXsWcdWkWhWXumxWZZmWmiXmXnWWWZtcYXmYXngrgJ0eWWWaaXXXWWaWWWWWWWWYWmWWWWeemnWWammeWWWee",
  "YWWYeeaYaXWWaWWWWWWWWWWmWaWWW00aYWmYYWmmmmYXWeXeWWYXWeWeWYaaeemWYeeaWYWaaXWWXaaYXYWmXY",
  "WWfXeWWmYWeYWWWW40aXWWaWWWWWWYWmWWmWWWWmWWWWWWWWYWWXWcWeZWuWXWWWmWWaWmWWWWWXpWWWWWWWWW",
  "W00lpx+/xx++++/vz/lzl+lxz/l/l/xttdkl/xllt/x/pty//zttxzx+/zxt/jzl/k/x/lx////N0008645620",
  "700"]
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
