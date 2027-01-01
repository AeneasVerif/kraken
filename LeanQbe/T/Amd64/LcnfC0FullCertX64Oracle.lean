module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64
open Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rdx, Reg64.rsi,
  Reg64.rcx, Reg64.rax, Reg64.r8, Reg64.r13, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nc), (.gpr Reg64.rsi), (.flag CondCode.c), (.gpr Reg64.rcx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.rdi),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r12), (.gpr Reg64.r9), (.gpr Reg64.r8),
  (.gpr Reg64.r15), (.gpr Reg64.rbp), (.vec RegMm.mm0), (.flag CondCode.ge), (.vec RegMm.mm1),
  (.gpr Reg64.r13), (.flag CondCode.o), (.slot 0 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.slot 4 .w64), (.slot 12 .w64), (.slot 5 .w64), (.slot 14 .w64), (.slot 15 .w64),
  (.slot 11 .w64), (.slot 9 .w64), (.slot 8 .w64), (.slot 10 .w64), (.slot 7 .w64),
  (.slot 13 .w64), (.slot 3 .w64), (.slot 6 .w64), (.flag CondCode.l), (.flag CondCode.le),
  (.flag CondCode.g)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_lcnf_alloc : x64Isa.Hints := _decH #[
  "X02001010203021304252604253704561302030203360416130203020317B3032260016001022488116201",
  "012488102000024881236202002488113201043Q648810300000XnkyymWbZmWbdaYZXXmm00aWWWWWWWWWWW",
  "WWWWeWaW00YWWWWWameWamWWeaaYYaH0YWXWYWWWWWWWWW40lvt////o/l/o///lttxxsD0000000"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : x64Isa.Hints := _decH #[
  "X4340306050505050306160600060616000606030316000606061600060624020003022356300000001248",
  "51162010B1480100000Xxm+auWaWmXWXWYWW1000YbeYWaWaWmYr20eWWWWeXmWmYWWW00d/////xnlx/t/t+l",
  "uXR0000000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : x64Isa.Hints := _decH #[
  "X164191A05172B010605050101020111110101280446150C0D0500020C052E13021460000000234FC9EA1E",
  "301005H74FC9EAKB2185020244FC9EAKB1E4010064FC9EAX58KBX312E36020174FC9EAX58KBX31X831E701",
  "01020010ZWWWYuWfWWcWqN0eeWWfWeWWWWWWWW00aaWeaqaWmWWgWYX00XWWWWeWWWWYWW00ltp/loZt+//tZ/",
  "xzV000052345000"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : x64Isa.Hints := _decH #[
  "X134061506491B05112C0D0605050D0D020D1D1D0D0D2C0446150114012523170214600000003348G9IB13",
  "301005L148G9IBOC2D650202348G9IB1330100548G9IBX9CX7D23750201648G9IBX9CX7DXC713601000uua",
  "bmWoWWiXhmH0XYWWWmmWWWWWWWWW00nWYWeeXWWWqWaWX20eWWWmWWWWaWWW00Z+y/x/llz//kd/t/zR000022",
  "300"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : x64Isa.Hints := _decH #[
  "XB4B030B0B000A000E0E1E0E271A03240001474747470300024703020C0D05143315080104020807020002",
  "0C724H64F59BB04000044F59BBH6134010254F59BBH6U113501031H60100014H659XTCXUD040000559H6XT",
  "CXUDBB1750101659H6XTCXUDBBY2706000506046027001B231892281YT2309022900bmmWdWW+ldpmXncWW1",
  "0YemammWWaWYmWWWWXaWWWW00XaeYeeXaYWXeWWWWWoWWWf00mWWWWWYXWmWWYWfW00X/ytdvdlztv/yd////+",
  "h///bV000252345000"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : x64Isa.Hints := _decH #["1260001000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : x64Isa.Hints := _decH #["1260001000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : x64Isa.Hints := _decH #[
  "N25090001010206130313030410030007042G730002430240016001021D60100002D67913201034D679O7S",
  "G13401030202772309022800kWYruqWWmaW00aWbWWWXYaaWW00YWYmWWWnYYWW40cWWWuWWmWemG0dv/ul//+",
  "ixx/vL00011200"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : x64Isa.Hints := _decH #[
  "B350306070H050307070703100000000010Xe40q20bWW00Z/+dR0000000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : x64Isa.Hints := _decH #["3362502000D000YG000XwV0000000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : x64Isa.Hints := _decH #[
  "724063404113404200160010214816101000ZmZG0XWWW20qWq10mWG0X+t+tT0000000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : x64Isa.Hints := _decH #[
  "Q3406000600020D060C0003060000030003044G1I160002430602400000001367485116301053674851030",
  "0024674851N316401000kWYhmWWWWWW00eWbWWWWWmmfY20aWYmWXWoeean10eaWWW00Zp/ul/z+hZdojT0000",
  "000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : x64Isa.Hints := _decH #[
  "C2400060003042G6600023602400000001000000025148162010345148A3EG16401000uWgsbWW00eWqWWWe",
  "n20aWgWWWaeH0eWWYWWa00dp/X///pcT0000000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : x64Isa.Hints := _decH #[
  "745050602060A182001A0010135B794A0300030403704102029C2049000eG0aA0XW00l/tB0000323400"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : x64Isa.Hints := _decH #[
  "E55050605020B0B0B02060B1408282001B0010146A895E4B0400030604605703102029L20390uWWWW00aXW",
  "G0eYWqA0miW00X//lx+tB00004234500"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : x64Isa.Hints := _decH #[
  "62416060805061001600100090002000ZlR0000000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : x64Isa.Hints := _decH #[
  "62416060805061001600100090002000ZlR0000000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : x64Isa.Hints := _decH #[
  "63416060808051001600102723090229009040XW2000Xz/R0001000"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : x64Isa.Hints := _decH #[
  "G340606140617070807060805060303061001600102C4319306022600f1040aWW20XWeW00Z/d/xR0002000"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : x64Isa.Hints := _decH #[
  "B340643020204174302020450016001000000000000000000000032485116201000ZuWdG0eWWWW20beWgm1",
  "000l/ql/e/T0000000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : x64Isa.Hints := _decH #[
  "262021001600102060580460310202900000K000X+700004234500"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : x64Isa.Hints := _decH #[
  "X2520B090B04431C03024C130C024C130C024C130C01160222222C12231C0126023609606677E485A8DB92",
  "16602007B9CB8D67485A7E2167020228DB911201006485A8DB9677E216602018485A8DB9XP6XO1677E1C80",
  "1019677E485A8DB9XP6XUCXO11390101040580470ZWiiZWWYhqtfkou00aWXWeXWWWWWWWW00YWWmaemWWWWW",
  "WWG0XWaaXWWWWmXWYWW00Z/v/+/tkkWWWWWl+P00004234500"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : x64Isa.Hints := _decH #[
  "D3421160603004D0D031602360130016001012675113201003675148236302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T0000000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : x64Isa.Hints := _decH #[
  "V55020B0B044C110C024C130C024C130C024C130C0316022251021C1103160250016001015677A488D5923",
  "65020068D59CB67487A236602025677A488D59236502018677A488D59XQ6XT1XP31C80101040480270nXmW",
  "atfkozbm00eWeWYWWWWWWWW00aWaWnWWWWWWWX10XWYWaWW00lp/t+yyWWWWW/zH0000323400"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : x64Isa.Hints := _decH #[
  "A35060603005D0D03160220016001013675148236302000pW00eWW00aWX1000lp/zT0000000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : x64Isa.Hints := _decH #[
  "i75505050506131118090D0A0D0E0A020D0F0E020D0J0F020J02190D0C0A021D0A0E0K0E020D0C0F0K0F02",
  "0D0A0J0K0J020A0K0A02190D0C0E021D0E0F0K0F020D0C0J0K0J020D090A0K0D02090K090217060C0F0216",
  "030J0K060216010D0K06021603090K0602130K030225050503280C0441010D07024707010D0247070D0102",
  "4701070D02170206022241010D0702170206021606004C090903030303080A0441010D070211070K370701",
  "0D02170D0K37070D010217010K3707010D02170D0K0102070206022241010D070211070K0D020702060226",
  "02080606630F0J03071D03031C0109010D010C0F020J0A0602160603220F0J0708020A034C0C090D024D0D",
  "0C09024D0D090C024D0C0D09021D020600024C0C090D021D0206021606000J2C190C43030103021D030K33",
  "030D010213010K3303010D02130D0K33030D010213010K0D020D020600024D0D0103021D030K0102030206",
  "022E020J11044D0D0C030213020602160601000J231A0306060C0D06020C024909010C091D0C0D01020C02",
  "06022E020JR001600100000000268B4E515L786706000268B515L784E6706000365L8Ba78a7Ma434E27660",
  "2006a7Ma8C8Ba434E5L276602024a7M8B4E5L174010065L8Ba78a7Ma434E2766020248B585L4E0400005a7",
  "M8B4E5Lc6N2JF50201Bc8Ja7M8B4E5Lc6Nc9FcJ8cI3cCCcE9276B0200CcJ8cKAcI3cCCcE9c8Ja7M8B4E5Lc",
  "6Nc9F276C02027c8Ja7M8B4E5Lc6Nc9F1770100Bc8Ja7M8B4E5Lc6Nc9FcJ8cI3cCCcE9276B020348Bf785L",
  "4E369A4030278BgFJgH8gK3gG7gEFgJA2D6702016gH8gJAgG78BgEFgFJ1D6010078BgFJgH8gK3gG7gEFgJA",
  "2D67020278BgEFgFJgH8iFLgG7gJA1E70101A8BgEFgFJgH8iJEiFLiNCiM9gG7gJA26DA02018gH8gJAgG78B",
  "gEFgFJiJEiFL1380100A8BgEFgFJgH8iJEiFLiNCiM9gG7gJA263A02035gG78BgEFgFJgH8135010068BgFJg",
  "H8l91gG7gEF236602028lS1lSMgG78BgEFgFJgH8lRL1E801019lS1lSMgG78BgEFgFJgH8m0ElRL1C90100Bl",
  "S1lSMgG78BgEFgFJgH8m0ElRLm43m3A26CB020I0603A05101842307O1G1G1X62311XO2210523299229191X",
  "H1C2292ZH2309D1XG1C2290X24317309U2290YPI3131313430123020103020103020102330123020103020",
  "103020102330123020123020123020122Q3737373G3X23012253012253012253012211D3012211M3P3I373",
  "7373F3Q3012253012253012253012211C3012211N3O3A3mWeuWYWWWaiWWeWaiWWeyeyeyeumWWYcWXZqknwc",
  "WWaWWWYaceWeWaiWWakakakaiWWiWWaiWXZqknwcWuWWnXXXYWWemWYaWXgW00eYWWWWWWWaWWWaXWWWWWWWWW",
  "WWWWWWYWWWWWWWWWWWWWXWWWWWWaXWWWXWWWWWWWWWWWWWaWWXWWWWWWWWWamWWWWWWWWWWWWWWWf00aXWWWWW",
  "WmYWWeYWmWWfWWWWWWWWWWaXWWamWWWWWWYWWWmWWWWWYWmWWemWWWWWWWWeWWeYWWemWWWWWWaWoeWWWWWWWW",
  "WWWWWWWaL0XWWWWWWWWWWWWaWaWaWWWWmWWWWWmYWeWWWWWWWemYYWWWWWWWWYWYWYWWWzWXWWWWWWmYWeWWWW",
  "WWWWWWWWWWWWWWWWW00Z/py///d/+/vZ/lv+eX/imWWWWWWZ//tyn/seWWWWX/wZ/+k/////v+eX/keWWWWWWX",
  "/l//lvZ/keWWWWX/t+hlmWWWkWWZmWWyZ//sL0003623450B00"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : x64Isa.Hints := _decH #[
  "J620102030B010E04222312271D0C0303032602400160010085F689AF1EBGE7J89168010195F689AF1J6EB",
  "GE7J891390101A7J895F689AF1J6EBGEO317A01010C04C02A0B80070910160cWiZWW00YWWXWeW00XWWWmaa",
  "00YWaXWW00Xy//+/tqH0000623450B00"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : x64Isa.Hints := _decH #[
  "L5505070301010603004C1D03030602192918080929300160010238E596F133010078E596FB7E17B4A2367",
  "02010A05A0380060270410ZWZWWsWW00YWWWW00XWWaW90XYXWXWWa00d///y//t/D000052345000"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : x64Isa.Hints := _decH #[
  "J500105080D0D005C0C17070C0C023A36061A0A300160010258BA1794M6A05000078BA1794M6AC8ED23670",
  "2040603A02804642311S2211623070kyWayW00mWWW00eWWe90mciWmWY00X////d//lD0002323400"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : x64Isa.Hints := _decH #[
  "iV6505020505060307060A210E0505431103061B0216000003042G66000236020002060300060000060003",
  "4G1I16000243060204050136030601011006060B0B0B0306060F03060B0B0306060F03060B060603032306",
  "06020603040005050F4J1306060B02130603004B180303060200020603000600000600034G1I1600024306",
  "0200020603000600000600034G1I16000243060246080A070B1F06043633000F070F0207020E0J03020F07",
  "030E0F0J08031E0F070205020300030F06070J020E050E020E170753030F0E0233030J0F0233030B0J0233",
  "030103020B021101021E0E021E0E021E0E020E0203002243030E0A0F13030A0E020A0206021208030E030E",
  "074F0J0F0E0A0407031407150J0023030303170703005A0A2F0F0A0A0223030002000300000300034G1I16",
  "0002470602040002070C00030700000300036G1I16000213470202030003003G6600023602050A37072B2F",
  "0F0433031F0603060207020J0306020F070F060J030J0714072A2B0F070F0206020E0303020B060B030E07",
  "0E061406060600074353535316000243160212030003003G6600023602XQ0000000378D799C6748515O070",
  "00295O48NE8D799C67JPM10900025489C798DJP175010068D79JP9C674826B602014489C79X67040000548",
  "9C79X678D16501037489C79X678DXA3XEG167010300000013799C4816301043799C480300024799C48Y731",
  "64010385O48NE8D799C67JP118010295O48NE8D79Z519C67JP169010195O48NE8D79Z519C67JP1Q901048Z",
  "51a0Q8D9C79NEJP5O1J80101A79JP8D5O9CaBFNE67Z51a0Q1JA0100C79JP8D5A5O9CaBFNE6748Z51a0Q26B",
  "C0201BaNJ79JP8D5O9CaBFNE67Z51a0Q236B0202979JP8D5O9C67Z51a0QNE090000A679C795O8D48JPZ51a",
  "0QNE16A0104A679C795O8D48JPZ51a0QNE0A0002C679C795B5O8D48bH3JPZ51a0QNE16C0103979JP8D5O9C",
  "67Z51a0QNE1690104979JP8D5O9C67Z51a0QNE090002A79JP8D5O9C67cE3Z51a0QNE16A0103Ad9Bd9L8Dd6",
  "8799Cd7R5Od8SNE11A0100G799CJPdBTd5Ud9Bd9LZ51a0Q8Dd8SNVdCX0d6X1d7R5O37X2AG0301L799CJPdB",
  "TdEX3dFX2dH6dHX4d5Ud9Bd9LZ5Ma0QdGN8Dd8SNVdCX0d6X1d7R5O18L0101O799CJPdBTdEX3dFX2dHX4d5J",
  "d5Ud9Bd9LZ51a0QdGN8Dd8SNVdCX0d6X1d7R5OeAEe78e830O0004M9CJPeV7dBTeT8dEX379dFX2dHX4d5Ud9",
  "Bd9LZ5Ma0QdGN8Dd8SNVdCX0d6X1d7R5O2EAM0200L79eV7eT89CJPdBTdEX3dFX2dHX4d5Ud9LZ5Ma0QdGN8D",
  "d8SNVdCX0d6X1d7R5O3AE6L0302M9CJPdFX2dHX4d5Ud9Bd9LZ5Ma0QdGN8Dd8S79NVdCX0d6X1d7R5OeV7dBT",
  "eT8dEX31AM0100M9CJPeV7dBTeT8dEX379dFX2dHX4d5Ud9Bd9LZ5Ma0QdGN8Dd8SNVdCX0d6X1d7R5O2A6M02",
  "02JdFX2dHX4799CJPdBTdCX08Dd5UZ5Md9Bd9La0QdGNd6X1d7R5Od8SNV13J0101KhG8dFX2dHX4d5Ud9Bd9L",
  "Z5Ma0QdGN8D9Cd8S79NVdCX0d6X1d7R5OJPdBT473AEK04037d68d7R8D5Oi51d9Bd9L070001Ad68d7R8D5Oi",
  "51d9Bd9L9C79NE0A0000Bd9Bd9L8Dd689C79NEi7Jd7R5Oi51237B02039d9Bd9L8Dd68799Cd7R5Oi5116901",
  "049d9Bd9L8Dd68799Cd7R5Oi51090002Ad9Bd9L8Dd68799CjE3d7R5Oi5116A01035d7R8Dd685Oi51050000",
  "7d7R8Dd685Oi51d9Bd9L16701057d7R8Dd685Oi51d9Bd9L0700028d7R8Dd685Oi51d9Bd9LkD31680103000",
  "00003515O8D16301035575O8Dl63lBG16501047lRA48NE9C8DZ51a0Q27970200Bm3BlRA48NE9C8Dm29Z51m",
  "17a0Qm7F13B010269C8DZ51a0Ba0Q482696020129C79162010069C79515O8D48166010179C79515O8D48o3",
  "7167010300000002799C16201034799CpB3pGG164010X30202862347H23C4aS235902235XM2284G2294YK2",
  "284523991A3A93B03033F63E414385371663693243360221512253E22B94231722317623179231702317XH",
  "2230XE42172580229212271XL229FZ422742229EXE2294H22B542309M2285M2359123591235912347Fb532",
  "3232383bE3G3G3H3535353V3e73R3cWYrniWWWpmWpwlfzdWWWaWWXmWmWWWyZXuWcWYrniWWWlWWo/WWWWWWW",
  "kWYhmWWWWZWXpmXWiWWWWWWWWaiWWenYZnuyiWWWWWWeWWWyWmkWkWYhmWWWWWZmWoyWWWWWWbmWWYuWWWWWWW",
  "WXuWWkWYhmWWWWWXmWrigWWWasWZWWW00YWbWWWXYaeWXeWWWWWWYWXWWWWWWWWWWXWWWYWbWWWWWWaWXeWWWW",
  "WWWWeWbWWWWWWWWaWWWWWWWaYWYWnWWWXWWWWWWWWWWWWWWmWWWWWWWWeWbWWWWWWWYWWeWWWWWWWmWWWeWWYW",
  "WWWWWWWWeeWbWWWWWWfamXeWWWnaYWWfWWXa00XWYmWWWnYaWWqWWWWWWXWWmWWWWYWWWWWmWXXWYmWWWnYYWW",
  "qWWWfaaaoaWYmWWaoaoWYWWXWWXaYXWWWemWWemWWWWWWWWWWWaYgWWWYWaWWaWYmWWaoaanWWqWWXanXaeWXW",
  "aWWreWWWWWeWXaaWYmWWaoaameWqWWWeoXWWamWWoL0YWWWmaWmWWWWWeXWaWWWWWWYWWWWWeWiWWuWYWWWmaW",
  "mWbWWWjWaYWWWWWWWWWYXWWWWamWaWWWWWWWWWWWWWWWWWWmeaWaWWWWWWWaWaWWcWWWWWWYXWWWWWWWWWmeWW",
  "WeWWWaWWWWnaogWauWWWWWWWYXWWWWmWWaWWWWWWWWWWW00dy/ul//+axp/+Z//////z/+/ydl/x/mz/+//zy/",
  "ul//+axul+Z///bnpohp/ul//ovsh/v//z//ztxy///kl//keWWkWWWZ//Y/pxZ/ukx/t//p/ul//ovpoy/+Z/",
  "/ysiytd/z/p/+qY/t///l/ztp/ul//ovpo/d+Z///cxy//s//+w5000G623450B00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_pow : x64Isa.Hints := _decH #[
  "Q350505150B101317050203020A0A0J0J0F0F145406022B0416024001600100000000864NIMSFOALLQJ3BE",
  "96030184NIMSFOALLX29QJX0B1E80106040360279232132212G4308316D2059C20290aWWWXeY00XWWWWWWW",
  "WW00mmaeaWaqYaL0eWYWWgmWWW00X//+k/plt/stxs50003623450B00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : x64Isa.Hints := _decH #[
  "aM5000050505050209011F0F0J0J09093X50A0E010B041593060501033D0D0305060536061D0D160606051",
  "623066002070108070801040501090B0C070360020701080708010405010D010F0706550F080J0E010B0D0",
  "C0442231229130D0B020D020309010209020B07260204622B1223130D09020D02030B01020B02090726029",
  "415590506061403070201030604032207060307030403K00160010254X16A865E7905000414X1271102001",
  "4X15AQX4ML1050014X16AEQX4ML106027X5EX7X4X9LX8MX6Q4X1X4A236702047X5EX7X4X9LX8MX6Q4X1X4A",
  "5DB9C6705007X5EX7X4X9LX8MX6Q4X1X4A6369CDF706007X5EX7X4X9LX8MX6Q4X1X4A663DF9C7060814X16",
  "AE63M710601Ca0Fa18X8MX9LX6QX7X44X1X4Aa6Oa7Ca2Ja3E0C0000Ea0Fa18X8MX9LX6QX7X44X1X4Aa5X3a",
  "4Na2Ja3Ea6Oa7C46B17E0401Ia0Fa18X8MX9LX6QX7X44X1X4Aa5X3a4Na2Ja3Ea6Oa7Ca96aC7aB1aAB13I01",
  "01Ja0Fa18X8MX9LX6QX7X44X1X4Aa5X3a4Na2Ja3Ea6Oa7Ca96aC7aB1aABaH319J0102Ca0Fa18X8MX9LX6QX",
  "7X44X1X4Aa6Oa7Ca2Ja3E46917C0401Ga0Fa18X8MX9LX6QX7X44X1X4AbC6bF7bE1a6ObD9a7Ca2Ja3E1BG01",
  "01Ha2Ja3Ea0Fa18X8MX9LX6QX7X44X1X4AbC6bF7bE1a6ObKBbD9a7C13H01043cT9cPQ4X1163010124X1cPQ",
  "132010134X1cPQd612363020X10637104605702029J2039523020205902029B635736331B0635736331B32",
  "215K226632266A2266XO42852668234A14333327E22A222283522818202902059I2284522804202902059A",
  "63063683590630636835902296322901228532295N229552029320294b5323V323iWcXmWWiWcXmWWWWWWWW",
  "WWWWWYWfZmWyXuWWWWWWW00eWWWaXWYWaWWWmaYaWWWmaWWWWWWWWWWWWWWmWWaWWWWYWWWWWa00aWYWYWmnWY",
  "WWWeYXYWWWeYaWaWWqWqWWqWqWeWWYeWeWnWWWXeoK0aWYWmWWaWYWmWWWXgXeWXgXeWWWWXnWaWeWWXgWWW00",
  "d///tpxtx++j/v+x/lxzv+x/lxt/t/+d+t/+d+t/l//ul/l+jX//nkwN0008623450B00"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 184)]

@[expose] def hint_lcnf_nat_arith : x64Isa.Hints := _decH #[
  "XF4520000D010116070D0D25050505050505051X6061X5061506051X50B0B351X50C0C15053X6541500062",
  "B0B2A06060605062001600100000000G060460370511233802309040A92906231A04029290122A11432A30",
  "60204902089U2318322A292318322A2E2318L20290mWWWWWWWWWWWWWWWWW00YWWWWWWWWWWWWWWWWWW00XfW",
  "WeXeWoWXaWWbgreWYH0uXWWWWWWWYWWaWWWWWWWqm00Xx//yj//lzl+x/zszxmWWl/wT00044234500"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 184),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : x64Isa.Hints := _decH #[
  "YM45050505052000020D070D0D160607072135150307030000010100060606290934150307031000060629",
  "09350309090909000614110108153306060306060609060606060506022906141606041909160606000605",
  "063001600100000000K173191010L0202696321317308023390406929382356063490A9293122651435633",
  "9020290227154321308322805233892306023190207902291H63383063217231902079022910aYeaWWWZma",
  "mWaWWWWoWWWWWaWWWWWW00XWWWWWWWWWWWWWWWWWWWWWWWWWWWWW20mmWmWWWaXWWeWWgXaWWWnefWWWWqgL0i",
  "WWXWWucfmWWeWWnWWWWYciWWWWqmWW00Zn/++/+x///tzz/l//Zzt//+jlj///utW100061200"]
@[expose] def ext_lcnf_nat_bits : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_nat_slow : x64Isa.Hints := _decH #[
  "844021500021505053001600100448516773040003448516773040000000oWI0befe9000l/mlbl50000000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 264),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 312),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : x64Isa.Hints := _decH #[
  "XB350505051500230705051D0101241001132703024606061406061506070H060H0X507060306066407022",
  "706200160010C2486702000H86321317306523390206912271G43213063231902260023390231972308422",
  "80U430931802281122605226082306122600mYhaWWWXXWhWWWYWWWWW00aeWWWamWWWWWWWWWWWWX00YaWWWY",
  "eWYWWaWXaWWqYoL0aWWWWemWWWcWWWWWXWWWW00X/xt///vjxx//p/zt/+duu10004000"]
@[expose] def ext_lcnf_int_conv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_int_addsub_cmp : x64Isa.Hints := _decH #[
  "XB60000201060101190E060623060901050504170406040606150X5030X60605060506080C0C050A050505",
  "150X7300160010294FJEQ9P6HBO3LNR15A09000215A161010H083180B60470010202992309020391229012",
  "3290202902079923090208902290V43093180206942089220892230902089000aWWWW00XfgWWWaWYqWWWK0",
  "aWWWWWWWqm00l//yjg/xgtbwd//uN0003623450B00"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_lcnf_int_muldiv : x64Isa.Hints := _decH #[
  "XD600002010F060101190E2109090605050F030F0B0B1X5450505050544041111050115061105011505150",
  "50F0F114001600100000000494JUQONQOVFX1BKEP95X32A19020654JUQX6AONQO05000I083283063370B10",
  "202902039A20491231202029223227226126358349307420490207912270O6089222294242222945222224",
  "222294I23490608922229400000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00l/zlnxxt+x/rW/x/h//",
  "uN0006623450B00"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 184),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80)]

@[expose] def hint_lcnf_int_op : x64Isa.Hints := _decH #[
  "F450505050505050500021505050505200160010844851677304000000000bgmorgL000Z/////mW+gWW100",
  "00000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 296),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : x64Isa.Hints := _decH #[
  "714150306040203100000000080fX20amH000lokT0000000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : x64Isa.Hints := _decH #[
  "82415030605000203100000000080XaX20omH000d+ekT0000000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : x64Isa.Hints := _decH #[
  "H34060006000D04233333331600022316024000000010000000367485116301024674851CD16401000YmWs",
  "ssqWW00XWXeWWWWXY20mWqWWWWen10e00+l+Z////kjT0000000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : x64Isa.Hints := _decH #[
  "I430C04060206160202004D02020602060206500160010000000000000003351798303000065179839C486",
  "71660101020280XuWe00eWWWW80aqWrW4000Z+/od+nzN00001200"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : x64Isa.Hints := _decH #["00102027000000000300001200"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : x64Isa.Hints := _decH #[
  "43002010101040260370Xe000050G0//H000022300"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : x64Isa.Hints := _decH #[
  "P3F0A191705050204050200000700070007000028010500020F4001E0010074J5B7F8AA9C76607000354J5",
  "B7F8AA917501081TE010002060960370B1XD20590K0XaWWWYWWaWa00omYWnXgoYo0000l+e/x+jiWxwxV000",
  "0623450B00"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : x64Isa.Hints := _decH #[
  "22B051001B001020202152039010804000/N000022300"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : x64Isa.Hints := _decH #["337040700010000000XN0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : x64Isa.Hints := _decH #[
  "U3A141616060006000D0436160636160636160636160603001236160603024001B0010148B4E597A134010",
  "248B4E597A134010058B4E597AID135010204027051220396B6J6767676G6XiWWhnkbusWWWq10YWWemWWWW",
  "WWWmmWG0XWWaeWWWWWWaeeW80aWWXWaWmYWaWW00Xy//td//////tdl/F00004234500"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : x64Isa.Hints := _decH #[
  "956180408040702260610016001000cW50m00e00YW00Z/gV0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : x64Isa.Hints := _decH #[
  "86C1604060409003310016001030402606892306222600cW5000e00YW00d/gV00011200"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : x64Isa.Hints := _decH #["35329030102026156Q0000080/V00001200"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : x64Isa.Hints := _decH #[
  "J45161D050407031503050705060506050605062001600101551A6CD7367050002F2307422700K0a20o100",
  "0Xnnh+xT0001000"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_r2_alloc_array : x64Isa.Hints := _decH #[
  "43002010101040260370Xe000050G0//H000022300"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : x64Isa.Hints := _decH #[
  "S31061A170505020405020000070007000700004J043B1902050002067001F001009484N5E7M868LAAC763",
  "09000375E484N7M868LAA17701086TF4N5E7M868L0600008X0J5E4N7M868LAATF1980101AX0J5E4N7M868L",
  "AAX29X5BTF0A00021TF0100060408605766309317321X6200912290A2290F22910XWucWWWWWWWWK0fWmWWW",
  "WWYWWaWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV0003623450B00"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : x64Isa.Hints := _decH #["337040700010000000XN0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : x64Isa.Hints := _decH #[
  "B5C3414030236050500360520016001012569C02000702097K230902290323090229092309022900dWWZmY",
  "E0XWWmmae00meeeYaG0YWWXWW00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : x64Isa.Hints := _decH #[
  "86C160406040900411001B0010208058026037041A20390kW5000e00aW00X//gV00004234500"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : x64Isa.Hints := _decH #["2533301020260XQ00000G0/V00001200"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : x64Isa.Hints := _decH #[
  "446050331100190010202031020290y200080e00//F000022300"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : x64Isa.Hints := _decH #[
  "A8515090B0000432704043001600100356488D030002356488D030001060380260970XtWX7000eaWWbY80o",
  "WW00dlt//nxF000022300"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : x64Isa.Hints := _decH #[
  "6300201012B0901040360270e000050mG0//H000022300"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : x64Isa.Hints := _decH #[
  "6400000010127030402603772308722800jfW0000L0aWY00l//+1000122300"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : x64Isa.Hints := _decH #["612060206020600000000000Y10000000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : x64Isa.Hints := _decH #[
  "X322020206060606160606061606060611010106060616060606110101060606110101011001600100A965",
  "65646465646464626mWmeWeaYW0000L000l/////////+10000000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : x64Isa.Hints := _decH #[
  "K301606150305030100070600010501050601000610016001000X4000o10eWWW00+jgchT0000000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : x64Isa.Hints := _decH #[
  "XI300806061503050305030501001303170711010606030306070701070601001303170706060303060706",
  "0100130306060306200160010000000000mWWoWWWfaWWX00aWWWmWWWXYWW00YWWWeWWWWnao10XXWWaWmWWe",
  "WW00X//v///d///+iohT0000000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : x64Isa.Hints := _decH #["2300600000001000XT0000000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : x64Isa.Hints := _decH #[
  "C35050716061507020206000610016001000XW00A0oW50a00lWx/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : x64Isa.Hints := _decH #[
  "R4B0B1F1J0E0E0A16000705060008082J01050F020100011J1F010B3001E0010184N59GA9BK7DJBFFE0800",
  "0264N59GA9BK7DJ1160107040460279232102069C43193061226002291F20590XWWWX90eWXYWW00aWWnaW0",
  "0YW00Z//ht/+jp/V0003623450B00"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : x64Isa.Hints := _decH #[
  "X0460B051A0A1D131C000600070606050F0008080E1301050D020100011321080E3001900103A4J599B6ED",
  "AN7H3JCFDP60A000284J599B6EDAN7H3JC1180105060560270B1V631832C30612260142812C2E20090YWWW",
  "eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70003623450B00"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : x64Isa.Hints := _decH #[
  "N400516061D0D05050507031703150604070315060505053001600100000000000000000aG080XgWaWWrW5",
  "000/yZts/+X/L0000000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_lcnf_string_pos_op : x64Isa.Hints := _decH #[
  "ZC6101050505050505150302052606060406150300260616020604061A020A040A02230303050213030305",
  "0A20030E1902390B0211180E260006050615090007160606050909063D0D14000154074407440744070600",
  "02540706021734042707040C0058140C01020435030007B0016001000000000000000B2486726A202044Y3",
  "MY0LY4E4N1B401005Y3MY0LY4E4NY1A2B9502053ZBD734819301003ZBD734N276302024ZBD734NZF127640",
  "2033aN6ZBDaL90300004aN6ZBDaL9732C14020902097YK631830932102029B226112029XA2321XD431A308",
  "222A1822800XcWWtWWiZWXuWdpvyyWfaWWWeYWWWWWWeWuWmecXWXmYWW10nWWWWXWXWWqWWWWWfWWWWXWWWXW",
  "WWWWWYWWWWWWWWWXW00oWemWYWWqWmWgWWWWWamWXWamWWWmaYWXeXWWWWoWWbagr80YWWWWWaWWWeWXmuiaWW",
  "WicWWWWWWWWWWWWWWWYWWWmWWW00l+x/ke/ud+t+h/Xltxz/o//y/szl/+dpxpzdzhr/+x+lntWWF000342345",
  "00"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : x64Isa.Hints := _decH #[
  "D3B0B0E046F0F1902251615331540016001002485A192010044L5M8B9E2A94020202690020602047423011",
  "231412009020B9A22410oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V0002623450B00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : x64Isa.Hints := _decH #[
  "O354808081B000A1915211A151101012915310101081B19154001J0010024F5E2BA2020024F5E3BA920303",
  "4QJ4F5ERA29B4020204057001N20B90bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW2000ll//l/x/tv/R00006",
  "23450B00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : x64Isa.Hints := _decH #[
  "X53A0014160616060006000D04260626062606260626062606260626060300122606260603024001B00102",
  "49B4E597A134010249B4E597A134010059B4E597AKD135010204027051420390imWXpZcciimWWam10mWXYW",
  "WWWWWWWaaWY00eWWnWWWWWWWXYYWX40qWWYmbWgWqWXWeW00/d/+y///////zvx/zN00004234500"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : x64Isa.Hints := _decH #[
  "D3520071615451919153A2B19154001E0010024J5F172010024J5F276202033HE4J5F29B30202040070B1G",
  "20590qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR0000623450B00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : x64Isa.Hints := _decH #[
  "836040A3B342A2B34200190010124J5F2E320203040070B1C2029F20290bXmYmy10XWWWWWW80mWWeWW40mW",
  "We00+///l//N0000623450B00"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : x64Isa.Hints := _decH #[
  "L450B0015000415070304010300071008C30002330240016001033B69B690300053B69B6913301014B69B6",
  "9Q8134010506026037041R230902290X82309022900iWdkzmeWWXWW10aWgWWWXWaaafW00YWbWWWWmYYYaqI",
  "0aWZcimWXWWWW00/v/m///+/uvxssR0001323400"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : x64Isa.Hints := _decH #[
  "Z6341707340A350706041500200D464646460300024603020E7B260D0C0D070C0C070D0D0606070D0D0706",
  "0C0D04121606082406350A0D240C350A0D041426161400031C1C1C0C1C1C0C1C1C0C1C1D001213131D022A",
  "0529070606041124270608080D01110104J001B0010124F511A2010024F51276202044NAQ94F510400004N",
  "A4F51Q913401015NA4F51Q9TD135010334FQ9XT118301004XT1XSEQ94F28A402006Y1AQ94FXT1Y08XSE166",
  "01006Y1AY08XT1XSEQ94F2D36020144FQ9XT1XSE28A402015Z18XT1XSEQ94F1A501005Z184FQ9XT1XSE2AD",
  "502056ZRB4FQ9XT1ZO8ZS61D601026ZRB4FQ9XT1ZO8ZS61D601007ZRB4FQ9XT1ZO8ZS6a031D701042b2A4F",
  "19201003b2A4F2Y0ivpcivpcivpcDC269302012bDB2Y0ivpcivpcivpcDC2192020E02001P2307020292227",
  "012270XC2079Y74307311040392118227012270XF230702039G2039I20396YO363F6ZB3D356YWaWaWWXWWq",
  "WWgbYneWYYWWyWZmWmWWWWiiWZmWldpvuaWWyY90aWWWaWWWeWYaWWWWWeeWemWmWYWaeWWWWWYWXeWWWWWmWm",
  "Wm00YWWeYXWWaWXYWWWWWaaWaeWeWXWYaWWWWWXWWqWWWWWeqeWe20fWWWWWWWWWWWWWWWWWWWWaWWmXWWqZWa",
  "WWWWWXWmeWWWWaW00/x//lxz//p/zv/////pt/tf/kdz/xt/////y/+Z/////kdf/lR000252345000"]
@[expose] def ext_lcnf_nat_to_str : List (SigEntry × Nat) :=
  [(("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hints : List x64Isa.Hints := [hint_lcnf_alloc, hint_lcnf_free_obj,
    hint_lcnf_dec_ref_cold, hint_lcnf_mark_persistent, hint_lcnf_clo_under, hint_rt_scratch,
    hint_rt_scratch_cap, hint_lcnf_nat_alloc, hint_bn_dec_nat, hint_bn_require_scratch,
    hint_bn_trim, hint_bn_copy, hint_bn_zero, hint_bn_nat_from_limbs, hint_bn_int_from_limbs,
    hint_bn_nat_len, hint_bn_int_len, hint_bn_load_nat, hint_bn_load_int, hint_bn_cmp_fixed,
    hint_bn_cmp, hint_bn_add, hint_bn_add_one, hint_bn_sub, hint_bn_sub_one, hint_bn_mul,
    hint_bn_bitwise, hint_bn_shl, hint_bn_shr, hint_bn_divmod, hint_bn_nat_pow, hint_bn_nat_gcd,
    hint_lcnf_nat_arith, hint_lcnf_nat_bits, hint_lcnf_nat_slow, hint_lcnf_int_conv,
    hint_lcnf_int_addsub_cmp, hint_lcnf_int_muldiv, hint_lcnf_int_op, hint_r2_inc_obj,
    hint_r2_dec_obj, hint_r2_mem_copy_bytes, hint_r2_cmp_byte_slices, hint_lcnf_oob,
    hint_r2_alloc_sarray, hint_r2_ensure_excl_ba, hint_lcnf_ba_empty, hint_lcnf_ba_mk_empty,
    hint_lcnf_ba_mk, hint_lcnf_ba_get, hint_lcnf_ba_set, hint_lcnf_ba_push, hint_lcnf_ba_cmp_op,
    hint_r2_alloc_array, hint_r2_ensure_excl_array, hint_lcnf_array_mk_empty,
    hint_lcnf_array_get, hint_lcnf_array_set, hint_lcnf_array_push, hint_lcnf_array_pop,
    hint_lcnf_array_swap, hint_r2b_alloc_mpz, hint_r2b_str_alloc_cap, hint_r2b_utf8_len,
    hint_r2b_utf8_write, hint_r2b_utf8_decode_step, hint_r2b_utf8_decode_cp,
    hint_lcnf_str_alloc, hint_lcnf_char_op, hint_lcnf_string_push, hint_lcnf_string_append,
    hint_lcnf_string_cmp_op, hint_lcnf_string_pos_op, hint_lcnf_string_to_list,
    hint_lcnf_string_mk, hint_lcnf_ba_data, hint_lcnf_array_mk, hint_lcnf_array_to_list,
    hint_lcnf_array_replicate, hint_lcnf_nat_to_str]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("lcnf_nat_to_str", [i64, i64], [i64]), 192),
   (("lcnf_array_replicate", [i64, i64, i64], [i64]), 176),
   (("lcnf_array_to_list", [i64, i64], [i64]), 192),
   (("lcnf_array_mk", [i64, i64], [i64]), 192),
   (("lcnf_ba_data", [i64, i64], [i64]), 176),
   (("lcnf_string_mk", [i64, i64], [i64]), 192),
   (("lcnf_string_to_list", [i64, i64], [i64]), 208),
   (("lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64]), 160),
   (("lcnf_string_cmp_op", [i64, i64, i64, i64], [i64]), 64),
   (("lcnf_string_append", [i64, i64, i64], [i64]), 208),
   (("lcnf_string_push", [i64, i64, i64], [i64]), 208),
   (("lcnf_char_op", [i64, i64, i64], [i64]), 64),
   (("lcnf_str_alloc", [i64, i64, i64], [i64]), 112),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("lcnf_array_swap", [i64, i64, i64, i64, i64], [i64]), 208),
   (("lcnf_array_pop", [i64, i64], [i64]), 208),
   (("lcnf_array_push", [i64, i64, i64], [i64]), 192),
   (("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]), 224),
   (("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]), 64),
   (("lcnf_array_mk_empty", [i64, i64], [i64]), 112),
   (("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64]), 24),
   (("lcnf_ba_push", [i64, i64, i64], [i64]), 176),
   (("lcnf_ba_set", [i64, i64, i64, i64, i64], [i64]), 192),
   (("lcnf_ba_get", [i64, i64, i64, i64], [i64]), 0),
   (("lcnf_ba_mk", [i64, i64], [i64]), 176),
   (("lcnf_ba_mk_empty", [i64, i64], [i64]), 112),
   (("lcnf_ba_empty", [i64], [i64]), 128),
   (("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_oob", [i64, i64], [i64]), 16),
   (("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 312),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 296),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 328),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 264),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 312),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 184),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_int_len", [i64], [i64]), 0),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_zero", [i64, i64], []), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("rt_scratch_cap", [i64], [i64]), 0),
   (("rt_scratch", [i64], [i64]), 0),
   (("lcnf_clo_under", [i64, i64, i64], [i64]), 128),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("lcnf_dec_ref_cold", [i64, i64], []), 112),
   (("lcnf_free_obj", [i64, i64], []), 64),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

end LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle
