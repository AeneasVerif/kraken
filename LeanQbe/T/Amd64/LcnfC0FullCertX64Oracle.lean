module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rdx, Reg64.rsi,
  Reg64.rcx, Reg64.rax, Reg64.r8, Reg64.r13, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nc), (.gpr Reg64.rsi), (.flag CondCode.c), (.gpr Reg64.rcx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.rdi),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.r9),
  (.gpr Reg64.r12), (.gpr Reg64.rbp), (.vec RegMm.mm0), (.flag CondCode.ge), (.vec RegMm.mm1),
  (.gpr Reg64.r13), (.flag CondCode.o), (.slot 0 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.slot 4 .w64), (.slot 5 .w64), (.slot 13 .w64), (.slot 14 .w64), (.slot 11 .w64),
  (.slot 9 .w64), (.slot 8 .w64), (.slot 10 .w64), (.slot 7 .w64), (.slot 12 .w64),
  (.slot 3 .w64), (.slot 6 .w64), (.flag CondCode.l), (.flag CondCode.le), (.flag CondCode.g)]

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
  "X964191A051B2C0D0605050D0D020D1D1D0D0D210443150602080705000602020602080602052E06021450",
  "000000234FC9EA1E301005HB4FC9KCEA2D15020244FC9EAKC1E4010064FC9KCX3DEAX512E660201020010c",
  "WWWWWWYuWfWWcWqN0eaWYWmaWYWWWWWWWWW00aYWnWfYgXaWmWWgWYX00YWWWWWWWeWWWWYWW00ltv+y/avXyt",
  "+//tZ/xzV000052345000"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : x64Isa.Hints := _decH #[
  "X834061506481E05132D0B0605050B0B020B1B1B0B0B2D0404431506020401140602040125270602044000",
  "0000334CG8IE17301005L34CG8IEOD2B65020254CG8X7BIEX9D27650201020210ZZWWaWXiWWoWWiXhmH0gW",
  "WWqWbWWeWWWWWWWW00bWeWgeYoWbWWWqWaWX20XWWWWWWaWWWWWaWWW00Z/m/l/flwh/r//kd/t/zR00002230", "0"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : x64Isa.Hints := _decH #[
  "XH4E030E0E0009000A0A1A0A271903240001474747470300024703020D0B05143715030208010403020203",
  "0208030200020D624H64F5CBE04000044F5CBEH6134010254F5CBEH6U113501031H60100014H65CXTDXUB0",
  "400005H65CXTDXUBBE135010506046027001B231892281Z82309022900bmmWdWW+ldpmXncWW10anWeYWaWW",
  "WaWYmWWWWXaWWWW00YemanaYeXaYWXeWWWWWoWWWf00mWWWWWYXWmWWYWfW00Z/vkloipvlztv/yd////+h///",
  "bV000252345000"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : x64Isa.Hints := _decH #["1260001000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : x64Isa.Hints := _decH #["1260001000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : x64Isa.Hints := _decH #[
  "N250C0001010206130313030410030007042G730002430240016001021D60100002D67C13201034D67CO7S",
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
  "Q3406000600020B060D0003060000030003044G1I160002430602400000001367485116301053674851030",
  "0024674851N316401000kWYhmWWWWWW00eWbWWWWWmmfY20aWYmWXWoeean10eaWWW00Zp/ul/z+hZdojT0000",
  "000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : x64Isa.Hints := _decH #[
  "C2400060003042G6600023602400000001000000025148162010345148A3EG16401000uWgsbWW00eWqWWWe",
  "n20aWgWWWaeH0eWWYWWa00dp/X///pcT0000000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : x64Isa.Hints := _decH #[
  "745050602060918200190010135E7C490300030403704102029C2049000eG0aA0XW00l/tB0000323400"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : x64Isa.Hints := _decH #[
  "E55050605020E0E0E02060E1408282001E001014698C5A4E0400030604605703102029L20390uWWWW00aXW",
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
  "X2520E0C0E04431D03024D130D024D130D024D130D01160222222D12231D012602360C606677A48598BBC2",
  "16602007BCCE8B6748597A2167020228BBC1120100648598BBC677A21660201848598BBCXP6XO1677A1D80",
  "1019677A48598BBCXP6XUDXO11390101040580470ZWiiZWWYhqtfkou00aWXWeXWWWWWWWW00YWWmaemWWWWW",
  "WWG0XWaaXWWWWmXWYWW00Z/v/+/tkkWWWWWl+P00004234500"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : x64Isa.Hints := _decH #[
  "D3421160603004B0B031602360130016001012675113201003675148236302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T0000000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : x64Isa.Hints := _decH #[
  "V55020E0E044D110D024D130D024D130D024D130D0316022251021D11031602500160010156779488B5C23",
  "65020068B5CCE6748792366020256779488B5C2365020186779488B5CXQ6XT1XP31D80101040480270nXmW",
  "atfkozbm00eWeWYWWWWWWWW00aWaWnWWWWWWWX10XWYWaWW00lp/t+yyWWWWW/zH0000323400"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : x64Isa.Hints := _decH #[
  "A35060603005B0B03160220016001013675148236302000pW00eWW00aWX1000lp/zT0000000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : x64Isa.Hints := _decH #[
  "i755050505061311180C0B090B0A09020B0F0A020B0J0F020J021C0B0D09021B090A0K0A020B0D0F0K0F02",
  "0B090J0K0J02090K09021C0B0D0A021B0A0F0K0F020B0D0J0K0J020B0C090K0B020C0K0C0217060D0F0216",
  "030J0K060216010B0K060216030C0K0602130K030225050503280D0441010B07024707010B0247070B0102",
  "4701070B02170206022241010B0702170206021606004D0C0C0303030308090441010B070211070K370701",
  "0B02170B0K37070B010217010K3707010B02170B0K0102070206022241010B070211070K0B020702060226",
  "02080606630F0J03071B03031D010C010B010D0F020J090602160603220F0J07080209034D0D0C0B024B0B",
  "0D0C024B0B0C0D024B0D0B0C021B020600024D0D0C0B021B0206021606000J2D1C0D43030103021B030K33",
  "030B010213010K3303010B02130B0K33030B010213010K0B020B020600024B0B0103021B030K0102030206",
  "022A020J11044B0B0D030213020602160601000J23190306060D0B06020D024C0C010D0C1B0D0B01020D02",
  "06022A020JR001600100000000268E4A515L786706000268E515L784A6706000365L8Ea78a7Ma434A27660",
  "2006a7Ma8D8Ea434A5L276602024a7M8E4A5L174010065L8Ea78a7Ma434A2766020248E585L4A0400005a7",
  "M8E4A5Lc6N2JF50201Bc8Ja7M8E4A5Lc6Nc9FcJ8cI3cCDcEC276B0200CcJ8cK9cI3cCDcECc8Ja7M8E4A5Lc",
  "6Nc9F276C02027c8Ja7M8E4A5Lc6Nc9F1770100Bc8Ja7M8E4A5Lc6Nc9FcJ8cI3cCDcEC276B020348Ef785L",
  "4A36C94030278EgFJgH8gK3gG7gEFgJ92B6702016gH8gJ9gG78EgEFgFJ1B6010078EgFJgH8gK3gG7gEFgJ9",
  "2B67020278EgEFgFJgH8iFLgG7gJ91A70101A8EgEFgFJgH8iJAiFLiNDiMCgG7gJ926BA02018gH8gJ9gG78E",
  "gEFgFJiJAiFL1380100A8EgEFgFJgH8iJAiFLiNDiMCgG7gJ9263A02035gG78EgEFgFJgH8135010068EgFJg",
  "H8l91gG7gEF236602028lS1lSMgG78EgEFgFJgH8lRL1A801019lS1lSMgG78EgEFgFJgH8m0AlRL1D90100Bl",
  "S1lSMgG78EgEFgFJgH8m0AlRLm43m3926DB020I0603A05101842307O1G1G1X62311XO2210523299229191X",
  "H1C2292ZH2309D1XG1C2290X24317309U2290YPI3131313430123020103020103020102330123020103020",
  "103020102330123020123020123020122Q3737373G3X23012253012253012253012211D3012211M3P3I373",
  "7373F3Q3012253012253012253012211C3012211N3O3A3mWeuWYWWWaiWWeWaiWWeyeyeyeumWWYcWXZqknwc",
  "WWaWWWYaceWeWaiWWakakakaiWWiWWaiWXZqknwcWuWWnXXXYWWemWYaWXgW00eYWWWWWWWaWWWaXWWWWWWWWW",
  "WWWWWWYWWWWWWWWWWWWWXWWWWWWaXWWWXWWWWWWWWWWWWWaWWXWWWWWWWWWamWWWWWWWWWWWWWWWf00aXWWWWW",
  "WmYWWeYWmWWfWWWWWWWWWWaXWWamWWWWWWYWWWmWWWWWYWmWWemWWWWWWWWeWWeYWWemWWWWWWaWoeWWWWWWWW",
  "WWWWWWWaL0XWWWWWWWWWWWWaWaWaWWWWmWWWWWmYWeWWWWWWWfoYcWWWWWWWWYWYWYWWWzWXWWWWWWmYWeWWWW",
  "WWWWWWWWWWWWWWWWW00Z/py///d/+/vZ/lv+eX/imWWWWWWZ//tyn/seWWWWX/wZ/+k/////v+eX/keWWWWWWX",
  "/l//lvZ/keWWWWX/t+hlmWWWkWWZmWWyZ//sL0003623450B00"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : x64Isa.Hints := _decH #[
  "J620102030E010A04222312271B0D0303032602400160010085F6899F1EEGA7J8C168010195F6899F1J6EE",
  "GA7J8C1390101A7J8C5F6899F1J6EEGAO317A01010C04C02A0B80070910160cWiZWW00YWWXWeW00XWWWmaa",
  "00YWaXWW00Xy//+/tqH0000623450B00"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : x64Isa.Hints := _decH #[
  "L5505070301010603004D1B030306021C2C18080C2C300160010238A5C6F133010078A5C6FB7E17E492367",
  "02010A05A0380060270410ZWZWWsWW00YWWWW00XWWaW90XYXWXWWa00d///y//t/D000052345000"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : x64Isa.Hints := _decH #[
  "J500105080B0B005D0D17070D0D023936061909300160010258EA17C4M6905000078EA17C4M69C8EB23670",
  "2040603A02804642311S2211623070kyWayW00mWWW00eWWe90mdiWmWY00X////d//lD0002323400"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : x64Isa.Hints := _decH #[
  "iS650502050506030706310A0505431103061E0216000003042G660002360200020603000600000600034G",
  "1I16000243060204050136030601011006060E0E0E0306060903060E0E0306060903060E06060303230606",
  "02060304000505094F1306060E02130603004E180303060200020603000600000600034G1I160002430602",
  "00020603000600000600034G1I160002430602460807090E1J06043J33000A070A020702090F03020A0703",
  "090A0F0803190A070205020300030A0F070205020303170753030F0A0233030J0F0233030E0J0233030103",
  "020E021101021A0A021A0A021A0A020A0203002243030A090F1303090A020902060212080309030A074F0J",
  "0F0A090407031407150J00230303031707030059092F0F09090223030002000300000300034G1I16000247",
  "0602040002070D00030700000300036G1I16000213470202030003003G6600023602050937072E2F0F0433",
  "031F0603060207020J0306020F070F060J030J071407292E0F070F0206020A0303020E060E030A070A0614",
  "06060600074353535316000243160212030003003G6600023602XQ0000000378B7C9D6748515O07000285O",
  "48NA8B7C9D67M10800024489D7C8B174010058B7C9D674826E502014489D7CX670400005489D7CX678B165",
  "01037489D7CX678BXA3XEG1670103000000137C9D48163010437C9D4803000247C9D48Y73164010375O48N",
  "A8B7C9D67117010285O48NA8B7CZ519D67168010195O48NA8B7CZ519D672Y0XWWWWWWWWWWW0F1P901047Z5",
  "1a0P8B9D7CNA5O1F7010197C8B5O9DaB9NA67Z51a0P1F90100B7C8B5J5O9DaB9NA6748Z51a0P26EB0201Aa",
  "NF7C8B5O9DaB9NA67Z51a0P236A020287C8B5O9D67Z51a0PNA0800009679D7C5O8B48Z51a0PNA169010496",
  "79D7C5O8B48Z51a0PNA090002B679D7C5E5O8B48bH3Z51a0PNA16B010387C8B5O9D67Z51a0PNA168010487",
  "C8B5O9D67Z51a0PNA08000297C8B5O9D67cE3Z51a0PNA1690103Ad9Ed9L8Bd687C9Dd7Q5Od8RNA11A0100F",
  "7C9DdBSd5Td9Ed9LZ51a0P8Bd8RNUdCVd6X0d7Q5O37X16F0301K7C9DdBSdEX2dFX1dHJdHX3d5Td9Ed9LZ5M",
  "a0PdGN8Bd8RNUdCVd6X0d7Q5O18K0101N7C9DdBSdEX2dFX1dHX3d5Fd5Td9Ed9LZ51a0PdGN8Bd8RNUdCVd6X",
  "0d7Q5Oe78eA9e830N0007L9D7CeT7dBSeR8dEX2dFX1dHX3d5Td9Ed9LZ5Ma0PdGN8Bd8RNUdCVd6X0d7Q5O2A",
  "9L0200K7CeT7eR89DdBSdEX2dFX1dHX3d5Td9LZ5Ma0PdGN8Bd8RNUdCVd6X0d7Q5O39A6K0302L9D7CdFX1dH",
  "X3d5Td9Ed9LZ5Ma0PdGN8Bd8RNUdCVd6X0d7Q5OeT7dBSeR8dEX219L0100L9D7CeT7dBSeR8dEX2dFX1dHX3d",
  "5Td9Ed9LZ5Ma0PdGN8Bd8RNUdCVd6X0d7Q5O296L0202IdFX1dHX37C9DdBSdCV8Bd5TZ5Md9Ed9La0PdGNd6X",
  "0d7Q5Od8RNU13I0101JhE8dFX1dHX3d5Td9Ed9LZ5Ma0PdGN8B9Dd8R7CNUdCVd6X0d7Q5OdBS4739AJ04037d",
  "68d7Q8B5Oi31d9Ed9L070001Ad68d7Q8B5Oi31d9Ed9L9D7CNA0A0000Bd9Ed9L8Bd689D7CNAi5Jd7Q5Oi312",
  "37B02039d9Ed9L8Bd687C9Dd7Q5Oi3116901049d9Ed9L8Bd687C9Dd7Q5Oi31090002Ad9Ed9L8Bd687C9DjC",
  "3d7Q5Oi3116A01035d7Q8Bd685Oi310500007d7Q8Bd685Oi31d9Ed9L16701057d7Q8Bd685Oi31d9Ed9L070",
  "0028d7Q8Bd685Oi31d9Ed9LkB3168010300000003515O8B16301035575O8Bl43l9G16501047lP948NA9D8B",
  "Z51a0P27C70200Bm1ElP948NA9D8Bm0CZ51lV7a0Pm5F13B010269D8BZ51a0Ea0P4826C6020129D7C162010",
  "069D7C515O8B48166010179D7C515O8B48o171670103000000027C9D162010347C9Dp93pEG164010X50202",
  "862347bE235902235XM2284G2294YK2284523991A3A93BB3033E43D6143853716636B3293360221512243E",
  "22094231722317623176231722317123171231702317XH2230XE42172580229212271XL229EZ422742229D",
  "XE2294H22B542309M2285M2359123591235912347Fb5323232383bE3G3G3L3535353V3e73R3ZWXgusWWWfu",
  "Wfzdq+pmWWYWWWuWeWWWkXmyWZWXgusWWWdmWflmWWWWWWdWXbuWWWWXmWvuWmcWWWWWWWWYcWWaenXuykcWWW",
  "WWWWeWWWyWmkWkWYhmWWWWWZmWoyWWWWWWbmWWYuWWWWWWWWXuWWkWYhmWWWWWXmWrigWWWasWZmWW00XWYmWW",
  "WnYaWWqWWWWWWXWWmWWWWWWWWWWmWWXWYmWWWWWYWWqWWWWWWWWaWYmWWWWWWWYWWWWWWWYXWXWemWWWmWWWWW",
  "WWWWWoWWWmWWWWWWWWeWbWWWWWWWYWWeWWWWWWWmWWWeWWYWWWWWWWWWeeWbWWWWWWfamXeWWWnaYWWfWWXa00",
  "mXeWWWenYWWgWWWWWWWmWeWWWWXWWWWWeWWmmXeWWWenXWWgWWWaoYYfYWXeWWYfYfWXWWWmWWoXWmWWaeWWae",
  "WWWWWWWWWWfeaYgWWWYWaWWaWYmWWaoaanWWqWWXanXaeWXWaWWreWWWWWeWXaaWYmWWaoaameWqWWWeoXWWam",
  "WWoL0XWWWeYWeWWWWWaWmYWWWWWWXWWWWWaWcWWiWXWWWeYWeWYmWWcmYXWWWWWWWWWXWmWWWYeWYWWWWWWWWW",
  "WWWWWWWWWeaYWYWWWWWWWWaWaWWcWWWWWWYXWWWWWWWWWmeWWWeWWWaWWWWnaogWauWWWWWWWYXWWWWmWWaWWW",
  "WWWWWWWW00Z+lyd///Yjv//X//////+//l+Zt/z/uk//l/++lyd///Yjyd/X///ouvvbv/yd//vixb/y//+//+",
  "xz+l//td//taWWdWWWX///ilpxZ/ukx/t//p/ul//ovpoy/+Z//ysiytd/z/p/+qY/t///l/ztp/ul//ovpo/d",
  "+Z///cxy//s//+w5000F623450B00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_pow : x64Isa.Hints := _decH #[
  "Q350505150E1013170502030209090J0J0F0F145406022E0416024001600100000000864NIMSFO9LLQJ3EA",
  "C6030184NIMSFO9LLX2CQJX0E1A80106040360279232132212G4308316D2059C20290aWWWXeY00XWWWWWWW",
  "WW00mmaeaWaqYaL0eWYWWgmWWW00X//+k/plt/stxs50003623450B00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : x64Isa.Hints := _decH #[
  "aM500005050505020C011F0F0J0J0C0C3X4090A010E041593060501033B0B0305060536061B0B160606051",
  "6230660020701080708010405010C0E0D070360020701080708010405010B010F0706550F080J0A010E0B0",
  "D044223122C130B0E020B02030C01020C020E07260204622E1223130B0C020B02030E01020E020C0726029",
  "4155C0506061403070201030604032207060307030403K00160010254X069865A7C05000414X0271102001",
  "4X059PX3ML1050014X069APX3ML106027X5AX7X3X9LX8MX6P4X0X49236702047X5AX7X3X9LX8MX6P4X0X49",
  "5BECD6705007X5AX7X3X9LX8MX6P4X0X49636CDBF706007X5AX7X3X9LX8MX6P4X0X49663BFCD7060814X06",
  "9A63M710601Ca0Fa18X8MX9LX6PX7X34X0X49a6Oa7Da2Ja3A0C0000Ea0Fa18X8MX9LX6PX7X34X0X49a5X2a",
  "4Na2Ja3Aa6Oa7D46E17E0401Ia0Fa18X8MX9LX6PX7X34X0X49a5X2a4Na2Ja3Aa6Oa7Da96aC7aB1aAE13I01",
  "01Ja0Fa18X8MX9LX6PX7X34X0X49a5X2a4Na2Ja3Aa6Oa7Da96aC7aB1aAEaH31CJ0102Ca0Fa18X8MX9LX6PX",
  "7X34X0X49a6Oa7Da2Ja3A46C17C0401Ga0Fa18X8MX9LX6PX7X34X0X49bC6bF7bE1a6ObDCa7Da2Ja3A1EG01",
  "01Ha2Ja3Aa0Fa18X8MX9LX6PX7X34X0X49bC6bF7bE1a6ObKEbDCa7D13H01043cTCcPP4X0163010124X0cPP",
  "132010134X0cPPd612363020X10637104605702029J2039523020205902029B635736331B0635736331B32",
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
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 168)]

@[expose] def hint_lcnf_nat_arith : x64Isa.Hints := _decH #[
  "XF4520000B010116070B0B25050505050505051X5061X4061506051X40E0E351X40D0D15053X5541500062",
  "E0E2906060605062001600100000000G060460370511233802309040A92906231A04029290122A11432A30",
  "60204902089U2318322A292318322A2E2318L20290mWWWWWWWWWWWWWWWWW00YWWWWWWWWWWWWWWWWWW00XfW",
  "WeXeWoWXaWWbgreWYH0uXWWWWWWWYWWaWWWWWWWqm00Xx//yj//lzl+x/zszxmWWl/wT00044234500"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 168),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : x64Isa.Hints := _decH #[
  "YM45050505052000020B070B0B1606070721351503070300000101000606062C0C3415030703100006062C",
  "0C35030C0C0C0C00061411010815330606030606060C060606060506022C06141606041C0C160606000605",
  "063001600100000000K1731C1010L0202696321317308023390406929382356063490A9293122651435633",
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
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 248),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 296),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : x64Isa.Hints := _decH #[
  "XB350505051500230705051B0101241001132703024606061406061506070H060H0X407060306066407022",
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
  "XB600002010601011C0A060623060C01050504170406040606150X4030X50605060506080D0D0509050505",
  "150X6300160010294FJAQCP6HEO3LNR159090002159161010H083180B60470010202992309020391229012",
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
  "XD600002010F0601011C0A210C0C0605050F030F0E0E1X4450505050544041111050115061105011505150",
  "50F0F114001600100000000494JUPONQOVFX1EKAPC5X22919020654JUPX69ONQO05000I083283063370B10",
  "202902039A20491231202029223227226126358349307420490207912270O6089222294242222945222224",
  "222294I23490608922229400000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00l/zlnxxt+x/rW/x/h//",
  "uN0006623450B00"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 168),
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
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 280),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : x64Isa.Hints := _decH #[
  "714150306040203100000000080fX20amH000lokT0000000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : x64Isa.Hints := _decH #[
  "82415030605000203100000000080XaX20omH000d+ekT0000000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : x64Isa.Hints := _decH #[
  "H34060006000B04233333331600022316024000000010000000367485116301024674851CB16401000YmWs",
  "ssqWW00XWXeWWWWXY20mWqWWWWen10e00+l+Z////kjT0000000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : x64Isa.Hints := _decH #[
  "I430D04060206160202004B020206020602065001600100000000000000033517C830300006517C839D486",
  "71660101020280XuWe00eWWWW80aqWrW4000Z+/od+nzN00001200"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : x64Isa.Hints := _decH #["00102027000000000300001200"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : x64Isa.Hints := _decH #[
  "43002010101040260370Xe000050G0//H000022300"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : x64Isa.Hints := _decH #[
  "P3F091C1705050204050200000700070007000028010500020F4001A0010074J5E7F89ACC76607000354J5",
  "E7F89AC17501081TA010002060960370B1XD20590K0XaWWWYWWaWa00omYWnXgoYo0000l+e/x+jiWxwxV000",
  "0623450B00"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : x64Isa.Hints := _decH #[
  "22E051001E001020202152039010804000/N000022300"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : x64Isa.Hints := _decH #["337040700010000000XN0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : x64Isa.Hints := _decH #[
  "U39141616060006000B0436160636160636160636160603001236160603024001E0010148E4A5C79134010",
  "248E4A5C79134010058E4A5C79IB135010204027051220396B6J6767676G6XiWWhnkbusWWWq10YWWemWWWW",
  "WWWmmWG0XWWaeWWWWWWaeeW80aWWXWaWmYWaWW00Xy//td//////tdl/F00004234500"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : x64Isa.Hints := _decH #[
  "956180408040702260610016001000cW50m00e00YW00Z/gV0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : x64Isa.Hints := _decH #[
  "86D160406040C003310016001030402606892306222600cW5000e00YW00d/gV00011200"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : x64Isa.Hints := _decH #["3532C030102026156Q0000080/V00001200"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : x64Isa.Hints := _decH #[
  "J45161B050407031503050705060506050605062001600101551A6CB7367050002F2307422700K0a20o100",
  "0Xnnh+xT0001000"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_r2_alloc_array : x64Isa.Hints := _decH #[
  "43002010101040260370Xe000050G0//H000022300"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : x64Isa.Hints := _decH #[
  "S310619170505020405020000070007000700004J043E1C02050002067001F001009484N5A7M868LA9C763",
  "09000375A484N7M868LA917701086TF4N5A7M868L0600008X0J5A4N7M868LA9TF1C80101AX0J5A4N7M868L",
  "A9X2CX5ETF0A00021TF0100060408605766309317321X6200912290A2290F22910XWucWWWWWWWWK0fWmWWW",
  "WWYWWaWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV0003623450B00"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : x64Isa.Hints := _decH #["337040700010000000XN0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : x64Isa.Hints := _decH #[
  "B5D3414030236050500360520016001012569D02000702097K230902290323090229092309022900dWWZmY",
  "E0XWWmmae00meeeYaG0YWWXWW00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : x64Isa.Hints := _decH #[
  "86D160406040C00411001E0010208058026037041A20390kW5000e00aW00X//gV00004234500"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : x64Isa.Hints := _decH #["2533301020260XQ00000G0/V00001200"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : x64Isa.Hints := _decH #[
  "4460503311001C0010202031020290y200080e00//F000022300"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : x64Isa.Hints := _decH #[
  "A85150C0E0000432704043001600100356488B030002356488B030001060380260970XtWX7000eaWWbY80o",
  "WW00dlt//nxF000022300"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : x64Isa.Hints := _decH #[
  "6300201012E0C01040360270e000050mG0//H000022300"]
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
  "A3505061606150602000220016001000000001020960XW00aWWA0ooW50a00Z+ex/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : x64Isa.Hints := _decH #[
  "R4E0E1F1J0A0A0916000705060008082J01050F020100011J1F010E3001A0010184N5CG99EK7DJBFFA0800",
  "0264N5CG99EK7DJ1160107040460279232102069C43193061226002291F20590XWWWX90eWXYWW00aWWnaW0",
  "0YW00Z//ht/+jp/V0003623450B00"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : x64Isa.Hints := _decH #[
  "X0460E0519091B131D000600070606050F0008080A1301050B020100011321080A3001C00103A4J5C9E6AD",
  "9N7H3JDFBP60A000284J5C9E6AD9N7H3JD1180105060560270B1V631832C30612260142812C2E20090YWWW",
  "eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70003623450B00"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : x64Isa.Hints := _decH #[
  "N400516061B0B05050507031703150604070315060505053001600100000000000000000aG080XgWaWWrW5",
  "000/yZts/+X/L0000000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_lcnf_string_pos_op : x64Isa.Hints := _decH #[
  "ZC610105050505050515030205260606040615030026061602060406190209040902230303050213030305",
  "0920030A1C023C0E0211180A2600060506150C0007160606050C0C063B0B14000154074407440744070600",
  "02540706021734042707040D0058140D01020435030007B0016001000000000000000B24867269202044Y3",
  "MY0LY4A4N1E401005Y3MY0LY4A4NY192EC502053ZBB73481C301003ZBB734N276302024ZBB734NZF127640",
  "2033aN6ZBBaLC0300004aN6ZBBaLC732D14020902097YK631830932102029B226112029XA2321XD431A308",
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
  "D3E0E0A046F0F1C0225161533154001600100248591C2010044L5M8E9A29C40202026C0020602047423011",
  "231412009020B9A22410oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V0002623450B00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : x64Isa.Hints := _decH #[
  "O354808081E00091C152119151101012C15310101081E1C154001J0010024F5A2E92020024F5A3E9C20303",
  "4QJ4F5AR92CE4020204057001N20B90bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW2000ll//l/x/tv/R00006",
  "23450B00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : x64Isa.Hints := _decH #[
  "X5390014160616060006000B04260626062606260626062606260626060300122606260603024001E00102",
  "49E4A5C79134010249E4A5C79134010059E4A5C79KB135010204027051420390imWXpZcciimWWam10mWXYW",
  "WWWWWWWaaWY00eWWnWWWWWWWXYYWX40qWWYmbWgWqWXWeW00/d/+y///////zvx/zN00004234500"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : x64Isa.Hints := _decH #[
  "D3520071615451C1C15392E1C154001A0010024J5F172010024J5F276202033HA4J5F2CE30202040070B1G",
  "20590qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR0000623450B00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : x64Isa.Hints := _decH #[
  "83604093E34292E342001C0010124J5F2A320203040070B1C2029F20290bXmYmy10XWWWWWW80mWWeWW40mW",
  "We00+///l//N0000623450B00"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : x64Isa.Hints := _decH #[
  "L450E0015000415070304010300071008C30002330240016001033B69E6C0300053B69E6C13301014B69E6",
  "CQ8134010506026037041R230902290X82309022900iWdkzmeWWXWW10aWgWWWXWaaafW00YWbWWWWmYYYaqI",
  "0aWZcimWXWWWW00/v/m///+/uvxssR0001323400"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : x64Isa.Hints := _decH #[
  "Z73417073409350706041500200B464646460300024603020A7E260B0D0B070D0D070B0B0606070B0B0706",
  "0D0B0412160608240935090B04240D35090B040426161400031D1D1D0D1D1D0D1D1D0D1D1B001213131B02",
  "29052C070606041124270608080B01110104I001E0010124F51192010024F51276202044N9QC4F51040000",
  "4N94F51QC13401015N94F51QCTB135010334FQCXT119301004XT1XSAQC4F289402006Y194FQCXT1Y08XSA1",
  "6601006Y19Y08XT1XSAQC4F2B36020144FQCXT1XSA286402015Z184FQCXT1XSA29B502066ZRE4FQCXT1ZO9",
  "ZS61B601026ZRE4FQCXT1ZO9ZS61B601007ZRE4FQCXT1ZO9ZS6a031B701042b294F1C201003b294F2Y0ivp",
  "civpcivpcDD26C302012bDE2Y0ivpcivpcivpcDD21C2020E02001P2307020292227012270XC2079Y923070",
  "20398227012270XF230702039G2039I20396YO363F6ZD3D356eWmWmWWaWYmWXeqgbWWeeWdWWZmWmWWWWiiW",
  "ZmWldpvuaWWyY90mWWWmWWXWWemWWWWXXWWqWaaWYWaeWWWWWYWXeWWWWWmWmWm00eWXWeaWWmWaeWWWWWmmWg",
  "WYYWXWYaWWWWWXWWqWWWWWeqeWe20XaWWWWWWWeWWaYXWmWWWWXWWWmXWWqZWaWWWWWXWmeWWWWaW00Z/l/z/l",
  "t/+l/td////+k//glxwdz/xt/////y/+Z/////kdf/lR000152345000"]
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
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 296),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 280),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 312),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 248),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 296),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 168),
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
