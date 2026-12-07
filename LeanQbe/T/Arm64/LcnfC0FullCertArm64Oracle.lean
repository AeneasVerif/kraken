module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X16)), (XRegOrSp.reg (XReg.X7))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.ge), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X27))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.le), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_lcnf_alloc : armIsa.Hints := _decH #[
  "XO200101020302040305360716051605160808170308060609060906060306080503080606090609061303",
  "06061603030603010603030A0609500180010224A81182010124A8113201003C44A81283302033G34A8103",
  "000102001O260656O61656163626461636163626761626161616161616YWWWWWWWWYXWnWW00mWWWWWWWWWW",
  "XWWWaWWW00eWWWWWoXWWoWmWaYaYaH0eWaWeWWWWWWWW40X/W////+hz/+h+//txtxsD0000000"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : armIsa.Hints := _decH #[
  "XE350106070707070106160600060616000606010116000606061600060625020001021108260106010306",
  "060A030330000000124A53162010B14A010000GE63636660636560676E6761646161616YaeWaWmXWXWYWW1",
  "000YbeYWaWaWmYr20eWWWWeXmemYWeW00d/////xnlx/t/t+luXR0000000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : armIsa.Hints := _decH #[
  "XE2A0606150A0B0A0C0714230A060707020A0A0A1A1A0A0A2D05411706090E08070006090206090E060907",
  "2F06091550000000234GCBEC1F301005H44GCBK3EC2AD5020244GCBECK31F4010064GCBK3X3AECX5D2F660",
  "20102023G0616461656B68616A656466646169606cWWWWWWYuWfWWcWWG0eaWYWmaWYWWWWWWWWW00aYWnWfY",
  "gXaWmWWgWYX00YWWWWWWWeXWYWYWW00ltv+y/avXyt+//mZ/xzV00004456200"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : armIsa.Hints := _decH #[
  "XC350617060D0606060E060H0715082I0403070702040404141404042I0543170609081506090808080721",
  "060940000000344AGEIHCD11401016M84AGEIHCDPI2436020264AGEX84IHCDXAI21660200F761616161686",
  "B68616A68646266606XmWWmXiWamWZWWWWH0aWWW00maWfWoWeWWbWYaWX20mWWWWaWmXWXWWWW00d+lt/b+h/",
  "l/uX/xt/zR0000000"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : armIsa.Hints := _decH #[
  "XI410401010006000808180828160425000548484848060800094806090E0D0705381706090I0405060902",
  "06090I060900020E624HA4I53B104000044I53B1HA164010044I53B1HA16401061HA0100014HA53XUEXVD0",
  "400005HA53XUEXVDB1165010D02073BC36730132035833934A022A44221022293022853220212276422760",
  "227602276YT231302231E26162636XF606C656C686664616A6sWWXuWZvy+kWXncWW10oaXWeWmWWXWWmWWWW",
  "WWaWWWW00fYWoamfWbWmWgWWWWWYoWWWf00YWWWWXWeaYWWWYWfW80l/bv+folb/r+l/X/////uh///bV00070",
  "00"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : armIsa.Hints := _decH #[
  "O2703000606020116061606051006001606067601000946093001A001022DA7316201002DA731120103843",
  "103010221132210756I64616F606B6kWXgreWWmaW00aWaWWWWWaaWW00YWYmWWWXYYWW40cWeWWXmmWemG0Zv",
  "/ul///yxx/vL0002000"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : armIsa.Hints := _decH #[
  "B370106080J0701080808011000000002E60610Xe40q20bWW00Z/+dR0000000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : armIsa.Hints := _decH #[
  "626060101070900206160000YG000XwV0000000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : armIsa.Hints := _decH #[
  "8250A2605150623052001A001021411A101010200323696XmXG0YW20aXa10mWG0dtztT0000000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : armIsa.Hints := _decH #[
  "J35010001001408040I4I4I44010800094801093000000013664A5311301003664A5311301006865606K60",
  "6C6dWWldpuWW00aWYWWWWWWY20YWXeWWWWWn10aXWmeWe00Xv/yd////+jT0000000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : armIsa.Hints := _decH #[
  "C2500060016067601000936093000000012534A16201002534A112010057656F606A6uWbgrWW00eWmWWWWX",
  "20aWgWWWWeH0eXWWWaa00Zp/X////cT0000000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : armIsa.Hints := _decH #[
  "747070602060611200160010135K7A4L0300060432331152211623030209302329022921E600eG0aA0XW00",
  "l/tB0003000"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : armIsa.Hints := _decH #[
  "G57070107020101010201011503030303200110010146L8A5M4K040009063313133295229202213E230304",
  "003213223100220142310022013C6C65600aXWG0eYWqA0miW00X//lx+tB0004000"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a00ZlR0000000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a00ZlR0000000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : armIsa.Hints := _decH #[
  "63516060A0A071001A0010272309022901669040XW2000Xz/R0001000"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : armIsa.Hints := _decH #[
  "G350606150616060A060A0A070N06060A1001A00104923192230902290022312B686f1040aWW20XWeWG0Zm",
  "d/xR0002000"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : armIsa.Hints := _decH #[
  "C3504211802091506211802092001A001032534A1420100236D6YuWbG0XWW20XeWom1000dyl+u/T0000000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : armIsa.Hints := _decH #[
  "262091001A0010306330329313023030400323000000K000X+70004000"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : armIsa.Hints := _decH #[
  "D590305292I192D1I0E24093A0340288A31E2010064A5H88A366712E46020184A5H88A3D4CE66711I80101",
  "966714A5H88A3D4IICE1D90101020B12O686XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL0000000"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : armIsa.Hints := _decH #[
  "D35231101080044040811093A033001A00101266531820100366534A28130200356F686cWpWWC0eWWW20aW",
  "YW10YWWWW40l/p/x/T0000000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : armIsa.Hints := _decH #[
  "E570I05041I0D005E091I1E0D14094001A00101666714A8853AI1460101566714A88532D450201866714A8",
  "853J4MEID1I801001R6XYZWW00mWmWWG0eWeXW9000/d/lz/D0000000"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : armIsa.Hints := _decH #[
  "A370101080054040811092001A00101366534A281302001G6pW00eWW00aWX1000lp/zT0000000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : armIsa.Hints := _decH #[
  "Q53070708080O052D1P0D4E0E0H1Q0Q0E0Q000I0I0E0I04092R094001A001028EO8A4S935TD871661R8010",
  "19EO8A4S935TD87166HR1I90100BEO8A4S935THRD871LDKP662I4B0207060C10D303A0C32334D35133C300",
  "319022C31220022232562D4215291E17066696D6160666mWXcXWW00eYWWWWWW00aXWWWWWmK0Y00/pyul//+",
  "+N0006000"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : armIsa.Hints := _decH #[
  "Y1620O090D040O0Q0510192D192E1H0P0D0D0H0D0D0H092E192H1P0R0E0E0E2H092E192H1P0R0E0E0E2H09",
  "2E192H1P0R0E0E0E2I0D0019292D192E1H0P0D0D0D2I09E001A00100853669AFOE4GQ71881I80100853669",
  "AFOE4GQ71881I80100853669AFOE4GQ71881I80102953669AFOKIE4GQ71881D90101A53669AFOKIE4GQ718",
  "8PD1EA0101B53669AFOKIX5DE4GQ7188X6H1EB0101B53669AFOKIX5DE4GQ7188XBE1HB0101B53669AFOKIX",
  "5DE4GQ7188XOH1EB0101B53669AFOKIX5DE4GQ7188XTE1HB0101B53669AFOKIX5DE4GQ7188YAH1EB0101B7",
  "18853669AFOKIX5DE4GQYFE1HB0103953669AFOZ2IE4GQ71881D90101A718853669AFOZ2IE4GQZ7D1EA010",
  "104073038CT65616E676E676E67606N676cWiZWWWuXmiZWcXmiWucWWZWuWW00YWWXWeemWWaXWWWmaWWYWmW",
  "WeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00YWaXWWaeWmaXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//",
  "z/l//tzvqH0000000"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : armIsa.Hints := _decH #[
  "L57070H0D0Q0Q060D004I1E0D0D04091323160603233001A0010248B5F636L1D4010088B5F636LBHEQ714A",
  "2D4802070832905A04101914313300022002223102212S22122221285626F64636361636ZWZWWsWW00YWWW",
  "W00XWWaW90XYXWXWWa00d///y//t/D000324500"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : armIsa.Hints := _decH #[
  "L5U0307080H0H002I1I0E0E1I0I0E0I09363606160Q3001A0010258AA3714Q6605000078AA3714Q66C8EH2",
  "D470202040E303AX84313301726261666767696kyWaeW00mWWW00eWWe90mdiWmWY00X////d//lD0002000"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : armIsa.Hints := _decH #[
  "X9670707070A03060A0V0X01X12X22B0D0D4I010D0D0409151J0506010602060G054114010D0I09010G052",
  "590000000265X34X48X59F6X67C0600027JX04X48X59F6X67CIV1X3701009LX1JX04X48X59F6X67CIVKX31",
  "G90100AJX0OX2LX14X48X5KX39F6X67CIV2GBA0200CRBJX0OX2LX14X48X5KX3PGIV9F6X67C1DC0100CPGRB",
  "JX0OX2LX14X48X5KX39F6X67CIV2D4C0202CRBJX0OX2LX14X48X5KX3PG7C9F6X6IV0C0003CRBJX0OX2LX14",
  "X48X5KX3PG7C9F6X6IV2DIC02030A0480FA0600G90H142303J22305M64616A6X26XWWYuWWWWWWuWuWWW00e",
  "YWWWmWYWaWWWWWWf00aXYWWeWXfYWWWWWWaL0eWWYWWWWYeeWWWW00ltzv/xklzjv///+//sL0001B4562GIJK",
  "HLF00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : armIsa.Hints := _decH #[
  "S370707170B10030V030X007020V090C0C0X20X20X60X615550A022B0511023001A0010864X3IX0SX6OCLV",
  "QX23BGF6030184X3IX0SX6OCLVX2FQX2X0B1G80103060590410H3XC2023C20437D616961616B6B6aWWWWWY",
  "00XWWWWWWWWW00mmaeaWaqYaL0eWYWWgmWWW00//+k/plt/stxs5000094562GIJKH00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : armIsa.Hints := _decH #[
  "J500007070707090F031C0C0X20X20F0X6254X715153001A0010254X46B8A5K7F05000454X4IGKCOX6MX22",
  "BF502090631130305902043J202362043A2053F20430209322043020933M6161600XWaWWWWWWa00mYXWmWX",
  "eoK0XgWWW00//+/xz+//nkwN000264562GI00"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : armIsa.Hints := _decH #[
  "XF4720000804041303080827070707070707071X80A1X70A170A071X70404371X7040417073X85517000A2",
  "60626070606060A1001A0010U023291637031135304333013040A32136234A04303213143312A41236A043",
  "2309304003211U23400208312292022A602318823400208312292022A65229242093323400208322093320",
  "936235362303020130223002319886162616X56D6X6675l///////////VmWWWWWWWWWWWWWWWWW00YWWWWWW",
  "WWWWWWWWWWWW00XfWWeXeWoWXaWWbgreWYH0XmXWWWWWWWYWWaWWWWWWWqm00ul/yj//lzl+x/zszxmWWl/wT0",
  "008000"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : armIsa.Hints := _decH #[
  "YM47070707072000090I040I0I180804042337170104010000080800030303280835170103011000030328",
  "08370100060606060A1513030A17330A0A030A0A0A06070A0A0A0A0A02260A151A0A051606100A0A0A0A07",
  "0A2001A0010K171161010VA8333321310309043430A3040832A482368063530732A4122861436834A02303",
  "040A3212120933633330931002013222013231812340A401332102093022120230A02093F8340311333309",
  "040132916401332102083022120230A02093N230952290I230912290LI60606261626D64606360636G6663",
  "6O6861676T5l///////////V06aYeaWWWZmamWaWWWWoWWWWWaWWWWWW00XWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WW20mmWmWWWaXWWeWWgXaWWWnefWWWWqgL0uWeXWXmcfmWWyWWnWWWWYciWWWWqmWW00Xqd++/+ud//tzyZl//",
  "Zzt//+jlj///utW10007000"]
@[expose] def ext_lcnf_nat_bits : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_nat_slow : armIsa.Hints := _decH #[
  "845021700021707073001A0010044A53667104000344A536671040000000oWI0befe9000l/mlbl50000000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : armIsa.Hints := _decH #[
  "XH370707071700260107071703032510011126030216061A0A0A150A0A170A060J0A0J0X7060A0X7030301",
  "012303250602260A2001A0010C24A6602000J8632331130902003440A333A0200312211G43233090201322",
  "3110229002333023137230142210X0430031102211122905229082309122907G686B6166696S6YWfWmWWWX",
  "XWeWWWYWWWWW00nWWWWamWWWWWWWWWWWWX00emWWWYeWYWWaWXaWWqYoL0mWWWXWmWmmcWWWWWXWWWW00d/k//",
  "/tvjxx//p/zty+duu10004000"]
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

@[expose] def hint_lcnf_int_addsub_cmp : armIsa.Hints := _decH #[
  "XB600009030A03031F0F0A0A21060F0307070515030A050A0A170X7030X80A070A070A050404070C070707",
  "170N3001A0010294MJKQFP6HBO1LX9R35C09000215C1A1010F083403293330610204392303020531223014",
  "35331402043020139230902290X0430932052003220032230902003886060626163616U600aWWWW00XfgWW",
  "WaWYqWWWK0aWWWXWWWqm00l//yjgpxgtawd//uN0006345600"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_int_muldiv : armIsa.Hints := _decH #[
  "XD60000903060103031F03230F0F0A07070606060B0B1X7470707070745051317030317011703031707170",
  "70B0B133001A00104A4XAUXBOX9QXCV6VLX1BKX4PF5XD2C3A020664XAUXBX6COFOX9QXC06000R083503193",
  "61343020430205392329020631430133402043223541229632202143892030232914373311420630401329",
  "2142112920223652235420035224564003237322374224534245237F22921237306003245237A861606263",
  "616560616XV60000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zlnvxp+x/rW/x/h//uN000934560", "0"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_int_op : armIsa.Hints := _decH #[
  "F4707070707070707000217070707072001A0010844A53667104000000000bgmorgL000Z/////mW+gWW100",
  "00000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : armIsa.Hints := _decH #[
  "7151706030502061000000001F680fX20amH000lokT0000000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : armIsa.Hints := _decH #[
  "825170106070002011000000002868680XaX20omH000d+ekT0000000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : armIsa.Hints := _decH #[
  "G350100010028383838110800092811093000000013664A5311301003664A531130100486N606B6gWXjjje",
  "W00aWaWWWWWY20YWYmWWWWn10eWWWWe00Xv/ul///+jT0000000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : armIsa.Hints := _decH #[
  "K4E0D050A020A0804020900241I020908090A020A3001A00103353718E030000653718E9D664A18601001Q",
  "6XeWW00eWWWW80aqWrW4000+/od+nzN0000000"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : armIsa.Hints := _decH #["001080M303101M30300000000030001000"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : armIsa.Hints := _decH #[
  "4300901010364309311222111229024606Xe000050G0//H0002000"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : armIsa.Hints := _decH #[
  "P330B13160707020507020000060006000600002A060700020A4001C0010084A4L5F7K8BA3C66108000364",
  "A4L5F7K8BA316601081TC010006040090412231132323X5230102063A2231516V6C60696K0XaWWWYWWaWa0",
  "0omYWnXgoYo0000l+e/x+jiWxwxV0003345600"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : armIsa.Hints := _decH #[
  "3130A071001A00105020930231132329023030423021110600804000/N0003000"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : armIsa.Hints := _decH #["335030300010000040XJ0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : armIsa.Hints := _decH #[
  "T36151111010001003818083818083818083818080108001938180801094001F0010148F4A537611401004",
  "8F4A5376114010048F4A53761140105263233013190404329142210B223202232AB656967676761606E616",
  "bmWWtYyhniWWq10eWXYWWWWWWWWmWG0aWWnWWWWWWWeeW80emWnYaenYaaXW00dp/+y///////dl/F00031400"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : armIsa.Hints := _decH #[
  "95A1508080506092A0A1001A001000cW50m00e00YWG0Z/gF0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : armIsa.Hints := _decH #[
  "864150I0I05060U311001A00104020N09430931N222N1022900cW5000e00YWG0d/gF0002000"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : armIsa.Hints := _decH #[
  "3532603020230942290176Q0000080/V0001000"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : armIsa.Hints := _decH #[
  "J4718140705060117060701070A070A070A070A2001A00101553A8C47166050002F2301422102D606K0a20",
  "o1000Xnnh+xT0001000"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_r2_alloc_array : armIsa.Hints := _decH #[
  "43009010103643093112221112290156Xe000050G0//H0002000"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : armIsa.Hints := _decH #[
  "S360G1F1607070205070200000600060006000043053A16090700020A7001C0010084A4XA5B7M8GAFC6630",
  "8000365B4A4XA7M8GAF16601085TC4XA5B7M8G0500007X035B4XA7M8GAFTC16701019X035B4XA7M8GAFX26",
  "X5ATC0900021TC010007040510194233912343X62063B632130931306212290231F2233416V6S6C6XWucWW",
  "WWWWWWK0fWmWWWWWYWWaWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV00054456200"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : armIsa.Hints := _decH #["335030300010000040XJ0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : armIsa.Hints := _decH #[
  "C542I051501093A0707003A072001A0010125A94020007060M303101MK2303022303230302230923030223",
  "0106dWWZmY60XWWmmae00meeeYaG0YWWXWW00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : armIsa.Hints := _decH #[
  "864150I0I05060U431001A00108040N30319632N3303093229002203023130223102313022310kW5000e00",
  "aWG0X//gF0004000"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : armIsa.Hints := _decH #[
  "25333020230952290176XQ00000G0/V0001000"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : armIsa.Hints := _decH #[
  "4430701331001A0010304093319A230302230156y200080e00//F0002000"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : armIsa.Hints := _decH #[
  "B63171706010U0U432805053001A0010035A448803000235A448803000404083031D431030932290222010",
  "XtWX5000eaWWbY80oWW00dlt//nxF0002000"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : armIsa.Hints := _decH #[
  "630020101260303643013192229102210156e000050mG0//H0002000"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : armIsa.Hints := _decH #[
  "6400U0008082804863093203112229022211122023660636jfW0000L0aWY00l//+10003000"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : armIsa.Hints := _decH #["612030203020300000000000Y10000000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : armIsa.Hints := _decH #[
  "X322020206060606160606061606060613030306060616060606130303060606130303031001A00100H761",
  "6361636162616463616261646261626mWmeWeaYW0000L0XWWmmWeaY00l/////////+10000000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : armIsa.Hints := _decH #[
  "K3U1A0A170107010300060A00030703070A03000A1001A0010058626062676X4000o10eWWW00+jgchT0000",
  "000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : armIsa.Hints := _decH #[
  "XI3U010A0A1708070807080703001303160611010A0A03030A060601060A0300130316060A0A03030A060A",
  "030013030A0A030A1001A0010102003G2656262636C616261636961626266616mWWoWWWfaWWX00aWWWmWWW",
  "XYWW00YWWWeWWWWnao10XXWWaWmWWeWW00//v///d///+iohT0000000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : armIsa.Hints := _decH #["230080012600001000XT0000000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : armIsa.Hints := _decH #[
  "A3707061A0A17060200021001A00100156XW00aWWA0ooW50a00X+ex/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : armIsa.Hints := _decH #[
  "R4B0B141108080C1300060703000A0A2A03070402030003111A030A3001F0010184X95FGC9BK6DMB4F8080",
  "00264X95FGC9BK6DM136010E040690419833035332831A02093322A1122821228244341309122900221402",
  "203C2203123031231302231E2656061626363606462696160616XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+",
  "jp/V0006345600"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : armIsa.Hints := _decH #[
  "X1430B071C0C181114000300060I0I070D000A0A0G1103070802030003111A030A0G3001F00103A4XA5F9B",
  "6GDCN6H1J4F8PI0A000284XA5F9B6GDCN6H1J4138010904029041M23438831032833N30912290022N30420",
  "1282E23031231302231F768626163636060646269616061606eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//",
  "wz//vtmbf700054456200"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : armIsa.Hints := _decH #[
  "N40071808140407070706011601170A050601170A0707071001A0010086626760626066606aG080XgWaWWr",
  "W5000dyZts/+X/L0000000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_pos_op : armIsa.Hints := _decH #[
  "XR6B0B070707070707170F02072A0A0A050A170F0U2A0A130203050F130203050B00030G1A093F0C09131A",
  "0F2A0U0A070A170C0U061A0A0A170F0U063001A0010C4XJKXBFXKG4L1C401005XJKXBX4XKG4LXHB2CF5020",
  "602040XV431132342304522401229112053D26P6X1606165606461606H616C6aWWaXWWWWWWmecXWXmYWW10",
  "mWWWWWWWWWWWXW00YeWYeWWWeYXWWWWoWWbagr80ZWWYWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF",
  "00034456200"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : armIsa.Hints := _decH #[
  "D3B0B0G056X60X61F09271A1733174001A0010024V5X01F2010044V5X08B9G2CF4020202AF00203040K10J",
  "3820G3020I332606E6oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V000084562GIJK00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : armIsa.Hints := _decH #[
  "O374A0A0A1B000C1F17231C171303032F173303030A1B1F174001X20010024X65G2BC2020024X65G3BCF20",
  "3034QX24X65GRC2FB40202040210G3N20I39861626861686C60616bWebXXWYmX10mWWWWWWeWW00eWWeWYWa",
  "YW20XWWaWWWWa00ll//l/x/tv/R000064562GI00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : armIsa.Hints := _decH #[
  "X43600151101110100010028082808280828082808280828082808010800192808280801094001F0010249",
  "F4A5376114010049F4A5376114010049F4A53761140105463233013190404329142210C2232022324K6X76",
  "06H6XoWWZcciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp//////",
  "/vx/zN00031400"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : armIsa.Hints := _decH #[
  "D3720061317471F1F173C2B1F174001G0010024X25X6162010024X25X6263202033HG4X25X62FB30202040",
  "G10I3G2023276X16qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR000064562GI00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : armIsa.Hints := _decH #[
  "83A050B3F352B2F352001A0010124X65G2C620204040210G3C2063M230302230266G6bXmYmy10XWWWWWW80",
  "mWWeWW40mWWe00+///l//N000154562G00"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : armIsa.Hints := _decH #[
  "M470300170005170408050I080U041005C108000931094001A001033BA93660300053BA936611301003BA9",
  "36611301090200356330319321022123229102291F230306230212291XB2303022306O60646P606A6ZWWzx",
  "sWeWWXWW10XWYWWWWWWaaafW00mXeWWWYmYYYaqI0XWaivoWWXWWWW00d+lyd///u/uvxssR0004000"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : armIsa.Hints := _decH #[
  "ZB351B0B350128070B06051700200546464646010600094601090H451A1415001616160616160616160616",
  "18060019161618092D28040I040E0I0I0E040408080E04040E080I040519180801250628070B080525042I",
  "070B080523072F010808051A25210A08080403130305H001B0010124C531B2010024C532B6202044NB4CQF",
  "530400004NB4C53QF11401004NB4C53QF11401055XU3XUX4XTHQF4C21B502017Y5B4CQFXU3XUX4Y01Y6418",
  "701007Y5B4CQFXU3XUX4Y01Y6418701007Y5B4CQFXU3XUX4Y01Y6418701057Y1B4CQFXU3XUX4Y01XTH1870",
  "1008Y1BY01XU3XUX4XTHQF4C2Y0AA2468020154CQFXU3XUX4XTH21B502016a914CQFXU3XUX4XTH2B860205",
  "2b134C1F201002b134C28F202011bCB23F1020J02063P230102043422100221002210XC232B04303013022",
  "B252310040532018221002210ZF230102053F23010205332210E2053X0B6XE606C6D616A64606460646064",
  "606A64676961646B6061646D6K66666361606aWeWeWWYWXmWZWXWWWWWuWbWWXeqgbWWmnWWyWXy+ldWaWWiY",
  "90eWWWeWWWWYWWaWemWWWWYWWnWWWWWWYWeWmWeWWWWWWWWmWm00aWWmaYWXWXYWYWaeWWWWXWWemWWWWXXWaW",
  "eWbWWWWWXeqeWe20oWWWWWWWmWXWYWXecaeWWmWeaYXWmWWWWWWWmaYXWWWWWaW00X/t/+/tx/zdzwlx/tl///",
  "/y//kl////yz/t/d/m/////ykdf/lR0mWXWWWWWWWWWWWYWmWWWWWWWWWWWWWWWWWWWWWWWWWWWWW003345600"]
@[expose] def ext_lcnf_nat_to_str : List (SigEntry × Nat) :=
  [(("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_lcnf_alloc, hint_lcnf_free_obj,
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
   (("lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64]), 16),
   (("lcnf_ba_push", [i64, i64, i64], [i64]), 176),
   (("lcnf_ba_set", [i64, i64, i64, i64, i64], [i64]), 192),
   (("lcnf_ba_get", [i64, i64, i64, i64], [i64]), 0),
   (("lcnf_ba_mk", [i64, i64], [i64]), 176),
   (("lcnf_ba_mk_empty", [i64, i64], [i64]), 112),
   (("lcnf_ba_empty", [i64], [i64]), 128),
   (("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_oob", [i64, i64], [i64]), 16),
   (("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 272),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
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

end LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle
