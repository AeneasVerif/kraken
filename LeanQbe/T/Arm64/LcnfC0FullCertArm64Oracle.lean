module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X12)),
  (XRegOrSp.reg (XReg.X16)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_lcnf_alloc : armIsa.Hints := _decH #[
  "XN200101020302040305160726051807380513080808060303090309030826050306080809080908140308",
  "081308080308010301010A0309600160010224A81162010124A8102000034A81C4236302003C4814A13301",
  "043Q64A8103000102001N260656U616261636264656163626761626161616161616mWWZWWWWaYXXWmW00aW",
  "WWWWWWWWWWWWWWeWaW00YWWWWWameWamWWeaaYYaH0YWXWYWWWWWWWWW40lud////o/l/o///lttxxsD000000", "0"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : armIsa.Hints := _decH #[
  "XC35030107070707030111010001011100010103031100010101110001012502000302130821280601010A",
  "060630000000124A56112010B14A010000FE63636660636560676E67666161616waeWaWmXWXWYWW1000Ybe",
  "YWaWaWmYr20eWWWaeXmemYWeW10d/////xnlx/t/t+luXR0000000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : armIsa.Hints := _decH #[
  "XE2A0101150A0B0A0C071D2E08060707080802081818080824054A1701090F06070001090201090F010907",
  "2D01091550000000234GCBEC1D301005HD4GCBKEEC2845020244GCBECKE1D4010074GCBKEX38ECX542Y0YW",
  "WWWW0H2D17020102023G0616461656A69616A656466646169606cWWWWWWYuWfWWcWWG0eaWYWmaWYWWWWWWW",
  "WW00aYWnWfYgXaWmWWgWYX00YWWWWWWYeXWXWYWWG0ltv+y/avXyt+//tZ/xzV00004452600"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : armIsa.Hints := _decH #[
  "XF350117010E0101010I010J07132F0406070704040204141404042F050546170109050815010905080808",
  "072301090540000000344AGIIJCE13401006L34AGIIJCEOF2466020264AGIX74IJCEX9F23160200F761616",
  "161656A69616D6B676266606ZWWWaWXiWWoWWiWWWH0gWWWqWbWWeWWWWWWWW00bWeWgeYoWbWWWqWaWX20XWW",
  "WaWXaWYWYWaWWWH0Z/m/l/flwh/r//kd/t/zR0000000"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : armIsa.Hints := _decH #[
  "XM4D0A0D0D000C000K0K1K0K261C0A060F05000E4303181A2A2A0100094301090E0F07080536170A090301",
  "050A09020A09030A0900020E624H44G5BBD04000064G5BBDQ6RFH4116010274G5BBDQ6RFUEH411701031H4",
  "0100014H45BXPEXQF0400007H45BXPEXQFBDXS82Y0X/////VH1A7010606060041023B23130207382231Z42",
  "30702270J26162636C606666616B6C65626A686664616A6hWWWkWXpbZmWXcWW10fYWmaWeWWWeWbWWWWXaWW",
  "WW00anWfYeamYeaWYmWWWWoWWWf00fWWWWWWWWWWWYWfW80d/oy/avdo/xlp/ul///+h///bV000254526800"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : armIsa.Hints := _decH #[
  "O270B000606020116061606051006000805218300092613094001A001021DA0100002DA7B13201023DA7BO",
  "81330103020417230002210756I63656G68626YmWrgreWWmaW00XWXeWWWWYaaWW00mWqWWWWnYYWW40XmWWW",
  "WuWmWemG0X+l+Z///+yxx/vL00011400"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : armIsa.Hints := _decH #[
  "B370301080L0703080808031000000002E60610Xe40q20dWW10Z/+dR0000000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : armIsa.Hints := _decH #[
  "621010303070900206160000YG000XwV0000000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : armIsa.Hints := _decH #[
  "925012A05051A260505200110010214311101010209323696XmXG0XWWW20qWq10mWG0X+t+tT0000000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : armIsa.Hints := _decH #[
  "U35030004000208040F0M03040M0M030M0J0523080F1E1I13340M094304094000000013614A56143010536",
  "14A560300024614A56NJ1440100B866616360656565606E6C6ZmWrbemWWWWWW00YWXeWWWWWWmmfY20XWWqW",
  "WWXWoeean10eaWWW00y/+Z///z+hZdojT0000000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : armIsa.Hints := _decH #[
  "C25000100080521730009330940000000100000002564A13201023564AA813301005763656F6A6cWYrgoWW",
  "00YWbWWWWWn20XWYmWWWaeH0YWWWWYWa00Xy/ul///tcT0000000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : armIsa.Hints := _decH #[
  "747070602060G1A2001G0010135D7B4G0300030605101002302043C20231E600eG0aA0XW00l/tB00003452",
  "00"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : armIsa.Hints := _decH #[
  "G57070107020B0B0B02010B150A0A0A0A2001B0010146G8D5C4B0400030802006101904302053L20433C6C",
  "65600aXWG0eYWqA0miW00X//lx+tB00004452600"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a10ZlR0000000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a10ZlR0000000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : armIsa.Hints := _decH #[
  "63511010A0A071001A0010272300022001669040XW2010Xz/R0001000"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : armIsa.Hints := _decH #[
  "G350101150311010A010A0A070N01010A1001A00103C430031902200022312B686f1040aWW20XWeXH0Zmd/",
  "xR0002000"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : armIsa.Hints := _decH #[
  "D350123180209051123180209055001A001000000000000000000000032564A1120100236D6YuWbG0eWWWW",
  "20beWgm1000l/ql/e/T0000000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : armIsa.Hints := _decH #[
  "262091001A00102060690200530204300000K000X+700004452600"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : armIsa.Hints := _decH #[
  "X5590O060O05340J0F0E0J000E1J1P0J002J1P0J00241F040P1I0929292F192E1F0P24093A0660661734A5",
  "Q88B62PI602007B6CO88614A5Q732PI70202288B61P2010064A5Q88B661732P46020184A5Q88B6XJ4XIP61",
  "731F80101961734A5Q88B6XJ4XOFXIP1E90101020A1736561626M6Q686XmccXmWXbfggWe00YWWmaWmWWWWW",
  "W00XWWeYaeWWWWWWG0mYYWmWWWWWWWW00X/y//lxtdWWWWl+P0000000"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : armIsa.Hints := _decH #[
  "D35261303040048080413093A063001A00101261561420100361564A24330200356F686cWpWWC0eWWW20aW",
  "YW10YWWWW40l/p/x/T0000000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : armIsa.Hints := _decH #[
  "X257020Q0Q0534080F0E08020E181P0802281P08022814080P1I09295F09181F0P1I095001A00101561734",
  "J8A562PI5020068A56CQ614J732PI60202561734J8A562PI50201861734J8A56XKIXNFXJP1880101040B30",
  "3C646561626M6L6emuWYgoqqWm00aWaWXWWWWWWW00YWYWemWWWWWX1000dv/x/kkWWWW/zH0000000"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : armIsa.Hints := _decH #[
  "A370303040058080413092001A00101361564A243302001G6pW00eWW00aWX1000lp/zT0000000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : armIsa.Hints := _decH #[
  "iD57070707061318140F0E0I0E0J0I000E0P0J000F0E0P000E001F0Q0O0I0Q1I0R0J0O0I0J0Q0S0P0O0Q0J",
  "0F0P0E0O0E0F0P000P001F0J0O0I0J1I0R0Q0O0I0J0Q0S0E0O0Q0E0F0J0P0O0F0E0J000J0011060E0I0613",
  "0I0Q0E030613080F0E030611030J08010613000300270707030F0E0D0Q054808040I00181I0I0J0I00042I",
  "0I0P0J0028080I0P001I000109294808040I001I0001092C00380308010101010R0S0524040I0I0J0I0P0E",
  "0Q0I0Q1I0I0O0J0I1P0J0P1J0J0Q0O0I1J0O0J14040P0Q041I0Q0I0P000P000F09294F0F0I0F0J1P0F0P0I",
  "000P00040921090O0101630E0I03081403031F0P0J0P040P0F0E000I0Q0109160601290D0B0106020R0338",
  "04040E0I00041I0I0J0E002E0E0I0J0028080E0I001I000F0M0944040F0E001E0008092H00064Q0F330808",
  "0I080J040P080P18080O0I081J0I0J1I0I0P0O081I0O0I13030J0P03180P080J000J000E0M094E0E0I0E0J",
  "1P0E0P0I000J0004092S09061E054808040F001F0003092Q0O00064J0803030E0403000E0044040F040E1I",
  "040I0F000E0003092P0906R001A00100000000258A4H56736105000258A56734H610500037568Aa7Da6Ea4",
  "3a5F4H2I1702008a7Da8Qa438A4Ha6Ea5F562I1802024a7D8A4H561I401007568Aa7Da6Ea43a5F4H2I1702",
  "0238A564H0300005a7D8A4H56c2C2GB50201Bc4Ga7D8A4H56c2Cc5BcERcD1c83c982PFB0200CcERcFSc83c",
  "D1c98c4Ga7D8A4H56c2Cc5B2PFC02027c4Ga7D8A4H56c2Cc5B1P70100Bc4Ga7D8A4H56c2Cc5BcERcD1c83c",
  "982P4B020348AeSO564H31JQ4030278Ag4Bg66g93g51g3Dg8R2IF702016g66g8Rg518Ag3Dg4B1E6010078A",
  "g4Bg66g93g51g3Dg8R2E87020278Ag3Dg4Bg66hUHg51g8R1S70101A8Ag3Dg4Bg66i2ShUHi6Fi5Qg51g8R2E",
  "JA02018g66g8Rg518Ag3Dg4Bi2ShUH1J80100A8Ag3Dg4Bg66i2ShUHi6Fi5Qg51g8R24JA02035g518Ag3Dg4",
  "Bg661F5010068Ag4Bg66kIEg51g3D2F3602027l5Og518Ag3Dg4Bg66l4Q1P701018l5Og518Ag3Dg4Bg66l9P",
  "l4Q1E80100Al5Og518Ag3Dg4Bg66l9Pl4QlD8lCJ23EA0201040D303CXCZ26060606B646F6G656661616160",
  "6065636T6J66656C6D6J63636K6F65636662636T6I66626G6564666K66626YWXZWWiWaWnmWXWWnmWXYaenW",
  "YcWaWnmWeqgaXWWYWWWXYZaWaWYcWWYaenYWWWWeYWeuWYbYmocWWWWnXXXYWWemWYaWXgW00XWeWWWWWWWmWW",
  "WmaWWWWWWWWWWWWWWmWWWWWWWWWWWWmWWWWWYWmWWWmWWWWWWWWWWWeWWYWWWWWWWWamWWWWWWWWWWWWWWWf00",
  "maWWWWWYWeWXWeYWWXaWWWWWWWWXWeWXaWWWWWXWWWeWWWWWXWeWWaeWWWWWWWeWWmaWWnWWWWWWaWoeWWWWWW",
  "WWWWWWWWWaL0aWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWXavXZWWWWWWWWWWWWWWWyWYWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWW00l+lp//y//x/alz/dv//zp////////z/alzoWWWW/zX//dl////y/d//td///////l/+/od",
  "+ymWWWX/t+hl///////////yZ//sL00004452600"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : armIsa.Hints := _decH #[
  "J6206090F0Q060405292E192I1J0P0E0E0E2F094001A0010085O619AF6EQG473881F8010195O619AF6JFEQ",
  "G473881E90101A73885O619AF6JFEQG4OE1IA0101080E10F303707F2Q676cWiZWW00YWWXWeW00XWWWmaa00",
  "YeaXWW00Xy//+/tqH0000000"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : armIsa.Hints := _decH #[
  "J5707030I180A0I004F1E0I0I04091B2B2A0B2B3001A0010238D5B6K1I3010078D5B6KB3E87G4C2I470201",
  "0A05C02908004106385626F64636361636ZYZWWsWa00YWWWW00XWWaW90XYXWXWWa00d///y//t/D00005452",
  "6800"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : armIsa.Hints := _decH #[
  "K5M06070I1J00440E0E14040E040908210121012P3001A0010258AA6734P6105000078AA6734P61CIEJ28F",
  "70202040G303CX843013139262616667646260686miuWaiY00mWWW00eWWe90mdiWmWY00X////d//lD00020",
  "00"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : armIsa.Hints := _decH #[
  "jO67070207070A06010A0T2S0B07074F1E0F0I16091600000F052671000931090002160M010M0M060M0J26",
  "010F1E1I16380M0946080905070S0F2F0E0F0S0S100F0F0F0F0F0I0E0E0E0J0I0F0F0I0E0E0E0I0D0F0D07",
  "0D0D2E0F0F000F0E050M07070J4E1P0C0C0F091I0A0I004F1E0I0I0A0900021F0M0E0M0M0F0M0O2F0E0J1P",
  "1Q1F3I0M094E0I0900021A0M0F0M0M0A0M0Q2A0F0I1J1P1A3E0M094A0E091A2U0G0V1H1X00X1053X21K1F0",
  "M0E010E0001000A0I0F020E010F0M0A0E010F1A0I0E0207020F0M010I0J0E02070201012F4A0J0J0P0J001",
  "Q0Q0O0P001Q0Q0R0O001A0A0Q0R000Q000A0E0E021E0E021E0E021E0E0J0Q000A00294E0E0I0Q0J1P0P0E0",
  "I000Q000A0912010A0E0A000F4I0J0I0P0A050F0E150C170J002A0A0A0A11010A004F0A0A1F0F0A0F092A0",
  "A00020M0A0M0M0A0M0P2A010E1I1J1A3F0M094A0F0905000203010M0A030M0M0A0M0I2A01141F1E1A330M0",
  "9141A2309090A0003002A7100093109070F012E0E21230305062606130J0I0J000E00060I03020I06030M0",
  "I0E060E150E26230I0E0I0001000F0E03020E01030M0F0E0F01150D0D0D000P210F0E0E2J3J3F1I0009411",
  "I09190A0006002A7I00093I09XQ000000036738894614A560600029564ANB88739461JTMS09000254A9473",
  "88JT1I50100673JT8894614A2I66020144A9473X6I04000054A9473X6I88115010264A9473X6I88XAF1160",
  "1040000001373944A1830104373944A030002473944AY8J18401038564ANB88739461JT1S801029564ANB8",
  "873ZCS9461JT1D90101A564ANB8873ZCS9461JT2Y0XWWWWWWWWWWW0H1DA01048ZCSa7D889473NBJT561C80",
  "101A73JT885694aIJNB61ZCSa7D1CA0100B73JT885694aIJNB614AZCSa7D2CFB0201BaUC73JT885694aIJN",
  "B61ZCSa7D2IAB0202973JT88569461ZCSa7DNB090000A61947356884AJTZCSa7DNB1IA0104A61947356884",
  "AJTZCSa7DNB0A0002B61947356884AbOOJTZCSa7DNB1IB0103973JT88569461ZCSa7DNB1E90104973JT885",
  "69461ZCSa7DNB090002A73JT88569461cRQZCSa7DNB1EA01039dSH88dPG7394dQV56JTNB1Q90100E7394JT",
  "dUX0dOUZCSa7DdSH88NBdVX1dPGdQV563CX3FE0301I7394JTdUX0e1Ce2X3e4X2dOUZCSa7DdSHe6K88NBdVX",
  "1dPGdQV5611I0101L7394JTdUX0e1Ce2X3e4X2dOUZCSa7DdSHe6K88NBdVX1dPGdQV56eQ1eTAeRF0L0007K9",
  "4JTfGFdUX0fE1e1C73e2X3e4X2dOUZCSa7DdSHe6K88NBdVX1dPGdQV562QIK0200K73fGFfE194JTdUX0e1Ce",
  "2X3e4X2dOUZCSa7DdSHe6K88NBdVX1dPGdQV563IQEK0302K94JTe2X3e4X2dOUZCSa7DdSHe6K8873NBdVX1d",
  "PGdQV56fGFdUX0fE1e1C1QK0100K94JTfGFdUX0fE1e1C73e2X3e4X2dOUZCSa7DdSHe6K88NBdVX1dPGdQV56",
  "2QAK0202He2X3e4X27394JTdUX0dVX188dOUZCSa7DdSHe6KdPGdQV56NB11H0101IhR1e2X3e4X2dOUZCSa7D",
  "dSHe6K889473NBJTdVX1dPGdQV56dUX04FEAPI04036dPGdQV56iGQ88dSH0600019dPGdQV56iGQ88dSH94JT",
  "NB090000BdSH88dPG94JTNB73iIJdQV56iGQ2IEB02038dSH88dPG7394dQV56iGQ1F801048dSH88dPG7394d",
  "QV56iGQ0800029dSH88dPG7394jOPdQV56iGQ1F901034dQV56iGQ880400006dQV56iGQ88dPGdSH13601056",
  "dQV56iGQ88dPGdSH0600027dQV56iGQ88dPGdSHkTI1370103000000025688112010235688lR311301057mG",
  "F4ANB9488ZCSa7D2E670200AmO1mGF4ANB9488ZCSmMEa7DmS316A010259488ZCSa7D4A21650201273941I2",
  "01005735688944A1I501016735688944AoOP1I601030000000273941I2010237394pQ61I30101hP4130313",
  "ZVJ6J6C656F6A6D63656562606E6C6B6368616260616061606160626768696K6B63656562606E6C6B63656",
  "562606E6C64636061606661676161635106F6261696163646G6G6J676658960696L676J656562606E6C6E6",
  "360656562606F67616C63656F6A67606567696161635106B66616163510696161646260626J6E6763656F6",
  "A6uWgrgeWWWpmWpfquYWWWeWWZWXWWWXmcZWWiWbgraWWWcmWgoraWWWWWWXuWgoqeWWWWXmWnmXWiWWWWWWWW",
  "aiWWenWYaeeeWWWWWXWWWYmYnmXuWgoqeWWWmWXuWgoqeWWWmWWhWWWbmWWWWWWWWZWWWyWbfgaWWWeWWiWbgr",
  "aWWWasWZWWW00eWqWWWWYaeWXeWWWWWaWYWWWWWWWWWWYWWWaWgWWWWWWYWWqWWWWWWWWWXWWqWWWWWWWWWYWW",
  "WWWWWaYWYWnWWWXWWWWWWWWWYeWWYWWWWWWWWXWWqWWWWWWWWXWWaWWWWWWWWXWWWWmWWaWWWWWWWWWmmWgWWW",
  "WWWWYfaWgWWWWXaYWWfWWXa00aWgWWWWnYaWWqWWWWWYWXWWWWWaWWWWXWWYYWbWWWWenXWWgWWWWXammoemWg",
  "WWWWYfYfWXWWXWWXaYXWWWemWWemWWWWWWWWXbWmfeWWWeWmWWmWgWWWWYfYYemWgWWWWYfYYemWYWeWXgmWWW",
  "WWmWYeeWbWWWWXanXaYWbWWWWeoXWWamWWoL0eWWWWeWmWWWWWWWWWWWWWWaWWWWWmWuWXmWaWWWWaWeWXWWWW",
  "WmWmeWWWWWWWWWWXWmWWWYWWaWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWmWmWWuWWWWWWWXWmWWWWWWWWWXWmWWW",
  "mWWWeWWWXYfasWvmWWWWWWWWWmeWWWaWWWWaWWWWWWWWWW00/p/X///+yxp/+Z/////x/zuek//tXXx/z//xv/",
  "m////kjyc/X////ysckfkl/X////vixb/y//z//ztxy/a/kl//kkWWkWWd//zn+lilXXxl+//+l/X////vivvk",
  "l/X////vivvkl/x/d/zebyl//+//xld/m////ysiytv/m////kxy//s//+w50XaoWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWW002B45268HIJKLM00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_pow : armIsa.Hints := _decH #[
  "R370707170K10060X2060C07020X2091G0U0U0T0T15550A022K0516024001A00100000000864DICSTOGLX2",
  "QU3KVB6030184DICSTOGLX2X2BQUX0K1V8010306080041053XC20J3C20437D616961616B6B6aWWmWWY00XW",
  "WWWWWWWW00mmaeaWaqYaL0eWYaWgmWWY00X//+k/plt/stxs50000945268HIJK00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : armIsa.Hints := _decH #[
  "aO500007070707090B062D0G0G0B0B3X40B0X20K0C051761260A07030608240406070A070A2F0F1F0F1A0A",
  "0F071F2E0F6M020I0A060I060A05070R0O0R0S0I0E6M020A060I0I0A0A05070R0J0R0Q0I0F57030A080X20",
  "40S0H0Q05492E192I1E060E000R000I060I000J000E0P2F0905692E192I1I0P0I000J000E0P0E000R000I0",
  "62F0995175X2070101150A08020603010503220801030A030503K001A0010254T6K8A5X27B05000414T216",
  "1020014T5BKCGD1050014T6BX2KCGD106027X5X2X7CX9DX8GX6K4TX4B26F702047X5X2X7CX9DX8GX6K4TX4",
  "B5JSOQF705007X5X2X7CX9DX8GX6K4TX4B6EFOSJQ706007X5X2X7CX9DX8GX6K4TX4B6FEJQOS7060814T6BX",
  "2KCGD10601Ca03a1AX8GX9DX6KX7C4TX4Ba6Ha7Qa28a3X20C0000Ea03a1AX8GX9DX6KX7C4TX4Ba5Sa44a28",
  "a3X2a6Ha7Q4FRJPE0401Ia03a1AX8GX9DX6KX7C4TX4Ba5Sa44a28a3X2a6Ha7Qa9FaCPaBJaAR1EI0101Ja03",
  "a1AX8GX9DX6KX7C4TX4Ba5Sa44a28a3X2a6Ha7Qa9FaCPaBJaARaHE1IJ0102Ca03a1AX8GX9DX6KX7C4TX4Ba",
  "6Ha7Qa28a3X24FJR6C0401Ga03a1AX8GX9DX6KX7C4TX4BbCFbF6bERa6HbDJa7Qa28a3X21EG0101Ha28a3X2",
  "a03a1AX8GX9DX6KX7C4TX4BbCFbF6bERa6HbKEbDJa7Q1IH01043cTX2cPK4T113010124TcPK132010134TcP",
  "Kd662313020B060800H10I302043J206352304020H302083A22N0aE20H3U20H3XL204332043PM61616G666",
  "167636Q606061666161696060616661616XB6X26XB6iWcXmWWiWcXmWWWWWWWWWWWWWYWfZWWuXmWWWYWWW00",
  "eWWWaXWYWaWWWmaYaWWWmaWWWWWWWWWWWWWWmWWaWWWWYWWWWWa00aWYWYWmnWYWWWeYXYWWWeYaWaWWqWqWWq",
  "WqWeWWYeWeWnWWWXeoK0aWYWmWWaWYWmWWWXgXeWXgXeWWXWXnYaWeWWXgWWW00d///tpxtx++j/v+x/lxzv+x",
  "/lxt/t/+d+t/+d+t/l//ul/l+jX//nkwN0001745268HI00"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112)]

@[expose] def hint_lcnf_nat_arith : armIsa.Hints := _decH #[
  "XA4720000K06062C1K27070707070707071X50A1X40A170A071X41X2371X41417073X55517000A3B2B0A0A",
  "0A070A2001A00100000000B060400H1023123090206302083720534204302093U2309D2309I2309L205388",
  "6162616X56D6X6666XWWmWWWWYWWaWWWWWWWqW00YWWWWWWWWWWWWWWWWWW00XfWWeXeWoWXaWWbgreWYH0uXW",
  "WmWWWWYWWaWWWWWWWqm00Xx//yj//lzl+x/zszxmWWl/wT0001645268H00"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : armIsa.Hints := _decH #[
  "YI4707070707200009080108082614263717030103000006060016063B351703010310000A0A3B37030B0B",
  "0B0B000A1516060A171B160A0A060A0A0A0B0A0A0A0A070A022B0A151A0A051B0B1A0A0A000A070A3001A0",
  "0100000000K1731B1010N0404005394329331023130400323182300043430O302231122000430731102043",
  "040C321352329322925231992320023330201302233H431932002202623330201302233MI60606261626D6",
  "4606360636G66636O646361666T606aYeaWWWYmamWaWmWWoWYYWWaWWqWWW00XWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWW20mmWmWWWaXWWeWWgXaWWWnefWWWWqgL0iWefWWucfmWmkaWnWWoWYciWaWWqmWW00Zn/++/+x///tzz",
  "/l//Zzt//+jlj///utW1000524500"]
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
  "845021700021707073001A0010044A56617304000344A566173040000000oWI0befe9000l/mlbl50000000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : armIsa.Hints := _decH #[
  "XF370707071700210307071706062510031321060211011A0A0A150A0A170A010L0A0L0X4010A060303260",
  "6250102210A2001A0010C24A6102000H8630131032302093440C333C0209312210G4310323020132230102",
  "20102333023037231142211U430131904210201G2310122017G686B6166696Q6mYeaWWWXXWeWWWYWWWWW00",
  "aeWWWamWWWWWWWWWWWWX00YaWWWYeWYWWaWXaWWqYoL0aWYWWemWnncWWWWYXWWWW00X/xt///vjxx//p/zty+",
  "duu10004000"]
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
  "X9600009060C06062G1C260A030107070511050A050A0A170X4060X50A070A070A050808070K070707170N",
  "3001A0010294DJGQ3PAHBO6LCR15K09000215K1A1010E080I90H0081053020230206392043420H30200392",
  "3230201302232V630931132302003720932232302093886060626163616U6qW00aWWWW00XfgWWWaWYqWWWK",
  "0aWWWWWWWqm00l//yjgpxgtbwd//uN0003745268HI00"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_int_muldiv : armIsa.Hints := _decH #[
  "X8600009060V16062X12G0C0X20X007071V0K1U1X4470707070745051C1C070C170C1C070C170717071K1C",
  "4001A00100000000494BUVOCQX0VKX1UKX1PX25T2DG9020654BUVX6DOCQX0050008080H90200I104302083",
  "020K3A205322063020M3H205302023A861606263616560616XV6aWWWWWWWWWWWWfWWem0000XebWWWWoWbgm",
  "YWgWWWK0aWWWWWWWWWWWWfWWXm00l/zlnxxt+x/rW/x/h//uN0000B45268HIJKLM00"]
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
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_lcnf_int_op : armIsa.Hints := _decH #[
  "F4707070707070707000217070707072001A0010844A56617304000000000bgmorgL000Z/////mW+gWW100",
  "00000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 240),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 240),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : armIsa.Hints := _decH #[
  "7151701060502011000000001F680fX20amH080lokT0000000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : armIsa.Hints := _decH #[
  "825170301070002031000000002868680XaX20omH080d+ekT0000000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : armIsa.Hints := _decH #[
  "K35030003000F052818141814181413000928130940000000100000003614A5613301024614A56CF134010",
  "07863686464646B6YmWqqqqWW00XWXeWWWWXY20mWqWWWWen10e00+l+Z////kjT0000000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : armIsa.Hints := _decH #[
  "K4I0E050A020A0804020900241F020908090A020A5001A0010000000000000003356738I030000656738I9",
  "E614A18601001Q6XeWW00eWWWW80aqWrW4000Z+/od+nzN0000000"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : armIsa.Hints := _decH #["00102041000000000300001400"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : armIsa.Hints := _decH #[
  "430090606010404005124606Xe000050G0//H000024500"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : armIsa.Hints := _decH #[
  "P3X20C1B110707020507020000010001000100002A060700020X24001K0010074G5D7X28CABC16A0700035",
  "4G5D7X28CAB11501081TK01000206051023030XD2083516V6C60696K0XaWWWYWWaWa00omYWnXgoYo0000l+",
  "e/x+jiWxwxV0000645268H00"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : armIsa.Hints := _decH #[
  "31D0B071001B00102020235204310600804000/N0000345200"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : armIsa.Hints := _decH #["331050100010000000XN0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : armIsa.Hints := _decH #[
  "X43D1501060A06060006000F053818080608141404061414040618180803001936160603094001G0010168",
  "G4C5B7DCAA1136010268G4C5B7DCAA1136010078G4C5B7DCAA1IF13701020404106322023G761616563696",
  "1606461646164616E616hWWYmqbWsWWWW10mWYaWWWWWWWmmWG0eWXYWWWWWWaeeW80nWWaXWeXWWaXW00ld/z",
  "v//////tdl/F00004452600"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : armIsa.Hints := _decH #[
  "A5A180508050109061A0A1001A001001B6aW50m00e00YW00Z/gV0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : armIsa.Hints := _decH #[
  "964110501050B0M16131001A00103040O90409230O222O01B6aW5000e00YW00d/gV00011400"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : armIsa.Hints := _decH #[
  "456031B0601020403361616I0000080/V00001400"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : armIsa.Hints := _decH #[
  "J4718140705010317010703070A070A070A070A2001A00101556A8C47361050002F2301422102D606K0a20",
  "o1000Xnnh+xT0001000"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_r2_alloc_array : armIsa.Hints := _decH #[
  "4300906060104040051156Xe000050G0//H000024500"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : armIsa.Hints := _decH #[
  "U3X00X21D110707020507020000010001000100002T0V0U053C1B090700020X07001X10010074K5G7X08X2",
  "ADC16A07000354K5G7X08X2AD11501085TX14K5G7X08X20500009X0UUT4K5G7X08X2ADVVTX11B90101BX0U",
  "UT4K5G7X08X2ADVVTX1X2BX5C0B00021TX101000206021083030XD20L3616V6C606E6C6XWuWWWWWWWWWK0f",
  "WmWWWWWYWWaWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV0000B45268HIJKLM00"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : armIsa.Hints := _decH #["331050100010000000XN0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : armIsa.Hints := _decH #[
  "E542F05150309111A070700111A072001A0010125A94020007060F303101FK230302230323030223092303",
  "02230306E6F6bWWYmY60XWWmmae00meeeYaG0ZWWXmY00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : armIsa.Hints := _decH #[
  "964110501050B0M2A161001D0010208069040051023A20531C6gW5000e00cW00X//gV00004452600"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : armIsa.Hints := _decH #[
  "3561316010204024626XA00000O0/V00001400"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_lcnf_array_pop : armIsa.Hints := _decH #[
  "546070A1A161001B00102020530204325626q200080i00//F000024500"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : armIsa.Hints := _decH #[
  "D6417170B0D0M0M2A131118050530016001003564A880300023564A8803000204059040E20132G636YrWX5",
  "000meWWbY80XpWX40k/l//nxF000024500"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2b_alloc_mpz : armIsa.Hints := _decH #[
  "6300206062D0B0104050041156e000050mG0//H000024500"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : armIsa.Hints := _decH #[
  "7400M000606262603040400517230972290466063656ffW0000L0aWY00l//+1000124500"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : armIsa.Hints := _decH #["612060206020600000000000Y10000000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : armIsa.Hints := _decH #[
  "X322020201010101110101011101010116060601010111010101160606010101160606061001A00100H761",
  "6361636162616463616261646261626mWmeWeaYW0000L0XXXXmmmuic00l/////////+10000000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : armIsa.Hints := _decH #[
  "K3M1A0A170307030600010A00060706070A06000A1001A0010058626062676X4000o10eWWf00+jgchT0000",
  "000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : armIsa.Hints := _decH #[
  "XI3M030A0A1708070807080706001606110113030A0A06060A010103010A0600160611010A0A06060A010A",
  "060016060A0A060A2001A00100000000102093G2656262636C616261636961626266616mWWoWWWfaWWX00a",
  "WWWmWWWXYWW00YWWWeWWWWnao10qXbqWagwWWeof00X//v///d///+iohT0000000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : armIsa.Hints := _decH #["230080012600001000XT0000000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : armIsa.Hints := _decH #[
  "A3707011A0A17010200022001A001000000000156XW00aWWA0ooW50Xa00Z+ex/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : armIsa.Hints := _decH #[
  "R4D0D1X21T0K0K0C16000G070V000K0D2T06070X2020600061T1K060D3001G0010184U5BGC9DKGDTBX2FK0",
  "8000264U5BGC9DKGDT1660103060600410K3A2023V2023E2656061626363606462696160616XWWWX90eWXY",
  "WW00aWWnaW00YW00Z//ht/+jp/V0000945268HIJK00"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : armIsa.Hints := _decH #[
  "X14A0D071G0G111T1V000A000C0A0A070U000X20G0K1T060701020600061T1T060G0K3001B00103A4X25B9",
  "D6KDGNCHTJVF1PA0A000284X25B9D6KDGNCHTJV1680102060800410H3XI2063F7686261636360606462696",
  "16061606eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70000945268HIJK00"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : armIsa.Hints := _decH #[
  "N40071808140407070701031103170A050103170A0707073001A0010000000000000000866267606260666",
  "06aG080XgWaWWrW5000/yZts/+X/L0000000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_pos_op : armIsa.Hints := _decH #[
  "ZR660607070707070717030207011A0A0A050A17030M011A0A1K020K050K1B020B050B020A13030307091A",
  "0A0A070B200A0C1D093D0G09161A0K2A0M0A070A170B0M011A0A0A070B0B0A3E0E0105000F460504061A05",
  "041A05041A0504080009460504080916130F0505161606050800410115080609051627030M01B001A00100",
  "0000000000000B24X2612KB202044Y3X6Y0KY4C4X21G401005Y3X6Y0KY4C4X2Y1B2GD502053ZBE734X21B3",
  "01004ZBE734X2ZC1248402025ZBE734X2ZC1ZFF248502033aIAZBEaGB0300005aIAZBEaGBaKFaJ32865020",
  "8040710H3YK230302053B220012043YJ430931N02290122N1U26L636C6L636866606165606461606H61656",
  "A66666C6C646160666K68696aqWXcWWqWWWuWYaeiWXaWWWeYWWWWWWeWmWmeaXWXWYWW10XYWWWWXWXWWqWWW",
  "WfWWWWXWWWXWWWWWWYWWWWWWWWWXW00YeWnWWaWWqWmWgWWWWamWXWamWWWmaYWXeXWWWWoWWbagr80aiWWWWW",
  "iWWWeWWWWWWWWicWeaWWWWWYWaWWWWYXWemYWW00X/xl+yn/ml+t+h/Xkzz/o//y/szl/+dpxpzdzhr/+x+lnt",
  "WWF0002645268H00"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : armIsa.Hints := _decH #[
  "D3D0D0G056C0C1B09271A173B174001A0010024T5V1B2010054T5X68D9G2Y0YWmWZWWWWWW1V2X2B5020202",
  "A600203040J10I3820630208332606E6oYemYaW10YWWYXWWW00XWaXWmWWG0mYWmWeW00z/tz+l/+V0001845",
  "268HIJ00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : armIsa.Hints := _decH #[
  "O374A0A0A1D000C1B17261C171606062B173606060A1D1B174001X20010024K5G2DC2020034K5G2Y0d///+",
  "NX23DCB303034QX24K5GRC2BD4020204021083N20H39861626861686C60616bWebXXWYmX10mWWWWWWeWW00",
  "eWWeWYWaYW20aXWaaXWYWa10ll//l/x/tv/R0000645268H00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : armIsa.Hints := _decH #[
  "XB3D00150A0101060101000100010528082808081404081404041404140404140414040300192101210103",
  "094001B0010269B4C5G7DE6BA136010269B4C5G7DE6BA136010079B4C5G7DE6BAK11370102040210634204",
  "3A96267636C636467676H6ZaWWfXaaeimWWWW10aWWemWWWWWWWaaWY00YWWaeWWWWWWXYYWX40bWWWmoYeamW",
  "XWeW00dv//td//////zvx/zN00004452600"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : armIsa.Hints := _decH #[
  "E3720011B172X2171B1D173B2G1D174001T0010024K5C112010034K5C2Y0////SH21B302034HT4K5CIX22D",
  "G4020204061083G20I337696N6qvWqeeXe10YWWWWWWaW00XWWXWWmYX20meWmWeXW10Xz//z/+/xzR0000745",
  "268HI00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : armIsa.Hints := _decH #[
  "A3A050D1A1G352G161D352001B0010124K5C2X2D2020304061083C2043G204346616E616gYmYmq10YWWWWW",
  "W80XWWWeWW40XmWWi00Xz///l//N0000645268H00"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : armIsa.Hints := _decH #[
  "N470D001700051701060503060M0104000F3338000938094001A001033BA9D6B0300054BA9D6BO41840101",
  "5BA9D6BO4QF185010506040051023R230302230X32303022308O6064626364666A6iWbfmWWWXWW10aWgWWX",
  "WaaafW00YWbWWWmYYYaqI0aWWWWWXWXWW10/v/m//+/uvxssR0001345200"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : armIsa.Hints := _decH #[
  "ZL351G0G0F25061111070G0A05170011000E4A04161A2A2A0800094A08090J144F18160A030A010303010A",
  "0A0606010A0A0106030A051916060E25031F1F070G0F052503111A070G0F0505261A0605000F1111130111",
  "1301111301111800191111180923072B060A0A051614052B0806060803130305I001G0010134D53BF1G301",
  "0034D53BF2GA302044OGRB4D530400006OG4D53S1BFRB18601017OG4D53S1BFUERB187010344DRBXQIXR41",
  "E401005XR4XPJRB4DXQI2EG502007XTG4DRBXQIXSEXR4XPJ16701007XTGXSEXR4XPJRB4DXQI2A87020154D",
  "RBXQIXR4XPJ2EG502016YUE4DRBXQIXR4XPJ2GF602068ZQG4DRBXQIZNEZS6XR4ZRA18801028ZQG4DRBXQIZ",
  "NEZS6XR4ZRA18801009ZQG4DRBXQIZNEZS6XR4ZRAZVF18901042b134D1B201002b134D2AB202012bCGbD42",
  "3B2020I04091053Q430O31902043242O0291142O0291X7230B020P3022B0YA630N31732P040232N0842712",
  "P2142712P2XF231902023F23190202332291E2023XB664616E6366616B6C6762616861646B606164616E61",
  "6E61606861646064606460646A646G6661646361606aWeWWWWYWXeWWqgbYmWWaWXeWWgWYWWWWXeWWkWXpbZ",
  "mWWWqW90eWWWeWWWmWaeWWWWWmmWgWXXWWeWnWWWWWWeWbWWWWXWXWWm00aWWmaYWWeWYaWWWWWeeWbWWmmWaW",
  "emWWWWWaWYmWWWWnemWe20oWWWWWWWaWWYXWmeWWWWWuWWcWaWYnieuWWWWWWWWWWWWiW10X/t/+/tx//d/xp/",
  "////dl/rd++n/t/k//////p/ul///+ykp/lR0mWXWWWWWWWWWWWWWWWWWWWWWWWWWaXWWWWWWWWWWWWWWWW003",
  "345200"]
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
   (("lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64]), 176),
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
   (("lcnf_array_swap", [i64, i64, i64, i64, i64], [i64]), 224),
   (("lcnf_array_pop", [i64, i64], [i64]), 224),
   (("lcnf_array_push", [i64, i64, i64], [i64]), 208),
   (("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]), 240),
   (("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]), 64),
   (("lcnf_array_mk_empty", [i64, i64], [i64]), 112),
   (("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192),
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
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 240),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 240),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 48),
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
