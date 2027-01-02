module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64
open Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X23)),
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
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X15))),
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
  "X62A0101150A0B0A0C071D2E040A070704040204141404042F054A17080607000208072D11091560000000",
  "234GCBEC1D301005HD4GCBECKE24F5020244GCBECKE1D4010074GCBECX5FKEX342Y0YWWWWW0H2D17020184",
  "GCBECX5FKEX34X812Y0YWWWWW0H1D8010102023C0616461656A69616C6867626ZWWWYuWfWWcWWG0eeWWfWe",
  "WWWWWWWW00aaWeaqaWmWWgWYX00XWWWYeXWXWYWWG0ltp/loZt+//tZ/xzV00004456200"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : armIsa.Hints := _decH #[
  "X835011701040101010I010J07112E0F0607070F0F020F1F1F0F0F2E054617081508080807211309156000",
  "0000344AGIIJC411401006L14AGIIJC4OE2F66020244AGIIJC4114010064AGIIJC4X9EX7F2136020174AGI",
  "IJC4X9EX7FXC31170100D761616161656A69616G6266626uWabmWoWWiWWWH0XYWWWmmWWWWWWWWW00nWYWee",
  "XWWWqWaWX20eWaamYWYWaWWWH0Z+y/x/llz//kd/t/zR0000000"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : armIsa.Hints := _decH #[
  "XG4C0A0C0C000G000K0K1K0K261G0A060F05000E4303181A2A2A0100094301090E0F0708053A1703010502",
  "03060900020E724H44D5BBC04000064D5BBCQ6RFH4116010274D5BBCQ6RFUEH411701031H40100014H45BX",
  "PEXQF0400007XS8H45BXPEXQFBC2Y0X/////VH16701018XS8H45BXPEXQFBCXU62Y0X/////VH08000606020",
  "041063B23130207382231YP230702270G26162636C606666616B6C65626J626A6hWWWkWXpbZmWXcWW10anW",
  "fXWWWeWbWWWWXaWWWW00YemammYeaWYmWWWWoWWWf00fWWWWWWWWWWWYWfW80Z/vklok/xlp/ul///+h///bV0",
  "00254562800"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : armIsa.Hints := _decH #["21A0A001060000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : armIsa.Hints := _decH #[
  "O270B000606020116061606051006000805218300092613094001A001021DA0100002DA7B13201023DA7BO",
  "81330103020417230002210756I63656G68626YmWrgreWWmaW00XWXeWWWWYaaWW00mWqWWWWnYYWW40mWWWW",
  "eWmWemG0X+l+Z///+yxx/vL00011400"]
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
  "747070602060D1A2001D0010135C7B4D0300030605101006302043C20631E600eG0aA0XW00l/tB00003456",
  "00"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : armIsa.Hints := _decH #[
  "G57070107020B0B0B02010B150A0A0A0A2001B0010146D8C5G4B0400030806002101904302053L20433C6C",
  "65600aXWG0eYWqA0miW00X//lx+tB00004456200"]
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
  "G350101150311010A010A0A070N01010A1001A00103C430031902200022312B686f1040aWW20XWeX10Zmd/",
  "xR0002000"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : armIsa.Hints := _decH #[
  "D350123180209051123180209055001A001000000000000000000000032564A1120100236D6YuWbG0eWWWW",
  "20beWgm1000l/ql/e/T0000000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : armIsa.Hints := _decH #[
  "262091001A00102060290600530204300000K000X+700004456200"]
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
  "0I0Q0E030613080F0E030611030J08010613000300270707030F0E0C0Q054808040I00181I0I0J0I00042I",
  "0I0P0J0028080I0P001I000109294808040I001I0001092G00380308010101010R0S0524040I0I0J0I0P0E",
  "0Q0I0Q1I0I0O0J0I1P0J0P1J0J0Q0O0I1J0O0J14040P0Q041I0Q0I0P000P000F09294F0F0I0F0J1P0F0P0I",
  "000P00040921090O0101630E0I03081403031F0P0J0P040P0F0E000I0Q0109160601290C0B0106020R0338",
  "04040E0I00041I0I0J0E002E0E0I0J0028080E0I001I000F0M0944040F0E001E0008092H00064Q0F330808",
  "0I080J040P080P18080O0I081J0I0J1I0I0P0O081I0O0I13030J0P03180P080J000J000E0M094E0E0I0E0J",
  "1P0E0P0I000J0004092S09061E054808040F001F0003092Q0O00064J0803030E0403000E0044040F040E1I",
  "040I0F000E0003092P0906R001A00100000000258A4H56736105000258A56734H610500037568Aa7Ca6Ea4",
  "3a5F4H2I1702008a7Ca8Qa438A4Ha6Ea5F562I1802024a7C8A4H561I401007568Aa7Ca6Ea43a5F4H2I1702",
  "0238A564H0300005a7C8A4H56c2G2DB50201Bc4Da7C8A4H56c2Gc5BcERcD1c83c982PFB0200CcERcFSc83c",
  "D1c98c4Da7C8A4H56c2Gc5B2PFC02027c4Da7C8A4H56c2Gc5B1P70100Bc4Da7C8A4H56c2Gc5BcERcD1c83c",
  "982P4B020348AeSO564H31JQ4030278Ag4Bg66g93g51g3Cg8R2IF702016g66g8Rg518Ag3Cg4B1E6010078A",
  "g4Bg66g93g51g3Cg8R2E87020278Ag3Cg4Bg66hUHg51g8R1S70101A8Ag3Cg4Bg66i2ShUHi6Fi5Qg51g8R2E",
  "JA02018g66g8Rg518Ag3Cg4Bi2ShUH1J80100A8Ag3Cg4Bg66i2ShUHi6Fi5Qg51g8R24JA02035g518Ag3Cg4",
  "Bg661F5010068Ag4Bg66kIEg51g3C2F3602027l5Og518Ag3Cg4Bg66l4Q1P701018l5Og518Ag3Cg4Bg66l9P",
  "l4Q1E80100Al5Og518Ag3Cg4Bg66l9Pl4QlD8lCJ23EA0201040D303CXCZ26060606B646F6G656661616160",
  "6065636T6J66656C6D6J63636K6F65636662636T6I66626G6564666K66626YWXZWWiWaWnmWXWWnmWXYaenW",
  "YcWaWnmWeqgaXWWYWWWXYZaWaWYcWWYaenYWWWWeYWeuWYbYmocWWWWnXXXYWWemWYaWXgW00XWeWWWWWWWmWW",
  "WmaWWWWWWWWWWWWWWmWWWWWWWWWWWWmWWWWWYWmWWWmWWWWWWWWWWWeWWYWWWWWWWWamWWWWWWWWWWWWWWWf00",
  "maWWWWWYWeWXWeYWWXaWWWWWWWWXWeWXaWWWWWXWWWeWWWWWXWeWWaeWWWWWWWeWWmaWWnWWWWWWaWoeWWWWWW",
  "WWWWWWWWWaL0aWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWXaeXXWWWWWWWWWWWWWWWyWYWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWW00l+lp//y//x/alz/dv//zp////////z/alzoWWWW/zX//dl////y/d//td///////l/+/od",
  "+ymWWWX/t+hl///////////yZ//sL00004456200"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : armIsa.Hints := _decH #[
  "J6206090F0Q060405292E192I1J0P0E0E0E2F094001A0010085O619AF6EQG473881F8010195O619AF6JFEQ",
  "G473881E90101A73885O619AF6JFEQG4OE1IA0101080E10F303707F2Q676cWiZWW00YWWXWeW00XWWWmaa00",
  "YeaXWW00Xy//+/tqH0000000"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : armIsa.Hints := _decH #[
  "J5707030I180A0I004F1E0I0I04091B2B2A0B2B3001A0010238C5B6K1I3010078C5B6KB3E87D4G2I470201",
  "0A05C06908004102385626F64636361636ZYZWWsWa00YWWWW00XWWaW90XYXWXWWa00d///y//t/D00005456",
  "2800"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : armIsa.Hints := _decH #[
  "K5M06070I1J00440E0E14040E040908210121012P3001A0010258AA6734P6105000078AA6734P61CIEJ28F",
  "70202040G303CX843013139262616667646260686miuWaiY00mWWW00eWWe90mbeWmWY00X////d//lD00020",
  "00"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : armIsa.Hints := _decH #[
  "jQ67070207070A06010A0T2S0B07074F1E0F0I16091600000F052671000931090002160M010M0M060M0J26",
  "010F1E1I16380M0946080905070S0F2F0E0F0S0S100F0F0F0F0F0I0E0E0E0J0I0F0F0I0E0E0E0I0C0F0C07",
  "0C0C2E0F0F000F0E050M07070J4E1P0G0G0F091I0A0I004F1E0I0I0A0900021F0M0E0M0M0F0M0O2F0E0J1P",
  "1Q1F3I0M094E0I0900021A0M0F0M0M0A0M0Q2A0F0I1J1P1A3E0M094A0E091A2U0D0V1H1X00X1053X21K1F0",
  "M0E010E0001000A0I0F020E010F0M0A0E010F1A0I0E0207020F0M010I0J0E01020A070A02012F4A0J0J0P0",
  "J001Q0Q0O0P001Q0Q0R0O001A0A0Q0R000Q000A0E0E021E0E021E0E021E0E0J0Q000A00294E0E0I0Q0J1P0",
  "P0E0I000Q000A0912010A0E0A000F4I0J0I0P0A050F0E150G170J002A0A0A0A11010A004F0A0A1F0F0A0F0",
  "92A0A00020M0A0M0M0A0M0P2A010E1I1J1A3F0M094A0F0905000203010M0A030M0M0A0M0I2A01141F1E1A3",
  "30M09141A2309090A0003002A7100093109070F012E0E21230305062606130J0I0J000E00060I03020I060",
  "30M0I0E060E150E26230I0E0I0001000F0E03020E01030M0F0E0F01150C0C0C000P210F0E0E2J3J3F1I000",
  "9411I09190A0006002A7I00093I09XQ000000036738894614A560600029564ANB88739461JTMS09000254A",
  "947388JT1I50100673JT8894614A2I66020144A9473X6I04000054A9473X6I88115010264A9473X6I88XAF",
  "11601040000001373944A1830104373944A030002473944AY8J18401038564ANB88739461JT1S801029564",
  "ANB8873ZCS9461JT1C90101A564ANB8873ZCS9461JT2Y0XWWWWWWWWWWW0H1CA01048ZCSa7C889473NBJT56",
  "1G80101A73JT885694aIJNB61ZCSa7C1GA0100B73JT885694aIJNB614AZCSa7C2GFB0201BaUG73JT885694",
  "aIJNB61ZCSa7C2IAB0202973JT88569461ZCSa7CNB090000A61947356884AJTZCSa7CNB1IA0104A6194735",
  "6884AJTZCSa7CNB0A0002B61947356884AbOOJTZCSa7CNB1IB0103973JT88569461ZCSa7CNB1E90104973J",
  "T88569461ZCSa7CNB090002A73JT88569461cRQZCSa7CNB1EA01039dSH88dPD7394dQV56JTNB1Q90100E73",
  "94JTdUX0dOUZCSa7CdSH88NBdVX1dPDdQV563GX3FE0301I7394JTdUX0e1Ge2X3e4X2dOUZCSa7CdSHe6K88N",
  "BdVX1dPDdQV5611I0101L7394JTdUX0e1Ge2X3e4X2dOUZCSa7CdSHe6K88NBdVX1dPDdQV56eTAeQ1eRF0L00",
  "04K94JTfIFdUX0fG1e1G73e2X3e4X2dOUZCSa7CdSHe6K88NBdVX1dPDdQV562QIK0200K73fIFfG194JTdUX0",
  "e1Ge2X3e4X2dOUZCSa7CdSHe6K88NBdVX1dPDdQV563IQEK0302K94JTe2X3e4X2dOUZCSa7CdSHe6K8873NBd",
  "VX1dPDdQV56fIFdUX0fG1e1G1QK0100K94JTfIFdUX0fG1e1G73e2X3e4X2dOUZCSa7CdSHe6K88NBdVX1dPDd",
  "QV562QAK0202He2X3e4X27394JTdUX0dVX188dOUZCSa7CdSHe6KdPDdQV56NB11H0101IhT1e2X3e4X2dOUZC",
  "Sa7CdSHe6K889473NBJTdVX1dPDdQV56dUX04FEAPI04036dPDdQV56iIQ88dSH0600019dPDdQV56iIQ88dSH",
  "94JTNB090000BdSH88dPD94JTNB73iKJdQV56iIQ2IEB02038dSH88dPD7394dQV56iIQ1F801048dSH88dPD7",
  "394dQV56iIQ0800029dSH88dPD7394jQPdQV56iIQ1F901034dQV56iIQ880400006dQV56iIQ88dPDdSH1360",
  "1056dQV56iIQ88dPDdSH0600027dQV56iIQ88dPDdSHkVI1370103000000025688112010235688lT3113010",
  "57mIF4ANB9488ZCSa7C2E670200AmQ1mIF4ANB9488ZCSmOEa7CmU316A010259488ZCSa7C4A216502012739",
  "41I201005735688944A1I501016735688944AoQP1I601030000000273941I2010237394pS61I30101hP413",
  "0313ZUJ6J6C656F6A6D63656562606E6C6B6368616260616061606160626768696K6B63656562606E6C6B6",
  "3656562606E6C64636061606661676161635106F62616169646G6G6J676658960696L676J656562606E6C6",
  "E6360656562606F67616C63656F6A67606567696161635106B66616163510696161646260626J6E6763656",
  "F6A6XmWrgqmWWXdWXcpfmaWWWmWWcWYWWWZWicWWuWgrgeWWWjWWrbgeWWWWWWZmWrbemWWWWZWXZWYWuWWWWW",
  "WWWeuWWnYWaemmmWWWWXWWWYmYnmXuWgoqeWWWmWXuWgoqeWWWmWWhWWWbmWWWWWWWWZWWWyWbfgaWWWeWWiWb",
  "graWWWasWZWWW00mXeWWWWaemWYmWWWWWeWaWWWWWWWWWWaWWWeWqWWWWWWaWXeWWWWWWWWWYWXeWWWWWWWWWa",
  "WWWWWWWeaWaXYWWWYWWWWWWWWWWWWYWWWWWWWWXWWqWWWWWWWWXWWaWWWWWWWWXWWWWmWWaWWWWWWWWWmmWgWW",
  "WWWWWYfaWgWWWWXaYWWfWWXa00eWqWWWXYaeWXeWWWWWaWYWWWWWeWWWWYWWaaWgWWWWnYYWWqWWWWYfXXanWW",
  "qWWWWaoaoWYWWYWWYeaYWWWnWWWnWWWWWWWWWWWmfeWWWeWmWWmWgWWWWYfYYemWgWWWWYfYYemWYWeWXgmWWW",
  "WWmWYeeWbWWWWXanXaYWbWWWWeoXWWamWWoL0mWWWWmXWWWWWWWWWWWWWWWeWWWWXWXWWYWWeWWWWeWmWWWWWW",
  "WWXWmWWWWWWWWWWYXWWWWaWWeWWWWWWWWWWWWWWWWWWWWWmWWWWWWWmWmWWmWWWWWWWXWmWWWWWWWWWXWmWWWm",
  "WWWeWWWXYfasWvWWWWWWWWWWmeWWWaWWWWaWWWWWWWWWW00X/d+Z///zvtd/yd/////t/xmmz//kYZt/x//tp/",
  "X///+yxuj+Z////viiyoy/+Z////ovsh/v//x//xltv+f+y//+yyWWyWWl/yh+lilXXxl+//+l/X////vivvkl",
  "/X////vivvkl/x/d/zebyl//+//xld/m////ysiytv/m////kxy//s//+w50XaoWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWW002B45628HIJKLM00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_pow : armIsa.Hints := _decH #[
  "R370707170K10060X2060G07020X2091D0U0U0T0T15550A022K0516024001A00100000000864CIGSTODLX2",
  "QU3KVB6030184CIGSTODLX2X2BQUX0K1V8010306080041053XC20J3C20437D616961616B6B6aWWmWWY00XW",
  "WWWWWWWW00mmaeaWaqYaL0eWYaWgmWWY00X//+k/plt/stxs50000945628HIJK00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : armIsa.Hints := _decH #[
  "aO500007070707090B062C0D0D0B0B3X40B0X20K0G051761260A07030608240406070A070A2F0F1F0F1A0A",
  "0F071F2E0F6M020I0A060I060A05070R0O0R0S0I0E6M020A060I0I0A0A05070R0J0R0Q0I0F57030A080X20",
  "40S0H0Q05492E192I1E060E000R000I060I000J000E0P2F0905692E192I1I0P0I000J000E0P0E000R000I0",
  "62F0995175X2070101150A08020603010503220801030A030503K001A0010254T6K8A5X27B05000414T216",
  "1020014T5BKGDC1050014T6BX2KGDC106027X5X2X7GX9CX8DX6K4TX4B26F702047X5X2X7GX9CX8DX6K4TX4",
  "B5JSOQF705007X5X2X7GX9CX8DX6K4TX4B6EFOSJQ706007X5X2X7GX9CX8DX6K4TX4B6FEJQOS7060814T6BX",
  "2KGDC10601Ca03a1AX8DX9CX6KX7G4TX4Ba6Ha7Qa28a3X20C0000Ea03a1AX8DX9CX6KX7G4TX4Ba5Sa44a28",
  "a3X2a6Ha7Q4FRJPE0401Ia03a1AX8DX9CX6KX7G4TX4Ba5Sa44a28a3X2a6Ha7Qa9FaCPaBJaAR1EI0101Ja03",
  "a1AX8DX9CX6KX7G4TX4Ba5Sa44a28a3X2a6Ha7Qa9FaCPaBJaARaHE1IJ0102Ca03a1AX8DX9CX6KX7G4TX4Ba",
  "6Ha7Qa28a3X24FJR6C0401Ga03a1AX8DX9CX6KX7G4TX4BbCFbF6bERa6HbDJa7Qa28a3X21EG0101Ha28a3X2",
  "a03a1AX8DX9CX6KX7G4TX4BbCFbF6bERa6HbKEbDJa7Q1IH01043cTX2cPK4T113010124TcPK132010134TcP",
  "Kd662313020B060800H10I302043J202352304020H302083A22N0aE20H3U20H3XL204332043PM61616G666",
  "167636Q606061666161696060616661616XB6X26XB6iWcXmWWiWcXmWWWWWWWWWWWWWYWfZWWuXmWWWYWWW00",
  "eWWWaXWYWaWWWmaYaWWWmaWWWWWWWWWWWWWWmWWaWWWWYWWWWWa00aWYWYWmnWYWWWeYXYWWWeYaWaWWqWqWWq",
  "WqWeWWYeWeWnWWWXeoK0aWYWmWWaWYWmWWWXgXeWXgXeWWXWXXYWWWWWXgWWW00d///tpxtx++j/v+x/lxzv+x",
  "/lxt/t/+d+t/+d+t/l//ul/l+jX//nkwN0001745628HI00"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112)]

@[expose] def hint_lcnf_nat_arith : armIsa.Hints := _decH #[
  "XA4720000K06062G1K27070707070707071X50A1X40A170A071X41X2371X41417073X55517000A3B2B0A0A",
  "0A070A2001A00100000000B060400H1063123090202302083720534204302093U2309D2309I2309L205388",
  "6162616X56D6X6666XWWmWWWWYWWaWWWWWWWqW00YWWWWWWWWWWWWWWWWWW00XfWWeXeWoWXaWWbgreWYH0uXW",
  "WmWWWWYWWaWWWWWWWqm00Xx//yj//lzl+x/zszxmWWl/wT0001645628H00"]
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
  "WWWWWW20mmWmWWWaXWWeWWgXaWWWnefWWWWqgL0iWefWWucemWmkaWnWWoWYciWaWWqmWW00Zn/++/+x///tzz",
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
  "aeWWWamWWWWWWWWWWWWX00YaWWWYeWYWWaWXaWWqYoL0aWYWWemWnXcWWWWYXWWWW00X/xt///vjxx//p/zty+",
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
  "X9600009060G06062D1G260A030107070511050A050A0A170X4060X50A070A070A050808070K070707170N",
  "3001A0010294CJDQ3PAHBO6LGR15K09000215K1A1010E080I90H0081053020630202392043420H30200392",
  "3230201302232V630931132302003720932232302093886060626163616U6qW00aWWWW00XfgWWWaWYqWWWK",
  "0aWWWWWWWqm00l//yjgpxgtbwd//uN0003745628HI00"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_int_muldiv : armIsa.Hints := _decH #[
  "X8600009060V16062X12D0G0X20X007071V0K1U1X4470707070745051G1G070G170G1G070G170717071K1G",
  "4001A00100000000494BUVOGQX0VKX1UKX1PX25T2CD9020654BUVX6COGQX0050008080H90600I104302083",
  "020K3A205322023020M3H205302063A861606263616560616XV6aWWWWWWWWWWWWfWWem0000XebWWWWoWbgm",
  "YWgWWWK0aWWWWWWWWWWWWfWWXm00l/zlnxxt+x/rW/x/h//uN0000B45628HIJKLM00"]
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
  "P3X20G1B110707020507020000010001000100002A060700020X24001K0010074D5C7X28GABC16A0700035",
  "4D5C7X28GAB11501081TK01000206051063030XD2083516V6C60696K0XaWWWYWWaWa00omYWnXgoYo0000l+",
  "e/x+jiWxwxV0000645628H00"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : armIsa.Hints := _decH #[
  "31C0B071001B00102020635204310600804000/N0000345600"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : armIsa.Hints := _decH #["331050100010000000XN0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : armIsa.Hints := _decH #[
  "X43C1501060A06060006000F053818080608141404061414040618180803001936160603094001D0010168",
  "D4G5B7CCAA1136010268D4G5B7CCAA1136010078D4G5B7CCAA1IF13701020404102322063G761616563696",
  "1606461646164616E616hWWYmqbWsWWWW10mWYaWWWWWWWmmWG0eWXYWWWWWWaeeW80nWWaXWeXWWaXW00ld/z",
  "v//////tdl/F00004456200"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : armIsa.Hints := _decH #[
  "A5A180508050109061A0A1001A001001B6aW50m00e0000Z/gV0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : armIsa.Hints := _decH #[
  "964110501050B0M16131001A00103040O90409230O222O01B6aW5000e0000d/gV00011400"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : armIsa.Hints := _decH #[
  "456031B0601020403361616I0000000/V00001400"]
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
  "U3X00X21C110707020507020000010001000100002T0V0U053G1B090700020X07001X10010074K5D7X08X2",
  "ACC16A07000354K5D7X08X2AC11501085TX14K5D7X08X20500009X0UUT4K5D7X08X2ACVVTX11B90101BX0U",
  "UT4K5D7X08X2ACVVTX1X2BX5G0B00021TX101000206061083030XD20L3616V6C606E6C6XWuWWWWWWWWWK0f",
  "WmWWWWWYWWaWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV0000B45628HIJKLM00"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : armIsa.Hints := _decH #["331050100010000000XN0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : armIsa.Hints := _decH #[
  "E542F05150309111A070700111A072001A0010125A94020007060F303101FK230302230323030223092303",
  "02230306E6F6bWWYmY60XWWmmae00meeeYaG0XWWWmY00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : armIsa.Hints := _decH #[
  "964110501050B0M2A161001C0010208029040051063A20531C6gW5000e00YW00X//gV00004456200"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : armIsa.Hints := _decH #[
  "3561316010204024626XA0000080/V00001400"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_lcnf_array_pop : armIsa.Hints := _decH #[
  "546070A1A161001B00102020530204325626q200080a00//F000024500"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : armIsa.Hints := _decH #[
  "D6417170B0C0M0M2A131118050530016001003564A880300023564A8803000204059040E20132G636YrWX5",
  "000meWWbY80nWX40k/l//nxF000024500"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2b_alloc_mpz : armIsa.Hints := _decH #[
  "6300206062C0B0104050041156e000050mG0//H000024500"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : armIsa.Hints := _decH #[
  "7400M000606262603040400517230972290466063656ffW0000L0Y00l//+1000124500"]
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
  "C3707011A0A170102020A000A1001A00100156XW00A0oW50Xa00lWx/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : armIsa.Hints := _decH #[
  "R4C0C1X21T0K0K0G16000D070V000K0C2T06070X2020600061T1K060C3001D0010184U5BGG9CKDDTBX2FK0",
  "8000264U5BGG9CKDDT1660103060200410K3A2063V2063E2656061626363606462696160616XWWWX90eWXY",
  "WW00aWWnaW00YW00Z//ht/+jp/V0000945628HIJK00"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : armIsa.Hints := _decH #[
  "X14A0C071D0D111T1V000A000G0A0A070U000X20D0K1T060701020600061T1T060D0K3001B00103A4X25B9",
  "C6KDDNGHTJVF1PA0A000284X25B9C6KDDNGHTJV1680102060800410H3XI2023F7686261636360606462696",
  "16061606eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70000945628HIJK00"]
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
  "0A0A070B200A0G1C093C0D09161A0K2A0M0A070A170B0M011A0A0A070B0B0A3E0E0105000F460504061A05",
  "041A05041A0504080009460504080916130F0505161606050800410115080609051627030M01B001A00100",
  "0000000000000B24X2612KB202044Y3X6Y0KY4G4X21D401005Y3X6Y0KY4G4X2Y1B2DC502053ZBE734X21B3",
  "01004ZBE734X2ZC1248402025ZBE734X2ZC1ZFF248502033aIAZBEaGB0300005aIAZBEaGBaKFaJ32865020",
  "8040710H3YK230302053B220012043YJ430931N02290122N1U26L636C6L636866606165606461606H61656",
  "A66666C6C646160666K68696aqWXcWWqWWWuWYaeiWXaWWWeYWWWWWWeWmWmeaXWXWYWW10XYWWWWXWXWWqWWW",
  "WfWWWWXWWWXWWWWWWYWWWWWWWWWXW00YeWnWWaWWqWmWgWWWWamWXWamWWWmaYWXeXWWWWoWWbagr80aaWWWWW",
  "aWWWeWWWWWWWWicWeaWWWWWYWaWWWWWXWeWYWW00X/xl+yn/ml+t+h/Xkzz/o//y/szl/+dpxpzdzhr/+x+lnt",
  "WWF0002645628H00"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : armIsa.Hints := _decH #[
  "D3C0C0D056G0G1B09271A173B174001A0010024T5V1B2010054T5X68C9D2Y0YWmWZWWWWWW1V2X2B5020202",
  "A600203040J10I3820230208332606E6oYemYaW10YWWYXWWW00XWaXWmWWG0mYWmWeW00z/tz+l/+V0001845",
  "628HIJ00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : armIsa.Hints := _decH #[
  "O374A0A0A1C000G1B17261G171606062B173606060A1C1B174001X20010024K5D2CG2020034K5D2Y0d///+",
  "NX23CGB303034QX24K5DRG2BC4020204061083N20H39861626861686C60616bWebXXWYmX10mWWWWWWeWW00",
  "eWWeWYWaYW20aXWaaXWYWa10ll//l/x/tv/R0000645628H00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : armIsa.Hints := _decH #[
  "XB3C00150A0101060101000100010528082808081404081404041404140404140414040300192101210103",
  "094001B0010269B4G5D7CE6BA136010269B4G5D7CE6BA136010079B4G5D7CE6BAK11370102040610234204",
  "3A96267636C636467676H6ZaWWfXaaeimWWWW10aWWemWWWWWWWaaWY00YWWaeWWWWWWXYYWX40bWWWmYWeWmW",
  "XWeW00dv//td//////zvx/zN00004456200"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : armIsa.Hints := _decH #[
  "E3720011B172X2171B1C173B2D1C174001T0010024K5G112010034K5G2Y0////SH21B302034HT4K5GIX22C",
  "D4020204021083G20I337696N6qvWqeeXe10YWWWWWWaW00XWWXWWmYX20meWmWeXW10Xz//z/+/xzR0000745",
  "628HI00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : armIsa.Hints := _decH #[
  "A3A050C1A1D352D161C352001B0010124K5G2X2C2020304021083C2043G204346616E616gYmYmq10YWWWWW",
  "W80XWWWeWW40mWWa00Xz///l//N0000645628H00"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : armIsa.Hints := _decH #[
  "N470C001700051701060503060M0104000F3338000938094001A001033BA9C6B0300054BA9C6BO41840101",
  "5BA9C6BO4QF185010506040051063R230302230X32303022308O6064626364666A6iWbfmWWWXWW10aWgWWX",
  "WaaafW00YWbWWWmYYYaqI0aWWWWWXWXWW10/v/m//+/uvxssR0001345600"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : armIsa.Hints := _decH #[
  "ZK351D0D0F25061111070D0A05170011000E4A04161A2A2A0800094A08090J144F18160A030A010303010A",
  "0A0606010A0A0106030A051916060E25081F1F070D0F2503111A070D0F0515261A0605000F111113011113",
  "01111301111800191111180923072B060A0A051614052B0806060803130305J001D0010134C53BF1D30100",
  "34C53BF2DA302044ODRB4C530400006OD4C53S1BFRB18601017OD4C53S1BFUERB187010344CRBXQIXR41E4",
  "01005XR4XPJRB4CXQI2ED502007XTDRB4CXQIXSEXR4XPJ16701007XTDXSEXR4XPJRB4CXQI2A87020154CRB",
  "XQIXR4XPJ2ED502016YUEXR4XPJRB4CXQI1D601006YUE4CRBXQIXR4XPJ2DF602058ZQD4CRBXQIZNEZS6XR4",
  "ZRA18801028ZQD4CRBXQIZNEZS6XR4ZRA18801009ZQD4CRBXQIZNEZS6XR4ZRAZVF18901042b134C1B20100",
  "2b134C2AB202012bCDbD423B2020I04091053Q430O31902043242O0291142O0291X7230B020P3022B0Y863",
  "0N31732P040632N0842712P2142712P2XF231902063F23190206332291E2063XB664616E6366616B6C6762",
  "616861646B606164616B616F61606861646064606460646A646G6661646361606XWYWWWWWmWgWWbYneqWWX",
  "WWbWWgWYWWWWXeWWkWXpbZmWWWqW90YWWWYWWWaWXYWWWWWaaWaeWaWWeWnWWWWWWeWbWWWWXWXWWm00XWWaXW",
  "mWYWWnWWWWWYYWYaWYWWaWemWWWWWaWYmWWWWnemWe20amWWWWWWWWWWWWWWWWWWWXWWYWaWYnieeWWWWWWWWW",
  "WWWaW10lz//tz+//v/+y/////vx/xq/xn/t/k//////p/ul///+ykp/lR0aWWeWWWWWWWWWWWWWWWWWWWWWWWW",
  "aXWWWWWWWWWWWWWWWW003345600"]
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
