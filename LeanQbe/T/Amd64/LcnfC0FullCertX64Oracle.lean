module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rsi, Reg64.r8,
  Reg64.rdx, Reg64.rax, Reg64.rcx, Reg64.r13, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nc), (.gpr Reg64.rsi), (.flag CondCode.c), (.gpr Reg64.rcx), (.gpr Reg64.rax),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rdx), (.gpr Reg64.rdi), (.gpr Reg64.r14),
  (.gpr Reg64.r15), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.r12),
  (.gpr Reg64.rbp), (.flag CondCode.ge), (.slot 1 .w64), (.slot 2 .w64), (.gpr Reg64.r13),
  (.slot 0 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 3 .w64), (.flag CondCode.l),
  (.flag CondCode.le), (.flag CondCode.g), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_lcnf_alloc : x64Isa.Hints := _decH #[
  "X02001010203021405461305130556141302030203340514130203020317B3032250014001022488114201",
  "0124881142010024881274202033G448810300000cbxpoWWqkWWqZoXWpWm00mWWWWWWWWWWXWWWaWWW00eWW",
  "WWWoXWWoWmWaYaYaH0eWaWeWWWWWWWW40X/c////+hz/+h+//txtxsD0000000"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : x64Isa.Hints := _decH #[
  "X4350304060606060304140400040414000404030314000404041400040425020003022354300000001248",
  "51142010B1480100000Xxm+auWaWmXWXWYWW1000YbeYWaWaWmYr20eWWWWeXWWmYWWW00d/////xnlx/t/t+l",
  "uXR0000000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : x64Isa.Hints := _decH #[
  "X965191A061B2C0D040606040D0D0D1D1D0D0D210543160402080706000402020402080402062E04021550",
  "000000234FC9EA1E301005HB4FC9KCEA2D15020244FC9EAKC1E4010064FC9KCX3DEAX512E460201020010c",
  "WWWWWWYuWfWWcWqN0eaWYWmaWYWWWWWWWWW00aYWnWfYgXaWmWWgWYX00YWWWWWWWeWWWWYWW00ltv+y/avXyt",
  "+//+Z/xzV000052345000"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : x64Isa.Hints := _decH #[
  "X535041604481E0615012D0B040606040B0B0B1B1B0B0B2D05441603020115030201262703024000000033",
  "4CG8IE17301015M14CG8IEPD2B45020254CG8X8BIEXAD27350201020210XnmWmXiWamWZWXhmH0aWWW00maW",
  "fWoWeWWbWYaWX20mWWWWaWWWWXWWWW00d+lt/b+h/l//X/xt/zR000022300"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : x64Isa.Hints := _decH #[
  "XI4B0E0B0B0007000C0C1C0C23170E25000547474747030700024703020E0C0605371603020D0805030202",
  "03020D030200020E624H44851BB04000044851BBH4134010044851BBH413401061H40100014H451XUEXVC0",
  "400005H451XUEXVCBB135010AC834130632733852260222834227212214422140221402214YT2319022910",
  "sWWXuWZvy+kWXncWW10oaXWeWmWWXWWmWWWWWWaWWWW00fYWoamfWbWmWgWWWWWYoWWWf00YWWWWXWeaYWWWYW",
  "fW00l/bv+folb/r+l/X/////uh///bV000522300"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : x64Isa.Hints := _decH #["1240001000000070000000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : x64Isa.Hints := _decH #["1240001000000070000000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : x64Isa.Hints := _decH #[
  "L260100040402031303130305100300B3070002430230014001022D47113201002D47113201038431A3060",
  "22A1322600kWXgrhmWmaW00aWaWWWWWaaWW00YWYmWWWXYYWW40cWeWWXmmWemG0Zv/ul///yxx/vL0002000"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : x64Isa.Hints := _decH #[
  "B360304070G060307070703100000000010Xe40q20bWW00Z/+dR0000000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : x64Isa.Hints := _decH #["3342602000D000YG000XwV0000000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : x64Isa.Hints := _decH #[
  "6250435150335200140010214814101000ZmZG0YW20aXa10mWG0dtztT0000000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : x64Isa.Hints := _decH #[
  "G3504000400434343430403000243040230000000136748511430100367485114301000dWWldpvuW00aWYW",
  "WWWWWY20YWXeWWWWWn10aXWmeWe00Xv/yd////+jT0000000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : x64Isa.Hints := _decH #[
  "A25000400A403000234023000000012514814201002514814201000uWbgriW00eWmWWWWX20aWgWWWWeH0eX",
  "WWWaa00Zp/X////cT0000000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : x64Isa.Hints := _decH #[
  "746060302030318200130010135C744H03000504311026C2309020A90231A022A1000eG0aA0XW00l/tB000",
  "21200"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : x64Isa.Hints := _decH #[
  "E5606030602030303020303150828200130010146C845I4H04000706326311028L2309020A92231A022A14",
  "231A022A10uWWWW00aXWG0eYWqA0miW00X//lx+tB00031200"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : x64Isa.Hints := _decH #[
  "62514040806041001400100090002000ZlR0000000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : x64Isa.Hints := _decH #[
  "62514040806041001400100090002000ZlR0000000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : x64Isa.Hints := _decH #[
  "63514040808061001400102723090229009040XW2000Xz/R0001000"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : x64Isa.Hints := _decH #[
  "G350404150417070807040806040303041001400102C4319308022800f1040aWW20XWeW00Z/d/xR0002000"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : x64Isa.Hints := _decH #[
  "A3504430202150743020220014001032485114201000ZuWdG0XWW20XeWom1000dyl+u/T0000000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : x64Isa.Hints := _decH #[
  "2620210014001030633A32831102309040A929000000K000X+70004000"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : x64Isa.Hints := _decH #[
  "D520105222D12231D07240234014028BA1172010064E588BA1697C2746020184E588BA1D4C7697C1D80101",
  "9697C4E588BA1D4IDC713901010802A0480310160XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL00003234",
  "00"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : x64Isa.Hints := _decH #[
  "D3521140403004B0B031402340130014001012675113201003675148234302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T0000000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : x64Isa.Hints := _decH #[
  "E5603050413070057021D17031402400140010166E7C488B51A3146010156E7C488B512345020186E7C488",
  "B51J4M7I31D801010402A0380XYZWW00mWmWWG0eWeXW9000/d/lz/D000022300"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : x64Isa.Hints := _decH #[
  "A36040403005B0B03140220014001013675148234302000pW00eWW00aWX1000lp/zT0000000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : x64Isa.Hints := _decH #[
  "Q5106060J0J040523180347070B110107010D070B0D0D0402290240014001029E4EK8A4H9I5FDJ7C6E1990",
  "1019EK8A4H9I5FDJ7C6EH91D90100BEK8A4H9I5FH9DJ7CL3K86E2D4B02040805702A03800604326311B230",
  "9222810mWXcXWW00eYWWWWWW00aXWWWWWmK0Y00/py////++N0003623450B00"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : x64Isa.Hints := _decH #[
  "XV620J02030C0J0E0510122312271F0103030327022312271F0103030327022312271F0103030327022312",
  "271F0103030324030012222312271F010303032402E0014001008596D98FJECGE7A8B14801008596D98FJE",
  "CGE7A8B14801008596D98FJECGE7A8B14801029596D98FJK4ECGE7A8B1390101A596D98FJK4ECGE7A8BP31",
  "7A0101A596D98FJK4ECGE7A8BX6713A0101A596D98FJK4ECGE7A8BXB317A0101A596D98FJK4ECGE7A8BXO7",
  "13A0101A596D98FJK4ECGE7A8BXT317A0101A596D98FJK4ECGE7A8BYA713A0101A7A8B596D98FJK4ECGEYF",
  "317A01039596D98FJZ24ECGE7A8B1390101A7A8B596D98FJZ24ECGEZ7317A01010A05A04609101C0C80cWi",
  "ZWWWuXmiZWcXmiWucXmZWuWW00YWWXWeemWWaXWWWmaWWYWmWWeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00",
  "YWaXWWaeWmaXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//z/l//tzvqH0000623450B00"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : x64Isa.Hints := _decH #[
  "L5606010308080403004D1B030304021C2C18080C2C30014001023895C6A13301007895C6AB1E8774E2347",
  "02030A04705808A02603112308022800ZWZWWsWW00YWWWW00XWWaW90XYXWXWWa00d///y//t/D0001423450", "0"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : x64Isa.Hints := _decH #[
  "J500106080B0B005D0D17070D0D023934041909300140010258EA17C4H6905000078EA17C4H69C8EB23470",
  "2040603702A04842311S2211623060kyWayW00mWWW00eWWe90mdiWmWY00X////d//lD0002323400"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : x64Isa.Hints := _decH #[
  "X966060606040307040B08142J2E0D0D43070D0D0402151G0504030407040A05431D03070402040A052590",
  "000000265E4L8B9C6F790600029J8JH4L8M9C6F79IBIK1E90100BLNJ8JH4L8M9C6F79IBIKKI1AB0100CJ8J",
  "HOJLN4L8MKI9C6F79IBIK2AEC0200EREJ8JHOJLN4L8MKIPAIBIK9C6F791DE0100EPAREJ8JHOJLN4L8MKI9C",
  "6F79IBIK2D4E0202EREJ8JHOJLN4L8MKIPA799C6FIBIK0E0003EREJ8JHOJLN4L8MKIPA799C6FIBIK274E02",
  "0B0802C04A00803642351B23472230702311322A504339323P42112700421127004211270V42942620XWWY",
  "uWWWWWWuWuWWW00eYWWWmWYWaWWWWWWf00aXYWWeWXfYWWWWWWaL0eWWYWWWWYeWWWWW00ltzv//l/zjv///+/",
  "/sL0006623450B00"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : x64Isa.Hints := _decH #[
  "Q360606160E1013170602030209090J0J0F0F155504022E051402300140010864IIHSFO9LKQJ3EAC603018",
  "4IIHSFO9LKX2CQJX0E1A80106040380269232132212G430A318D2059C20290aWWWXeY00XWWWWWWWWW00mma",
  "eaWaqYaL0eWYWWYmWWW00//+k/plt/stxs50003623450B00"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : x64Isa.Hints := _decH #[
  "J500006060606020C0119090J0J0C0F254O1515300140010254K6E845H7C05000454KIAK9OFMJ2EC502070",
  "631630103802029J205962029A2039F202932029000XWaWWWWWWa00mYXWmWXeoK0gWWW00//+/xz+//nkwN0",
  "002623450B00"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : x64Isa.Hints := _decH #[
  "XF4620000B010114040B0B26060606060606061P041O041604061O0C0C361O0D0D16063P55160004210127",
  "0407070704100140010O043180261436A34102329040792926233706309019292143292731235704319069",
  "020A9U233A0208912261022759233A020891226102275522618233A02089D234162029223060mWWWWWWWWW",
  "WWWWWWWW00YWWWWWWWWWWWWWWWWWW00XfWWeXeWoWXaWWbgreWYH0XmXWWWWWWWYWWaWWWWWWWqm00///yj//l",
  "zl+x/zszxmWWl/wT00071200"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : x64Isa.Hints := _decH #[
  "YM46060606062000020D0B0D0D14040B0B213616030D0300000101000404042B0B3516030403100004042B",
  "0B360304070707070415110108163304040304040407040303030304022704151404051707140101010706",
  "04200140010K173171010QA833132631A308023490407929482367063590C9294122761436734902309040",
  "792625633130831A322A13231C1234AA2329020690229202307G834A31933130872329020690229202307O",
  "230852280I2308122800aYeaWWWZmamWaWWWWoWWWWWaWWWWWW00XWWWWWWWWWWWWWWWWWWWWWWWWWWWWW20mm",
  "WmWWWaXWWeWWgXaWWWnefWWWWqgL0uWWXWXmcfmWWmWWnWWWWYciWWWWqmWW00Xt/++/+////tz//l//Zzt//+",
  "jlj///utW10007000"]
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
  "845021600021606063001400100448516773040003448516773040000000oWI0befe9000l/mlbl50000000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : x64Isa.Hints := _decH #[
  "XD360606061600230706061B0101251001132703024404041504041604070G040G0O07040O040304046507",
  "022704200140010C2486702000H86321316308523390208912261G4321308323190228002339023197230A",
  "422A0X0430931A022A1122805228082308122800YWfimWWWXXWhWWWYWWWWW00nWWWWamWWWWWWWWWWWWX00e",
  "mWWWYeWYWWaWXaWWqYoL0mWWWXWmWWWcWWWWWXWWWW00d/k///tvjxx//p/zt/+duu10004000"]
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
  "XB600002010401011C0A040423040C01060605170404050404160O030P04060406040D0707060906060616",
  "0Q300140010294IJAQCP4HEO3LMR159090002159141010G0833A3183210460202992309020391229012349",
  "020290206992309040A9290X0430931A02089420A9220A922309020A9000aWWWW00XfgWWWaWYqWWWK0aWWW",
  "WWWWqm00l//yjg/xgtdwd//uN00054234500"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32)]

@[expose] def hint_lcnf_int_muldiv : x64Isa.Hints := _decH #[
  "XD600002010F0401011C0A210C0C0406060F0F0F0E0E1O4606060606450511170101160417010116061606",
  "0F0F11300140010494IURONQLVFX1EKAPC5M2919020654IURX69ONQL05000I0833A3083463210202902039",
  "A2049123120202922332743602A124359306420490206912260O60A9223295342232954222334223295H23",
  "59060A922329500000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zln/x/+x/rW/x/h//uN0007523",
  "45000"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80)]

@[expose] def hint_lcnf_int_op : x64Isa.Hints := _decH #[
  "F460606060606060600021606060606200140010844851677304000000000bgmorgL000Z/////mW+gWW100",
  "00000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : x64Isa.Hints := _decH #[
  "715160304050203100000000080fX20amH000lokT0000000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : x64Isa.Hints := _decH #[
  "82516030406000203100000000080XaX20omH000d+ekT0000000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : x64Isa.Hints := _decH #[
  "G3504000400233333331403000223140230000000136748511430100367485114301000gWXjjjeW00aWaWW",
  "WWWY20YWYmWWWWn10eWWWWe00Xv/ul///+jT0000000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : x64Isa.Hints := _decH #[
  "I430D05040204140202004B0202040204020430014001033517C830300006517C839D486714601010202A0",
  "XuWe00eWWWW80aqWrW4000+/od+nzN00001200"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : x64Isa.Hints := _decH #["0010409630900000000030001000"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H0002000"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : x64Isa.Hints := _decH #[
  "P3A0E111706060205060200000700070007000028040600020A40019001008484H5C7A8EA1C76408000364",
  "84H5C7A8EA117601081T90100040409802662311X52306020490K0XaWWWYWWaWa00omYWnXgoYo0000l+e/x",
  "+jiWxwxV00024234500"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : x64Isa.Hints := _decH #[
  "224061001400103020215230902290010804000/N00011200"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : x64Isa.Hints := _decH #["334010100010000000XV0000000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : x64Isa.Hints := _decH #[
  "T37151414040004003414043414043414043414040304001234140403024001C0010148C48517713401004",
  "8C485177134010048C4851771340105263213063180402928142260B2212022126B6F6767676H6bmWWtYyh",
  "niWWq10eWXYWWWWWWWWmWG0aWWnWWWWWWWeeW80mWmYWeXWaaWW00dp/+y///////dl/F00031200"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : x64Isa.Hints := _decH #[
  "954180B0B050702240410014001000cW50m00e00YW00Z/hV0000000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : x64Isa.Hints := _decH #[
  "86D1403030507003310014001044231A52308222A1022800cW5000e00YW00d/hV0002000"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : x64Isa.Hints := _decH #[
  "35327030202308422800Q0000080/V0001000"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : x64Isa.Hints := _decH #[
  "J46141B060507031603060706040604060406042001400101551A4CB7367050002F2306422600K0a20o100",
  "0Xnnh+xT0001000"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_r2_alloc_array : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H0002000"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : x64Isa.Hints := _decH #[
  "S3F0A1C1706060205060200000700070007000044053813020600020F70019001008484N5E7F8AACC76408",
  "000365E484N7F8AAC17601085T94N5E7F8A0500007X045E4N7F8AACT913701019X045E4N7F8AACX23X58T9",
  "0900021T90100050409803662331X62049B632930A311062922A02110XWucWWWWWWWWK0fWmWWWWWYWWaWa0",
  "0aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV000452345000"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : x64Isa.Hints := _decH #["334010100010000000XV0000000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : x64Isa.Hints := _decH #[
  "B5D3515030234060600340620014001012549D02000702096K230902290323090229092309022900dWWZmY",
  "E0XWWmmae00meeeYaG0YWWXWW00X+/lllxsV0001000"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : x64Isa.Hints := _decH #[
  "86D1103030507004110014001080630707A096963213373083228002273023190229102319022910kW5000",
  "e00aW00X//hV0004000"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : x64Isa.Hints := _decH #[
  "253330202308522800XQ00000G0/V0001000"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : x64Isa.Hints := _decH #[
  "443060731100140010302311A2309022900y200080e00//F0002000"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : x64Isa.Hints := _decH #[
  "A861607030000412805053001400100354488B030002354488B03000402096D431A30832280222A10XtWX7",
  "000eaWWbY80oWW00dlt//nxF0002000"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : x64Isa.Hints := _decH #[
  "6300204042701036430631822281022600e000050mG0//H0002000"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : x64Isa.Hints := _decH #[
  "6400000040428048630832A3162228022261122A20jfW0000L0aWY00l//+10003000"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : x64Isa.Hints := _decH #["612040204020400000000000Y10000000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : x64Isa.Hints := _decH #[
  "X322020204040404140404041404040411010104040414040404110101040404110101011001400100A965",
  "65646465646464626mWmeWeaYW0000L000l/////////+10000000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : x64Isa.Hints := _decH #[
  "K301404160306030100070400010601060401000410014001000X4000o10eWWW00+jgchT0000000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : x64Isa.Hints := _decH #[
  "XI300804041603060306030601001303170711010404030304070701070401001303170704040303040704",
  "010013030404030410014001000mWWoWWWfaWWX00aWWWmWWWXYWW00YWWWeWWWWnao10XXWWaWmWWeWW00//v",
  "///d///+iohT0000000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : x64Isa.Hints := _decH #["2300400000001000XT0000000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : x64Isa.Hints := _decH #[
  "A360604140416040200021001400101020980XW00aWWA0ooW50a00X+ex/H0000000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : x64Isa.Hints := _decH #[
  "R4E0E1B1A04040913000706030008082A01060B020100011A1801083001A0010184M5CG99EK7DABBF40800",
  "0264M5CG99EK7DA116010C0404802696341327319020893229112272122724433A30812280022A3F205912",
  "301022100XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+jp/V00054234500"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : x64Isa.Hints := _decH #[
  "X1440E0619091B131D000400070404060F0008080A1301060B02010001131801080A3001C00103A4N5C9E6",
  "AD9N7H3JDFBP40A000284N5C9E6AD9N7H3JD118010804058026M23318631A32C30812280142A12C2E20091",
  "2301022100eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf7000452345000"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : x64Isa.Hints := _decH #[
  "N400614041B0B060606070317031604050703160406060610014001000aG080XgWaWWrW5000dyZts/+X/L0",
  "000000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_lcnf_string_pos_op : x64Isa.Hints := _decH #[
  "XR6E0E060606060606160C0206240404050C160C0024041F020F050F140204050E00040A1C023C09021118",
  "0F240004060C1609000719090C160C00073001C0010C4XJKXBFXKA4H19401005XJKXBFXKA4HXHE29C50207",
  "0202AXV430931102029B22801202942029U20290aWWaXWWWWWWmecXWXmYWW10mWWWWWWWWWWWXW00YeWYeWW",
  "WeYXWWWWoWWbagr80ZWWWWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF000252345000"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : x64Isa.Hints := _decH #[
  "D3E0E0A056F0F1C0226141633164001400100248591C2010044K5H8E9A29C40202024C0020602046423011",
  "231412009020B9A22410oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V0002623450B00"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : x64Isa.Hints := _decH #[
  "O364808081E00091C162119161101012C16310101081E1C164001J0010024F5A2E92020024F5A3E9C20303",
  "4QJ4F5AR92CE4020204056001N20B90bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW2000ll//l/x/tv/R00006",
  "23450B00"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : x64Isa.Hints := _decH #[
  "X43700151404140400040024042404240424042404240424042404030400122404240403024001C0010249",
  "C485177134010049C485177134010049C4851771340105463213063180402928142260C2212022120XoWWZ",
  "cciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp///////vx/zN000",
  "31200"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : x64Isa.Hints := _decH #[
  "D3620071116461C1C16392E1C164001A0010024J5F172010024J5F271202033HA4J5F2CE30202040060B1G",
  "20590qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR0000623450B00"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : x64Isa.Hints := _decH #[
  "834050E3C352E2C35200140010124F5A2932020404056001C2049M2309022900bXmYmy10XWWWWWW80mWWeW",
  "W40mWWe00+///l//N000152345000"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : x64Isa.Hints := _decH #[
  "M460100160005160B03050D03000B1005C3080002330240014001033B491670300053B4916713301003B49",
  "167133010866331318326022623228102281F230906290262281XB2309022900ZWWzxsWeWWXWW10XWYWWWW",
  "WWaaafW00mXeWWWYmYYYaqI0XWaivoWWXWWWW00d+lyd///u/uvxssR0004000"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : x64Isa.Hints := _decH #[
  "Z8351E0E3503360E04051600200544444444030400024403020A451414150017171707171707171707171B",
  "07001217171B022E240B0D0B080D0D080B0B0404080B0B08040D0B0512140403250736090405250B360904",
  "0529062C070404051125270408080B01110105H001E0010124F511E2010024F512E4202044NE4FQC510400",
  "004NE4F51QC13401004NE4F51QC13401055XU1XUKXTAQC4F239502017Y5E4FQCXU1XUKY03Y641B701007Y5",
  "E4FQCXU1XUKY03Y641B701007Y5E4FQCXU1XUKY03Y641B701057Y194FQCXU1XUKY03XTA14701007Y19Y03X",
  "U1XUKXTAQC4F2B77020154FQCXU1XUKXTA239502016a934FQCXU1XUKXTA294602052b194F1C201002b194F",
  "24C202011bCE21C1020F02001P230602029422600226002260XD43090696231A040392A18226002260ZF23",
  "0602039G2039I20392bH6XU6aWeWeWWYWZmWdWXWWWWWuWbWWXeqgbWWmnWWyWXy+ldWaWWyY90eWWWeWWWWYW",
  "WaWemWWWWYWWnWWWWWWYWeWmWeWWWWWWWWmWm00aWWmaYWXWXYWYWaeWWWWXWWemWWWWXXWaWeWbWWWWWXeqeW",
  "e20mWWWWWWWmWXWYWXWaWeWWmWeaYXWmWWWWWWWmaYXWWWWWaW00X/t/+/tx/zdzwlx/tl////y//kl////yz/",
  "t/d/m/////ykdf/lR000252345000"]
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
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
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
