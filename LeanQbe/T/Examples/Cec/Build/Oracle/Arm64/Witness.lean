module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X9)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_pch : armIsa.Hints := _decH #["440110203100213002001664000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : armIsa.Hints := _decH #[
  "G34450607080505050803090606043A08300319800340039830034035B412Y0aWWWWW0C398330341040010",
  "124E6160606G0mWXa00mgmWo10mW00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : armIsa.Hints := _decH #[
  "G3043090308080B0B080D1A050700060D200319D0034045E412Y0aWWWWW0C2Y07F39D54034104031012366",
  "1686mWG0mWW00XYfWW10te00Xzxb//T0000000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : armIsa.Hints := _decH #[
  "7BA0GBA0G0H020I300319G0034324J5K2LG2022034J5K7M4LHIG344E308045062071089540A2061A20611P",
  "600eamY80aWWW0000l/o//lV00007876BAC400"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_skip_lits : armIsa.Hints := _decH #[
  "6523726572L042002190020447G4J5K8I29L48201080BD0A50710891N600XYYWmI0meYY1000X+llxxT0000",
  "5876BA00"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : armIsa.Hints := _decH #[
  "7425L068L0G0I04200319G0030337H4J5K39IG31323060C507108932062A20622L60600mfWaI0eWXW10XWW",
  "W00dd/z/T00006876BAC00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init : armIsa.Hints := _decH #[
  "I1A0318151B11190A0A0A12070D060D060D0620011001000000001020190grgWWmYr8000bbeW10mWW00Z//",
  "///grrl/T0000000"]
@[expose] def ext_wc_init : List (SigEntry × Nat) := []

@[expose] def hint_wc_parse_hdr : armIsa.Hints := _decH #[
  "C1J1KXB6010508050805029A012001100100000000C02069H2342523025231252352363223310214236202",
  "3722238242204262E02312F2D82552D62072E82XR616YngrgmWWWWWWWWWWW20XaofaofaG0aWmWWWWWWWWW0",
  "0ZeWWWWWWWWWW00d/t///mW//////////V0009387600"]
@[expose] def ext_wc_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_wc_layout : armIsa.Hints := _decH #[
  "X729090303030909150505050518080808081B3D0D0D0D0E0E0E0E0E0E0E1N041E0E13191518181D100110",
  "0100O460606064606460676060606060606060666262626262626YfaofYWWzWme1000eWWWWWW00/sakdYO0",
  "X/////Z//////V0000000"]
@[expose] def ext_wc_layout : List (SigEntry × Nat) := []

@[expose] def hint_wc_load_latches : armIsa.Hints := _decH #[
  "P1G1I13111O1M0M0M1P1Q0102670011030A025A0A09090A7K045001100100000000000000008MR5G7IHM4J",
  "DOLQJP33KH8X9364AMR5G7IHM4JDOPKLQTLJP33H1Ah936602089L230914062021F20C222021522505C646E",
  "6G6D6YyWWWWXWWXerA0XWWWWWWWWmWWW00mWYbWXegWeWW00eXmWWWWWWYW00l+l/xn/ylh/l//V0001A876BA",
  "C4GHI00"]
@[expose] def ext_wc_load_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_load_lits : armIsa.Hints := _decH #[
  "C3K1L131H0H020H3726575I0440011001000000000000000464G6M5O7K9LGH23I6X2224060420G10A9D208",
  "2D2082420212C6Q6dWWWWWXA0YWeeWmmm00XWXWaYWe00ZWWWWWW00/y/z/tx/lV00008876BAC4G00"]
@[expose] def ext_wc_load_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_skip_jf : armIsa.Hints := _decH #[
  "91K1L131I0I0I1565052001100100000000102089186aWnA0YXaW0000a00Z////V00004876B00"]
@[expose] def ext_wc_skip_jf : List (SigEntry × Nat) :=
  [(("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48)]

@[expose] def hint_wc_load_ands : armIsa.Hints := _decH #[
  "L1I1G191M111O1H0M0M022L0L3A070L370301313K0440011001000000000000000064JFOHH5I7GJM29K6X2",
  "221020897D6065686565646yyWWWWYrA0eWWYWeWWW00aWWebWXWW00iiWWXWeW00d/p//ln/z//V00008876B",
  "AC4G00"]
@[expose] def ext_wc_load_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_wc_load_aiger : armIsa.Hints := _decH #[
  "G310A01191318080815053903291329133001100100000000114J010001020891F6XebWeYbe80YeWWWXWWW",
  "20X00mW00Z////////zV00001800"]
@[expose] def ext_wc_load_aiger : List (SigEntry × Nat) :=
  [(("wc_load_latches", [i64], [.bool]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("wc_load_lits", [i64, i64, i32], [.bool]), 80),
   (("wc_skip_jf", [i64], [.bool]), 112),
   (("wc_load_ands", [i64], [.bool]), 80)]

@[expose] def hint_wc_wit_head : armIsa.Hints := _decH #[
  "42J1KC1062001100100000000302069F2302422200XemWW50aof00YWWW0000X/x///V0001387600"]
@[expose] def ext_wc_wit_head : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_wc_parse_bits : armIsa.Hints := _decH #[
  "D411913022035030A0A0A48042060011001000000000000000055B81A94J6D2385G2237L35B81A94J6DI80",
  "7Z00007L35B81A94J6DI807Z0001060E20010892J6H6uiWaWWL0YmWXWWWq00XWeWWrWeY00eaWWWW00Zz/d/",
  "+X/lxV00001800"]
@[expose] def ext_wc_parse_bits : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init_state : armIsa.Hints := _decH #[
  "M2119131D1E1N022038032B0A0A0A1A08080A1A1504205001100100000000000000006GNEE61894JCD2356",
  "X02238P3GNEE61894JCDM508c0001020893P6D6E6XWmYWceWXgL0gWWWWmWWXeW00aXWeaWgmWmaW0000lty/",
  "lttW/+/t/V00001800"]
@[expose] def ext_wc_init_state : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_eval_frame : armIsa.Hints := _decH #[
  "ZI2S1N1T1915130802060E1B4D0B0D4B0B0D4B0B0D4B0106041B4D01040S0S02060N153805350B2B08080B",
  "080B0B0828050508050808052B080B0B05083B08380E2E0B0B0E0B0E0E0B2B08080B080B0B052E0B0E0E01",
  "0604153805350B2B08080B080B0B0828050508050808052B080B0B0104605ATC9G36S8N05P0007AT6S8NC9",
  "E5H8G3117X71128AT6S8NC9E5H8KEG3118Z711300000004ATC9XUSG311451125ATC9XUSG3Y1N115L110X4D",
  "666166606660666066676664606666686965646061656869656460616C6869656460616XmXmXppmWWuWuWv",
  "vuXmXmXppmWWXyWXydm+ZuWXgL0eWWWWWWWWqWWWWWWWWWWWWWWWWoXWWbWWWWWWWfWW00aWWWWWWWWgWWWWWW",
  "WWWWWWWWWWfWmWYmWWWWWWamW00eoaoannmWafYfYeuueoaoannmWeWqWWqYmgXeWWW00Zp////////X//////",
  "//////////b+l/ul//////o//V0000000"]
@[expose] def ext_wc_eval_frame : List (SigEntry × Nat) := []

@[expose] def hint_wc_check_cons : armIsa.Hints := _decH #[
  "P2B15180201092901010901090A0641032301010301030A090440011001000000000000000236BA8851931",
  "1103E6I666ZdWWcWL0aWWWWWWa00YeWWYmWY00afZWeoW00/vd//wl/xV0000000"]
@[expose] def ext_wc_check_cons : List (SigEntry × Nat) := []

@[expose] def hint_wc_step_state : armIsa.Hints := _decH #[
  "Y82N191315020108280101080108080601060E02481B2B08080B080B0B083B1D2D0B0B0D0B0D0D083B1D2D",
  "0B0B0D0B0D0D083B1D2D0B0B0D0B0D0D010604481B2B08080B080B0B0104400000001000000046NC5A3891",
  "14111256NC5A389SE115H110JG6464636D64616964616964616964616G64616ctWWWjkWZhmWwyWctWWWWuY",
  "L0eWWWYmWWWWWWWWWWWWWWemWWm00aWWWXeWWWWWWWWWWWWWYaeWWe00eoYWWnaaafXXYeeeoYWYXYeW00dp//",
  "/yd/////////////xpl//lV0000000"]
@[expose] def ext_wc_step_state : List (SigEntry × Nat) := []

@[expose] def hint_wc_drain_frames : armIsa.Hints := _decH #[
  "I2K1L1104110A1909131104210A090903110440011001000000000000000338L4J6K1130101020892F6F6Y",
  "WYemL0emWWmWa00aWeaWYY0000X/t/lt/xxV0000387600"]
@[expose] def ext_wc_drain_frames : List (SigEntry × Nat) :=
  [(("wc_parse_bits", [i64, i64, i32], [.bool]), 16)]

@[expose] def hint_wc_run_frames : armIsa.Hints := _decH #[
  "O2K1L11193G3I1G0G0G0104210A09090321110101020104113001100100000000054J8LOGKI6K115C10102",
  "0892H6C6XWWXWYzwL0mWaeWWWWW00emWWaYWWW00eWWWWiWu00d/kl//tx///V00005876BA00"]
@[expose] def ext_wc_run_frames : List (SigEntry × Nat) :=
  [(("wc_parse_bits", [i64, i64, i32], [.bool]), 16),
   (("wc_eval_frame", [i64], []), 0),
   (("wc_check_cons", [i64], [.bool]), 0),
   (("wc_step_state", [i64], []), 0),
   (("wc_drain_frames", [i64], [.bool]), 48)]

@[expose] def hint_aig_check_witness : armIsa.Hints := _decH #[
  "12A2001100100000000112089000YfaG02000d///R00001800"]
@[expose] def ext_aig_check_witness : List (SigEntry × Nat) :=
  [(("wc_init", [i64], [i64]), 0),
   (("wc_parse_hdr", [i64], [.bool]), 176),
   (("wc_layout", [i64], [.bool]), 0),
   (("wc_load_aiger", [i64], [.bool]), 128),
   (("wc_wit_head", [i64], [.bool]), 48),
   (("wc_init_state", [i64], [.bool]), 16),
   (("wc_run_frames", [i64], [i64]), 96)]

@[expose] def hints : List armIsa.Hints := [hint_fd_pch, hint_fd_pnum, hint_fd_pvarint,
    hint_fd19_hdr_tail, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_wc_init,
    hint_wc_parse_hdr, hint_wc_layout, hint_wc_load_latches, hint_wc_load_lits, hint_wc_skip_jf,
    hint_wc_load_ands, hint_wc_load_aiger, hint_wc_wit_head, hint_wc_parse_bits,
    hint_wc_init_state, hint_wc_eval_frame, hint_wc_check_cons, hint_wc_step_state,
    hint_wc_drain_frames, hint_wc_run_frames, hint_aig_check_witness]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness
