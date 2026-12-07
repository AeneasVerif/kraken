module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 0 .w64), (.gpr ((XRegOrSp.reg (XReg.X9))))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_pch : armIsa.Hints := _decH #["440110203100213002001664000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : armIsa.Hints := _decH #[
  "G34450607080505050803090606043A08300319800340039830034025B41398320341040010124E6160606",
  "G0mWXa00mgmWo10mW00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : armIsa.Hints := _decH #[
  "G304309030B0B0C0C0B081A050700060820031980034025D41398520341040310123661686mWG0mWW00XYf",
  "WW10dW00Xzxb//T0000000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : armIsa.Hints := _decH #[
  "7BA0EBA0E0F0G02300319E0034324H5I2JE2022034H5I7K4JGFE344E308045062071089540A2061A20611L",
  "600mamY80eWWW0000l/c//lV00007876BAC400"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_skip_lits : armIsa.Hints := _decH #[
  "6523726572J042002190020447E4H5I8F29J48201080BD0A50710891N600XYYWmI0meYY1000X+llxxT0000",
  "5876BA00"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : armIsa.Hints := _decH #[
  "7425F068E0F0J04200313F0030337G4H5I33JF31325060C5071089340B202122021740A2021220212L6060",
  "0mfWaI0eWXW10XWWW00dd/z/T00006876BAC00"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init : armIsa.Hints := _decH #[
  "I1A0318151B11190A0A0A12070C040C040C0420011001000000001020193O62626YrgmWWmYr8000YfbbeW1",
  "0XamWWW00/////varrl/T0000000"]
@[expose] def ext_wc_init : List (SigEntry × Nat) := []

@[expose] def hint_wc_parse_hdr : armIsa.Hints := _decH #[
  "C1H1IXB605080B080B08029A032001100100000000J32309E2312523225233252352363413620214237202",
  "382223924229122202022E312236422501229232295322D712208122092XR616YngrgmWWWWWWWWWWW20Xao",
  "faofaG0aWmWWWWWWWWW00ZeWWWWWWWWWW00d/t///mW//////////V000A28700"]
@[expose] def ext_wc_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_wc_layout : armIsa.Hints := _decH #[
  "X729090303030909150505050518080808081B3C0C0C0C0D0D0D0D0D0D0D1L041D0D13191518181C100110",
  "0100O460606064606460676060606060606060666262626262626YfaofYWWzWme1000eWWWWWW00/sakdYO0",
  "X/////Z//////V0000000"]
@[expose] def ext_wc_layout : List (SigEntry × Nat) := []

@[expose] def hint_wc_load_latches : armIsa.Hints := _decH #[
  "P1F1J13111M1G0G0G1N1O0102670015030A025A0A01010A7H045001100100000000000000008MP5F7JHG4K",
  "DMLOJN33HE8X9364AMP5F7JHG4KDMPHLOTIJN33E9Ah936602049L230914072021F20A222021522105C646E",
  "6G6D6YyWWWWXWWXerA0XWWaWfWWWmWWW00mWYbWXegWeWW00eXmWWWWWWYW00l+l/xn/ylh/l//V0001A876BA",
  "C4FGH00"]
@[expose] def ext_wc_load_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_load_lits : armIsa.Hints := _decH #[
  "C3J1F131E0E0E023726575I0440011001000000000000000464M6G5K7J9FFE23I6X2224060C20410F9D208",
  "2D208242021286U6dWWWWWXA0YWeeWmnW00XWXWaYWm00ZWWWWWa00/y/z/tx+/V00008876BAC4F00"]
@[expose] def ext_wc_load_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_skip_jf : armIsa.Hints := _decH #[
  "91I1J131101011565052001100100000000202089A2309186aWnA0YXaW0000a00Z////V0001387600"]
@[expose] def ext_wc_skip_jf : List (SigEntry × Nat) :=
  [(("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48)]

@[expose] def hint_wc_load_ands : armIsa.Hints := _decH #[
  "L1J1F191G111M1E0G0G022I0I3A070I370305353H0440011001000000000000000064KFMHE5J7FJG29H6X2",
  "221020497D6065686565646yyWWWWYrA0eWWYWeWWW00aWWebWXWW00kiWWXWeW00d/p//ln/z//V00008876B",
  "AC4F00"]
@[expose] def ext_wc_load_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_wc_load_aiger : armIsa.Hints := _decH #[
  "G310A01191318080815053903291329133001100100000000114H010001020891F6XebWeYbe80YeWWWXWWW",
  "20X00mW00Z////////zV00001800"]
@[expose] def ext_wc_load_aiger : List (SigEntry × Nat) :=
  [(("wc_load_latches", [i64], [.bool]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("wc_load_lits", [i64, i64, i32], [.bool]), 80),
   (("wc_skip_jf", [i64], [.bool]), 112),
   (("wc_load_ands", [i64], [.bool]), 80)]

@[expose] def hint_wc_wit_head : armIsa.Hints := _decH #[
  "42H1IC1062001100100000000302069F2302422200XemWW50aof00YWWW0000X/x///V0001387600"]
@[expose] def ext_wc_wit_head : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_wc_parse_bits : armIsa.Hints := _decH #[
  "D411913022038030A0A0A45042060011001000000000000000055B81A94H6C2355G2237L35B81A94H6CI50",
  "7Z00007L35B81A94H6CI507Z0001060E20010892J6H6uiWaWWL0YmWXWWWq00XWeWWrWeY00eaWWWW00Zz/d/",
  "+X/lxV00001800"]
@[expose] def ext_wc_parse_bits : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init_state : armIsa.Hints := _decH #[
  "M2119131C1D1L022038032B0A0A0A1A08080A1A1504205001100100000000000000006GLED61894HCC2356",
  "X02238P3GLED61894HCCM508c0001020893P6D6E6XWmYWceWXgL0gWWWWmWWXeW00aXWeaWgmWmaW0000lty/",
  "lttW/+/t/V00001800"]
@[expose] def ext_wc_init_state : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_eval_frame : armIsa.Hints := _decH #[
  "ZK2C1Q1D191513080206021B4L0B0L4B0B0L4B0B0L4B010B06041B4L01040C0C020602153805350B2B0808",
  "0B080B0B0828050508050808052B080B0B05083B08380L2L0B0B0L0B0L0L0B2B08080B080B0B052L0B0L0L",
  "01050604153805350B2B08080B080B0B0828050508050808052B080B0B01046000000005ADC9G36C8Q05P0",
  "007AD6C8QC9E5H8G3117X71107AD6C8QC9E5H8G3117X71164ADC9XVCG311451104ADC9XVCG31145110X4D6",
  "A6660666066606660676664606F68696564606165686965646061606C6869656460616ZWZWZddWWWuWuWvv",
  "uXmXmXppmWWWlWWdm+ZulWWXgL0mWWWWWWWXWWWWWWWWWWWWWWWWWWmeWXWWWWWWWWXWW00eWWWWWWWWqWWWWW",
  "WWWWWWWWWWWgeaWWqWWWWWWWqmW00XmXmXppWYWiWiWiyuWuWuWvvmWYWbmYYuhXibmWWW00dd///////+Z///",
  "/////////////Xlp/+Z//////+Y//V0000000"]
@[expose] def ext_wc_eval_frame : List (SigEntry × Nat) := []

@[expose] def hint_wc_check_cons : armIsa.Hints := _decH #[
  "P2B15180201092901010901090A0649032309090309030A010440011001000000000000000236BA8851131",
  "1103E6I666ZdWWcWL0aWWWWWWa00YeWWYmWY00XpWWZW00/vd//wl/xV0000000"]
@[expose] def ext_wc_check_cons : List (SigEntry × Nat) := []

@[expose] def hint_wc_step_state : armIsa.Hints := _decH #[
  "Y72C19131502010828010108010808060106481B2B08080B080B0B083B1D2D0B0B0D0B0D0D083B1D2D0B0B",
  "0D0B0D0D083B1D2D0B0B0D0B0D0D01080604481B2B08080B080B0B010430000000146CC5A389114111046C",
  "C5A3891141110JG64646D6461696461696461696461606G64616wyWWWwyWctWXruWjkWWWuYL0XWWWWeWWWW",
  "WWWWWWWWWWWmWWm00mWWWbWWWWWWWWWWWWWWaeWWe00ieWmWigWZYmWuqWcaYWWiW00kl///m/////////////",
  "/pl//lV0000000"]
@[expose] def ext_wc_step_state : List (SigEntry × Nat) := []

@[expose] def hint_wc_drain_frames : armIsa.Hints := _decH #[
  "I2I1J1104110A1909131104210A090903110440011001000000000000000338J4H6I1130101020892F6F6Y",
  "WYemL0emWWmWa00aWeaWYY0000X/t/lt/xxV0000387600"]
@[expose] def ext_wc_drain_frames : List (SigEntry × Nat) :=
  [(("wc_parse_bits", [i64, i64, i32], [.bool]), 16)]

@[expose] def hint_wc_run_frames : armIsa.Hints := _decH #[
  "O2I1J11193E3F1E0E0E0104210A09090321110101020104113001100100000000054H8JOEKF6I115C10102",
  "0892H6C6XWWXWYzwL0mWaeWWWWW00emWWaYWWW00u00d/kl//tx///V00005876BA00"]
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
