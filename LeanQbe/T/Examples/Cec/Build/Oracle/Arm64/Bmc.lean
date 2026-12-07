module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X22))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28))),
  ((XRegOrSp.reg (XReg.X29)))]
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
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 0 .w64), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X29))))]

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

@[expose] def hint_bmc_init : armIsa.Hints := _decH #[
  "D1A031511190A0A12070804080420011001000000001020192I626bgrWWeb8000aoom10YeWW00l////ogw/",
  "T0000000"]
@[expose] def ext_bmc_init : List (SigEntry × Nat) := []

@[expose] def hint_bmc_setup : armIsa.Hints := _decH #[
  "XI3C1D11060D050611011909010L11010Q18080Q0B010106090R0S010S0S110T0T011T130T0T03030S0703",
  "0S09131R1Q1L6B152001100100000000102029Q96860676160646160626060646060606062606063626262",
  "6C626XbfgfamWYmmWWnXaWL000eWWWYWWWXY00deYcXmaiWW00////////W///v///yxV0000000"]
@[expose] def ext_bmc_setup : List (SigEntry × Nat) := []

@[expose] def hint_bmc_lmap0 : armIsa.Hints := _decH #[
  "XS3C13051909090201080A080A08060106380B0B0A0B0A0B282B0D0D0A0D0A0D282B0D0D0A0D0A0D282B0D",
  "0D0A0D0A0D21080604380B0B0A0B0A0B210430000000147CA5E993114511047CA5E9931145110E7606D676",
  "8636863686368606A686cWiWZWciWvmZcWiWWWX50YWWWeWWWWWWWWWWWXWXW00XWWWbWWWWWWWWWWWemWm00Y",
  "XWWnWmaYWmeYXWaWWa00y+d/m/Z/yl/n/+d/cu+/V0000000"]
@[expose] def ext_bmc_lmap0 : List (SigEntry × Nat) := []

@[expose] def hint_bmc_remap : armIsa.Hints := _decH #[
  "M53081B110A000C00030303030308030331080C0C0C081001800111020E2A16862606060636066606yWWWK",
  "000Yg00XuldvW00////uZV0000000"]
@[expose] def ext_bmc_remap : List (SigEntry × Nat) := []

@[expose] def hint_bmc_emit_ands : armIsa.Hints := _decH #[
  "C6E1102081H361H380J3O4I042000000017CP8N4F5G6K7MAE1I7XH1160A0GD0F50420C10B9923090207932",
  "290E20I9522902O6A6gddWee50aWWWWWX00YWWWXWWG0XnWWW00Xv///z/+V0001B876BAC4FGHI00"]
@[expose] def ext_bmc_emit_ands : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_emit_guard : armIsa.Hints := _decH #[
  "N7N111O1G1I110101012I0O02581C3C3J0J0H0421381G3G208RIHG4F6K7M8EDP5U1J8XI110ARIHG4F6K7M8",
  "EDP5USOBN2HJAfI2330C0600AD0F50420I10B9A2309X622109C606062606E64616G6XvuzWZpnuZXgL0aWWW",
  "WWWW00YWWWWmWW00yuiWfvmuZyW00d///v///+///V0001B876BAC4FGHI00"]
@[expose] def ext_bmc_emit_guard : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_advance : armIsa.Hints := _decH #[
  "86F1J020816482H042000000017CJ8M4I5E6G7KAF1H7XH1110A0FD0450C20A10791L6pmW50eWWX00aWXWG0",
  "mW00Zp/z+V00008876BAC4F00"]
@[expose] def ext_bmc_advance : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_frame : armIsa.Hints := _decH #[
  "F7K1F0F0F1I0I010I182829290K0K0K03080CD0A2081069F4310305C2309756261646660606aZewY500000",
  "xWuWG0X/////V00027876BAC400"]
@[expose] def ext_bmc_frame : List (SigEntry × Nat) :=
  [(("bmc_emit_ands", [i64, i64, i32, i32, i64], []), 112),
   (("bmc_emit_guard", [i64, i64, i64, i32, i32, i32], [i32]), 112),
   (("bmc_advance", [i64, i64, i32, i32, i64], []), 80)]

@[expose] def hint_bmc_build : armIsa.Hints := _decH #[
  "I2A4A0J1I1G125H060G01011909011103190940031930030000000052AEGG0220003AEGG5F4IJ5H324C502",
  "089020B9B20A982059420595R656660626anWWWqWW00mWWXaG0eaWeW20XqeWWWWW00////dt/l/R00006876",
  "BAC00"]
@[expose] def ext_bmc_build : List (SigEntry × Nat) :=
  [(("bmc_init", [i64], [i64]), 0),
   (("wc_parse_hdr", [i64], [.bool]), 176),
   (("wc_layout", [i64], [.bool]), 0),
   (("wc_load_aiger", [i64], [.bool]), 128),
   (("bmc_setup", [i64, i64], [i64]), 0),
   (("bmc_lmap0", [i64, i64], []), 0),
   (("bmc_frame", [i64, i64, i32, i32, i64, i64], [i32]), 192)]

@[expose] def hint_aig_bmc : armIsa.Hints := _decH #[
  "A3A1B180B38010708080B2001100100000000276322311300322006663606260606K0e00aW10oW00d/p/T0",
  "003000"]
@[expose] def ext_aig_bmc : List (SigEntry × Nat) :=
  [(("bmc_build", [i64], [.bool, i64, i64]), 256),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

@[expose] def hints : List armIsa.Hints := [hint_fd_pch, hint_fd_pnum, hint_fd_pvarint,
    hint_fd19_hdr_tail, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_wc_init,
    hint_wc_parse_hdr, hint_wc_layout, hint_wc_load_latches, hint_wc_load_lits, hint_wc_skip_jf,
    hint_wc_load_ands, hint_wc_load_aiger, hint_bmc_init, hint_bmc_setup, hint_bmc_lmap0,
    hint_bmc_remap, hint_bmc_emit_ands, hint_bmc_emit_guard, hint_bmc_advance, hint_bmc_frame,
    hint_bmc_build, hint_aig_bmc]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1904)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc
