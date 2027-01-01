module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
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
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X29)))]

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

@[expose] def hint_bmc_init : armIsa.Hints := _decH #[
  "D1A031511190A0A12070806080620011001000000001020190XgreWeb8000Yom10eW00Z////zgw/T000000", "0"]
@[expose] def ext_bmc_init : List (SigEntry × Nat) := []

@[expose] def hint_bmc_setup : armIsa.Hints := _decH #[
  "XI3D1E11060E050611011909010N11010S18080S0B010106090T0U010U0U110V0V011V130V0V03030U0703",
  "0U09131T1S1N6B152001100100000000102029Q96860676160646160626060646060606062606063626262",
  "6C626XbfgfamWYmmWWnXaWL000eWWWYWWWXY00deccXmaiWW00////////W///v///yxV0000000"]
@[expose] def ext_bmc_setup : List (SigEntry × Nat) := []

@[expose] def hint_bmc_lmap0 : armIsa.Hints := _decH #[
  "N35180B1D0D0D0201090A090A09063903030A030A032104200000001475ABED98114511047606H686iWuWW",
  "X50aWWWWXW00YWWWmWm00aYWWWa00Xvyl+u+/V0000000"]
@[expose] def ext_bmc_lmap0 : List (SigEntry × Nat) := []

@[expose] def hint_bmc_remap : armIsa.Hints := _decH #[
  "M5E011B180A000D000303030303010E0E3901030303011001100111040E909DA16862606060636066606yW",
  "WWK000Yg00XujdvW00////uZV0000000"]
@[expose] def ext_bmc_remap : List (SigEntry × Nat) := []

@[expose] def hint_bmc_emit_ands : armIsa.Hints := _decH #[
  "C6G1102081J361J380L3Q4I042000000017CR8P4K5H6M7OAG1I7XH1160A0HD0G50420C1079923090206932",
  "290E20J9522902O6A6gddWee50aWWWWWX00YWWWXWWG0XXWWW00Xv///z/+V0001B876BAC4GHIJ00"]
@[expose] def ext_bmc_emit_ands : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_emit_guard : armIsa.Hints := _decH #[
  "N7P191Q1H1L110101012L0Q02581D3D3I0I0J0421381H3H208RLHH4K6M7O8GD95X01I8XI110ARLHH4K6M7O",
  "8GDR5X0SQBP2JIAfI2320C0B00AD0G50420J1079J23019C606062606E64616G6XvuzWZpnuZXgL0aWWWWWWW",
  "00YWWWWmWW00uuiWfnmuZiW00d///v///+///V0001B876BAC4GHIJ00"]
@[expose] def ext_bmc_emit_guard : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_advance : armIsa.Hints := _decH #[
  "86I1L020816482J042000000017CL8O4K5G6H7MAI1J7XH1110A0GD0450C20A10791L6pmW50eWWX00aWXWG0",
  "mW00Zp/z+V00008876BAC4G00"]
@[expose] def ext_bmc_advance : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 0)]

@[expose] def hint_bmc_frame : armIsa.Hints := _decH #[
  "F7M1I0I0I1K0K010K182829290M0M0M020C0H00CD0G50A2081069H20G9756261646660606aZewY500000xW",
  "uWG0X/////V00009876BAC4GH00"]
@[expose] def ext_bmc_frame : List (SigEntry × Nat) :=
  [(("bmc_emit_ands", [i64, i64, i32, i32, i64], []), 112),
   (("bmc_emit_guard", [i64, i64, i64, i32, i32, i32], [i32]), 112),
   (("bmc_advance", [i64, i64, i32, i32, i64], []), 80)]

@[expose] def hint_bmc_build : armIsa.Hints := _decH #[
  "I2A4A0G1I1H125L060H01011909011103190940031930030000000052AJGH0220003AJGH5K4IG5L324C502",
  "08902079B208982059420595R656660626anWWWqWW00mWWXaG0eaWeW20XqeWWWWW00////dt/l/R00006876",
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
  "A3A1J180J38010708080J20011001000000001743013126663606260606K0e00aW10oW00d/p/T00021800"]
@[expose] def ext_aig_bmc : List (SigEntry × Nat) :=
  [(("bmc_build", [i64], [.bool, i64, i64]), 256),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

@[expose] def hints : List armIsa.Hints := [hint_fd_pch, hint_fd_pnum, hint_fd_pvarint,
    hint_fd19_hdr_tail, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_wc_init,
    hint_wc_parse_hdr, hint_wc_layout, hint_wc_load_latches, hint_wc_load_lits, hint_wc_skip_jf,
    hint_wc_load_ands, hint_wc_load_aiger, hint_bmc_init, hint_bmc_setup, hint_bmc_lmap0,
    hint_bmc_remap, hint_bmc_emit_ands, hint_bmc_emit_guard, hint_bmc_advance, hint_bmc_frame,
    hint_bmc_build, hint_aig_bmc]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1968)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc
