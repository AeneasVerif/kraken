module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Bmc

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rsi), (Reg64.rcx), (Reg64.r14), (Reg64.rdx), (Reg64.r12), (Reg64.rdi),
  (Reg64.rbp), (Reg64.r15), (Reg64.r13), (Reg64.r8), (Reg64.r9), (Reg64.rax)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.nc)), (.flag (CondCode.nz)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rax)),
  (.flag (CondCode.c)), (.gpr (Reg64.rcx)), (.gpr (Reg64.r8)), (.flag (CondCode.z)),
  (.gpr (Reg64.rsi)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.r15)), (.gpr (Reg64.r13)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r14)), (.slot 0 .w64), (.slot 4 .w64), (.slot 1 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 5 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_fd_pch : x64Isa.Hints := _decH #["3402102100232002000C000H000X+T0000000"]
@[expose] def ext_fd_pch : List (SigEntry × Nat) := []

@[expose] def hint_fd_pnum : x64Isa.Hints := _decH #[
  "G344300040503030305060200000437053003325003000325600340258493256203400G0mWXa00mgmWo10m",
  "W00+/Wd+hT0000000"]
@[expose] def ext_fd_pnum : List (SigEntry × Nat) := []

@[expose] def hint_fd_pvarint : x64Isa.Hints := _decH #[
  "G304302030A0A08080A0617050400000620033260030025B49326520341020010mWG0mWW00XYfWW10cW00X",
  "zxb//T00001000"]
@[expose] def ext_fd_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_fd19_hdr_tail : x64Isa.Hints := _decH #[
  "7B70CB70C0D0E01300332C0034324B5F2GC2022034B5F7H4GEDC344E30830203405100654072034A203400",
  "0mamY80eWWW0000l/c//lV0001605387900"]
@[expose] def ext_fd19_hdr_tail : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_fd19_skip_lits : x64Isa.Hints := _decH #[
  "6513420542G042002320020447C4B5F8D22G482010808A072051006000XYYWmI0meYY1000X+llxxT000050",
  "538700"]
@[expose] def ext_fd19_skip_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_fd19_sum_sizes : x64Isa.Hints := _decH #[
  "7415D008C0D0G04200332D0030337E4B5F32GD313230609205100632082A2072000mfWaI0eWXW10XWWW00d",
  "d/z/T0000605387900"]
@[expose] def ext_fd19_sum_sizes : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init : x64Isa.Hints := _decH #[
  "I170516121A13180707071104090409040904200130010000000000YrgmWWmYr8000YfbbeW10XamWWW00//",
  "///varrl/T0000000"]
@[expose] def ext_wc_init : List (SigEntry × Nat) := []

@[expose] def hint_wc_parse_hdr : x64Isa.Hints := _decH #[
  "C1B1FXB00308090809080197032001300100000000K02036H2302523125232252342323341235222362023",
  "72223826221002261022A2122B5422C0122C1322C43221612267122680YngrgmWWWWWWWWWWW20XaofaofaG",
  "0aWmWWWWWWWWW00ZeWWWWWWWWWW00d/t///mW//////////V0009305300"]
@[expose] def ext_wc_parse_hdr : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32]), 64)]

@[expose] def hint_wc_layout : x64Isa.Hints := _decH #[
  "X723030505050303120202020218080808081B0B260606060A0A0A0A0A0A0A241A0A151312181816100130",
  "01000YfaofcWWvWme1000eWWWWWW00/sakdYO0X/////d//////V00001000"]
@[expose] def ext_wc_layout : List (SigEntry × Nat) := []

@[expose] def hint_wc_load_latches : x64Isa.Hints := _decH #[
  "P1B1D1213151E0E0E18160301640022070157070303073G3G045001300100000000000000008MI5B7DHE4H",
  "DJLKJL32GC8X9364AMI5B7DHE4HDJPGLKTFJL32C3Ah9367MA34C33A32131230614052014F207282224A222",
  "212213322600YuWWWWZWWXerA0XWWaWfWWWmWWW00mWYbWXegWeWW00eXmWWWWWWYW00l+l/xn/ylh/l//V000",
  "5605387900"]
@[expose] def ext_wc_load_latches : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_load_lits : x64Isa.Hints := _decH #[
  "D3G1D121C0C0C013420542F2F0440013001000000000000000464J6E5H7G9DFC22F6X222802094C4301316",
  "0200262210222613200292210322610cWWWWWXA0YWeeWmnW00XWXWaYWm00ZWWWWWa00/y/z/tx+/V0002605",
  "387900"]
@[expose] def ext_wc_load_lits : List (SigEntry × Nat) :=
  [(("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_skip_jf : x64Isa.Hints := _decH #[
  "91F1G121D0D0D15650520013001000000001020060aWnA0YXaW0000a00Z////V00004053800"]
@[expose] def ext_wc_skip_jf : List (SigEntry × Nat) :=
  [(("fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64]), 64),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48)]

@[expose] def hint_wc_load_ands : x64Isa.Hints := _decH #[
  "L1G1D121E13151C0E0E012F0F37040F340503333B0440013001000000000000000064HFJHC5G7DJE22B6X2",
  "222J4312306T22600yyWWWWYrA0eWWYWeWWW00aWWebWXWW00kiWWXWeW00d/p//ln/z//V0002605387900"]
@[expose] def ext_wc_load_ands : List (SigEntry × Nat) :=
  [(("fd_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8)]

@[expose] def hint_wc_load_aiger : x64Isa.Hints := _decH #[
  "F4709181216060615053802281228123001300100000000114B010001020060XebWeYbeO0YeWWWXWWW20X0",
  "0mW00Z////////zV00001000"]
@[expose] def ext_wc_load_aiger : List (SigEntry × Nat) :=
  [(("wc_load_latches", [i64], [.bool]), 96),
   (("fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64]), 48),
   (("wc_load_lits", [i64, i64, i32], [.bool]), 80),
   (("wc_skip_jf", [i64], [.bool]), 112),
   (("wc_load_ands", [i64], [.bool]), 88)]

@[expose] def hint_bmc_init : x64Isa.Hints := _decH #[
  "D17051813120707110409040904200130010000000000bgrWWeb8000aoom10YeWW00l////ogw/T0000000"]
@[expose] def ext_bmc_init : List (SigEntry × Nat) := []

@[expose] def hint_bmc_setup : x64Isa.Hints := _decH #[
  "XE3B1F200F050013031202030G13030D18080D06030300020C030A032303033A0A0A0909090409020A191C",
  "1D1G661520013001000000001X8230C4Y2626C626oqraoeWXuuWWnXaXL000aWWWYWWWXY00ZqXYXmaiWe00l",
  "///////ml//v///yxV000150538700"]
@[expose] def ext_bmc_setup : List (SigEntry × Nat) := []

@[expose] def hint_bmc_lmap0 : x64Isa.Hints := _decH #[
  "XO36130918080801150705070500050015220207020702223A0A070A070A223A0A070A070A223A0A070A07",
  "0A25020004152202070207022504300000001476A993E81549110476A993E815491100cWuWZWkiXvmdcWuW",
  "WaX50YWWWeWWWWWWWWWWWXWXW00XWWWbWWWWWWWWWWWemWm00YXWWnWmaYWmeYXWaWWa00y+d/m/Z/yl/n/+d/",
  "cu+/V0000000"]
@[expose] def ext_bmc_lmap0 : List (SigEntry × Nat) := []

@[expose] def hint_bmc_remap : x64Isa.Hints := _decH #[
  "M58061A13070009000202020202060808330602020206100160011202301O22C00yWWWK000Yg00XuldvW00",
  "////uZV0001000"]
@[expose] def ext_bmc_remap : List (SigEntry × Nat) := []

@[expose] def hint_bmc_emit_ands : x64Isa.Hints := _decH #[
  "C6C1301061B301B360G334F042000000017CM8L4D5E6H7JAC1F7XH118040910866232A2635C3123040205C",
  "022A2G233C0234C142242A20gddWee50aWWWWWX00YWWWXWWG0XnWWW00Xv///z/+V0006605387900"]
@[expose] def ext_bmc_emit_ands : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 8)]

@[expose] def hint_bmc_emit_guard : x64Isa.Hints := _decH #[
  "O7315131E1F250505051F03012B261A3A3G0G0B0423361E3E20ARFHE4D686H727J8CDM5B1GAd2110CRFHE4",
  "D686H727J8CDM5ISKBL2BGCXd223A0G31230403B07A0010140420864232C623527233C12340322C2B22C34",
  "621024120404210241522250XvuzWZpnmYZgL0aWWWWWWW00YWWWWmWW00yuiWfvmuZyW00d///v///+///V00",
  "06605387900"]
@[expose] def ext_bmc_emit_guard : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 8)]

@[expose] def hint_bmc_advance : x64Isa.Hints := _decH #[
  "96D1G0106101B262B042000000017CG8J4F5C6E7HAD1B7XH115060940710566231A02302022A1A22A10pWW",
  "50eWWX00aWXWG0mW00Zp/z+V0002605387900"]
@[expose] def ext_bmc_advance : List (SigEntry × Nat) :=
  [(("bmc_remap", [i64, i64, i32, i32, i32], [i32]), 8)]

@[expose] def hint_bmc_frame : x64Isa.Hints := _decH #[
  "E732C0C1F0F030F16031625320202050809A0840010368230C6432B312622405231C0adeoYD00000xWuW00",
  "X/////V0003605387900"]
@[expose] def ext_bmc_frame : List (SigEntry × Nat) :=
  [(("bmc_emit_ands", [i64, i64, i32, i32, i64], []), 120),
   (("bmc_emit_guard", [i64, i64, i64, i32, i32, i32], [i32]), 120),
   (("bmc_advance", [i64, i64, i32, i32, i64], []), 88)]

@[expose] def hint_bmc_build : x64Isa.Hints := _decH #[
  "I27470G1F1E115B000E05051303030305120240033250030000000052ACGE0220003ACGE5D4FG5B324C502",
  "0060208CB207C8202C4202C0YXWWWqWW00mWWXaG0eaWeW20yiWWWWW00l///dt/l/R0000605387900"]
@[expose] def ext_bmc_build : List (SigEntry × Nat) :=
  [(("bmc_init", [i64], [i64]), 0),
   (("wc_parse_hdr", [i64], [.bool]), 176),
   (("wc_layout", [i64], [.bool]), 8),
   (("wc_load_aiger", [i64], [.bool]), 128),
   (("bmc_setup", [i64, i64], [i64]), 56),
   (("bmc_lmap0", [i64, i64], []), 0),
   (("bmc_frame", [i64, i64, i32, i32, i64, i64], [i32]), 200)]

@[expose] def hint_aig_bmc : x64Isa.Hints := _decH #[
  "9373A0A36030406060A200130010000000027632431130B322B00S0e00aW10oW00d/p/T0003000"]
@[expose] def ext_aig_bmc : List (SigEntry × Nat) :=
  [(("bmc_build", [i64], [.bool, i64, i64]), 264),
   (("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2120)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_pch, hint_fd_pnum, hint_fd_pvarint,
    hint_fd19_hdr_tail, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_wc_init,
    hint_wc_parse_hdr, hint_wc_layout, hint_wc_load_latches, hint_wc_load_lits, hint_wc_skip_jf,
    hint_wc_load_ands, hint_wc_load_aiger, hint_bmc_init, hint_bmc_setup, hint_bmc_lmap0,
    hint_bmc_remap, hint_bmc_emit_ands, hint_bmc_emit_guard, hint_bmc_advance, hint_bmc_frame,
    hint_bmc_build, hint_aig_bmc]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 2120)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Bmc
