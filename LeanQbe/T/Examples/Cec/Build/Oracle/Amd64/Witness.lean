module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Witness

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
  (.slot 2 .w64)]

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

@[expose] def hint_wc_wit_head : x64Isa.Hints := _decH #[
  "32B1FD02001300100000000302036F2302422200XfmWW50aof00YWWW0000X/x///V0001305300"]
@[expose] def ext_wc_wit_head : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("fd_pnum", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_wc_parse_bits : x64Isa.Hints := _decH #[
  "E491812012045070707031313042060013001000000000000000055689A84B6A2235G2237L55689A84B6AI",
  "307Z00007L55689A84B6AI307Z0001060B40A10060meWiWWL0YmWXWWWq00XWeWWrWeY00eaWWWW00Zz/d/+X",
  "/lxV00001000"]
@[expose] def ext_wc_parse_bits : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_init_state : x64Isa.Hints := _decH #[
  "L2918121B1F160120450327070717020207171304205001300100000000000000006G6EF69884GCB2236X0",
  "2238P5G6EF69884GCBM308c0001020361X76XWmYWiuWXgL0gWWWWmWWXeW00aXWeaWgmWmaW0000lty/lttW/",
  "+/t/V0000305300"]
@[expose] def ext_wc_init_state : List (SigEntry × Nat) :=
  [(("fd_pch", [i64, i64, i64, i8], [.bool, i64]), 0)]

@[expose] def hint_wc_eval_frame : x64Isa.Hints := _decH #[
  "ZM2B1G1F1318120901000116251A060A46060A46060A460506000416251A05040B0B010001183908380626",
  "0909060906060929080809080909082609060608093609390A2A06060A060A0A0626090906090606082A06",
  "0A0A050800041839083806260909060906060929080809080909082609060605046000000005AFC3G26B8G",
  "05P0007AF6B8GC3E8H9G2157X71107AF6B8GC3E8H9G2157X71164AFC3XVBG215451104AFC3XVBG21545110",
  "3ZS6X66XE6ZWZWZddWWWuWuWvvuXmXmXppmWWWhWWdm+ZuhWWXgL0mWWWWWWWXWWWWWWWWWWWWWWWWWWmeWXWW",
  "WWWWWWXWW00eWWWWWWWWqWWWWWWWWWWWWWWWWgeaWWqWWWWWWWqmW00XmXWXZpWYWiWeWeyuWuWmWnvmWYWbmY",
  "YuhXibmWWW00dd///////+Z////////////////Xlp/+Z//////+Y//V0000305300"]
@[expose] def ext_wc_eval_frame : List (SigEntry × Nat) := []

@[expose] def hint_wc_check_cons : x64Isa.Hints := _decH #[
  "Q2618190103052503030503050700132502220505020502070304400130010000000000000002366A98813",
  "311100ZcWWcWL0aWWWWWWa00YeWWYmWY00XZWWYW00/vd//wl/xV0000000"]
@[expose] def ext_wc_check_cons : List (SigEntry × Nat) := []

@[expose] def hint_wc_step_state : x64Isa.Hints := _decH #[
  "Y92B151218010309290303090309090003001329162609090609060609361A2A06060A060A0A09361A2A06",
  "060A060A0A09361A2A06060A060A0A0309000413291626090906090606030430000000146BC8A285134111",
  "046BC8A28513411106L6N6G6G6G6O6wuWWWwyWctWXruWjiWWWuYL0XWWWWeWWWWWWWWWWWWWWWmWWm00mWWWb",
  "WWWWWWWWWWWWWWaeWWe00eeWmWegWYYmWmqWaaYWWeW00kl///m//////////////pl//lV00001000"]
@[expose] def ext_wc_step_state : List (SigEntry × Nat) := []

@[expose] def hint_wc_drain_frames : x64Isa.Hints := _decH #[
  "G2F1G130427180812130437080802130440013001000000000000000338G4B6F1330101020060cWYfmL0em",
  "WWmWa00aWeaWYY0000X/t/lt/xxV0000305300"]
@[expose] def ext_wc_drain_frames : List (SigEntry × Nat) :=
  [(("wc_parse_bits", [i64, i64, i32], [.bool]), 16)]

@[expose] def hint_wc_run_frames : x64Isa.Hints := _decH #[
  "N2F1G13153C3D1C0C0C03043708080223130303010304133001300100000000054B8GOCKD6F135C1010200",
  "60XWWZWYzwL0mWaeWWWWW00emWWaYWWW00u00d/kl//tx///V000050538700"]
@[expose] def ext_wc_run_frames : List (SigEntry × Nat) :=
  [(("wc_parse_bits", [i64, i64, i32], [.bool]), 16),
   (("wc_eval_frame", [i64], []), 24),
   (("wc_check_cons", [i64], [.bool]), 0),
   (("wc_step_state", [i64], []), 8),
   (("wc_drain_frames", [i64], [.bool]), 48)]

@[expose] def hint_aig_check_witness : x64Isa.Hints := _decH #[
  "127200130010000000011200C000YfaG02000d///R00001000"]
@[expose] def ext_aig_check_witness : List (SigEntry × Nat) :=
  [(("wc_init", [i64], [i64]), 0),
   (("wc_parse_hdr", [i64], [.bool]), 176),
   (("wc_layout", [i64], [.bool]), 8),
   (("wc_load_aiger", [i64], [.bool]), 128),
   (("wc_wit_head", [i64], [.bool]), 48),
   (("wc_init_state", [i64], [.bool]), 32),
   (("wc_run_frames", [i64], [i64]), 96)]

@[expose] def hints : List x64Isa.Hints := [hint_fd_pch, hint_fd_pnum, hint_fd_pvarint,
    hint_fd19_hdr_tail, hint_fd19_skip_lits, hint_fd19_sum_sizes, hint_wc_init,
    hint_wc_parse_hdr, hint_wc_layout, hint_wc_load_latches, hint_wc_load_lits, hint_wc_skip_jf,
    hint_wc_load_ands, hint_wc_load_aiger, hint_wc_wit_head, hint_wc_parse_bits,
    hint_wc_init_state, hint_wc_eval_frame, hint_wc_check_cons, hint_wc_step_state,
    hint_wc_drain_frames, hint_wc_run_frames, hint_aig_check_witness]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Witness
