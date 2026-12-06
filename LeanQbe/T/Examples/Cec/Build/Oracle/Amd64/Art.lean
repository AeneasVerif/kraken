module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r14), (Reg64.rdx), (Reg64.r15), (Reg64.rsi), (Reg64.r12), (Reg64.rdi), (Reg64.rbx),
  (Reg64.rbp), (Reg64.r13), (Reg64.rax), (Reg64.rcx), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.r14)), (.flag (CondCode.nz)),
  (.gpr (Reg64.rax)), (.gpr (Reg64.rbx)), (.flag (CondCode.c)), (.gpr (Reg64.r15)),
  (.gpr (Reg64.r12)), (.gpr (Reg64.r13)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r8)), (.gpr (Reg64.r9)), (.gpr (Reg64.rdi)), (.gpr (Reg64.rcx)), (.slot 1 .w64),
  (.gpr (Reg64.rsi)), (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_art_read_pairs : x64Isa.Hints := _decH #[
  "C3001020324210134110525062002420022539257481531111060010230450XnWWiW00mWaWWo00eYWamX50",
  "uWWWW00Z/dx/s/zH00004640200"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : x64Isa.Hints := _decH #[
  "C4112190340110A3305250406200245002214485BC9A225742231040730450cZnWWYJ0aWWWXWW00YWaYeXW",
  "40ZWuWWW00d/v/tvlz/N0000664027800"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : x64Isa.Hints := _decH #[
  "XF54040603010314940C0106142406171B1C14032A24432D0E0E05050D380D320000080E080205020F2802",
  "02082F0A0650024F0022157F4E4G695H05900047F694G5H144311047F694G5H144311684G69XBEXBIX9C5H",
  "X7BX572FA822340208152315XL2309XI22500XmcWWkkWvzmbgWuWYrgsWW10XWWWWWWWWWWWWWeWeWWWWWY00",
  "mWWWbWWWYWWmWaWbWWWWXf80noWWccWeeuWWWiWmWWZWW40Z/+l///r///x/+//p/m////yb70002664027800"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : x64Isa.Hints := _decH #[
  "L5D0F03040E3E000E040E01142E0C3C001C0E0C040620014001024AF6A9D5H14411100eyuWXu10XWWWWWWW",
  "G0mYWWeaW80iaWWu00X+lx//lt/F0000000"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : x64Isa.Hints := _decH #[
  "A522341110A3824031806200140010057769925B4518511110802A0810730650ajuoWD0YWWWWm00XXWXaWG",
  "0YiWW00dyz/yt+V0000664027800"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : x64Isa.Hints := _decH #[
  "X15E03046C010401142C3D3D0C3D3C3C0C3D3C3C0C3D3C3C040C0116142C3D3D040640000000147F9E5H6A",
  "144111047F9E5H6A144111047F9E5H6A14411100dkuWWzxnxtZtkdkuWZ+10aWWWnWWWWWWWWWWWWXWW80YWW",
  "WemWWWWWWWWWWWemW40ZsiWekvmzpXxcZsiaXs00Xv///kl///////////c//N0000000"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : x64Isa.Hints := _decH #[
  "XC3020600108040A040H0404040F03041F0F010404040A0H0H0F0F0F0H1F0F061F0H0F0F0A04A4341A1F1C",
  "1D13100140010G02065543313230204142301843112A012251322B3Q234A3837936135A333523814238122",
  "399542972541221504210231D22320YqoqmWWWWYYWWYWWWWWC0amWWWWWWWWfa00mWWWWWWWWWmWWmeWbWWH0",
  "ezoebmWWW00Z/+/////////+Z/+ZZ/n/+T000A26400"]
@[expose] def ext_cec_check_equiv_art_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_art_read_pairs", [i64, i64, i32], [.bool, i32]), 80),
   (("cec_art_map_cut", [i64, i32], [.bool, i32]), 96),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32]), 80),
   (("cec_art_map_olit", [i64, i64, i64, i32], [.bool]), 0),
   (("cec_art_read_targets", [i64, i64, i64, i32], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_art_commit", [i64, i64, i64, i32], []), 0)]

@[expose] def hint_cec_art_read_aux : x64Isa.Hints := _decH #[
  "D434F01240105280A0A080504062002450022036B5942257312320806A071083005420410iWW00aWWYX00Y",
  "WWme10ZcWW00dv/+/lT0000664027800"]
@[expose] def ext_cec_art_read_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_read_aux_olits : x64Isa.Hints := _decH #[
  "S75080334010104040425060A03142E0D3D000F010C0F0F2D0E0D0406400140010066BC88772B55G06E000",
  "887C86B729J49BI5G158R1148RA6BC88772B55H5G148T1140802B00A0710853432C31312306G22600iWkiW",
  "WiWW10XWWWWWWaWWe00mWXWWaYWYW80cmccWWcmW00+l+j//tv+h/F0003664027800"]
@[expose] def ext_cec_art_read_aux_olits : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_check_equiv_art_cut_aux : x64Isa.Hints := _decH #[
  "XO3020A001010F01080E0F1E040E0F0C0E1C0C0C0A030C1D0D010H0H0H040F0E0E0A0F040C0F0F0E1F0F06",
  "1E0F0A0C0HC40424141A1F1C1D13100140010O020655436131322301020414232122331822904235A222A2",
  "12233643412C6H22B5FA3A339B38137A365320A1123BA443B1031220C1323095423A25612218042122A302",
  "23472295622310bfaqeWWWWWaaWWWeXWeWWWWWC0ofa00XWWWWWWWWWWXWWWYXWWWfgWWWH0XWWWWWWWnqkfWt",
  "WiWWWWW00//z//////////yd//uil//bh//+T000C26400"]
@[expose] def ext_cec_check_equiv_art_cut_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_art_read_pairs", [i64, i64, i32], [.bool, i32]), 80),
   (("cec_art_map_cut", [i64, i32], [.bool, i32]), 96),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32]), 80),
   (("cec_art_read_aux", [i64, i64, i32, i32], [.bool, i32]), 96),
   (("cec_art_read_aux_olits", [i64, i64, i64, i32, i32, i32], [.bool]), 112),
   (("cec_art_read_targets", [i64, i64, i64, i32], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_art_commit", [i64, i64, i64, i32], []), 0)]

@[expose] def hint_cec_re_strash : x64Isa.Hints := _decH #[
  "J26132808031418234111022H04040H0B30240620014001044AIH845FG174011404043065K4319301C2291",
  "520890XmWifWcqW40mWWWWeWWY00eaWWoWeXW90mWaWWWWe00l/dt/+h/lz/D0002664027800"]
@[expose] def ext_cec_re_strash : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_exec_hint_op_hybrid : x64Isa.Hints := _decH #[
  "8432314400000141F10014001090206594319323020311230322230922110432A309022A0022A20qWWfJ0o",
  "W00XgWY4000///yZ/xN00031600"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 2072),
   (("cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool]), 31008),
   (("cec_re_strash", [i64, i32], [.bool]), 144),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : x64Isa.Hints := _decH #[
  "A540023241624032323043001400101145010000245521820111040030650ZccYWc70eeW00emaWeG000/tk",
  "/p/kV0000364000"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31056),
   (("cec_run_ctx", [i64], [i64]), 2104)]

@[expose] def hint_cec_check_bytes_hybrid : x64Isa.Hints := _decH #[
  "5600E1H102F10014001040831B0B10930154230C322B1122C00be8000Y1000l/xT0002000"]
@[expose] def ext_cec_check_bytes_hybrid : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248),
   (("cec_run_ctx_hybrid", [i64, i64], [i64]), 31088)]

@[expose] def hints : List x64Isa.Hints := [hint_cec_art_read_pairs, hint_cec_art_map_cut,
    hint_cec_art_build_cone, hint_cec_art_map_olit, hint_cec_art_read_targets,
    hint_cec_art_commit, hint_cec_check_equiv_art_cut, hint_cec_art_read_aux,
    hint_cec_art_read_aux_olits, hint_cec_check_equiv_art_cut_aux, hint_cec_re_strash,
    hint_cec_exec_hint_op_hybrid, hint_cec_run_ctx_hybrid, hint_cec_check_bytes_hybrid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64),
   (("cec_exec_hint_op", [i64], [.bool]), 2072),
   (("cec_run_ctx", [i64], [i64]), 2104),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art
