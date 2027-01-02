module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r14), (Reg64.rdx), (Reg64.r15), (Reg64.rsi), (Reg64.r12), (Reg64.rdi), (Reg64.rbx),
  (Reg64.rbp), (Reg64.r13), (Reg64.rcx), (Reg64.rax), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.r14)), (.gpr (Reg64.rax)),
  (.gpr (Reg64.rbx)), (.flag (CondCode.c)), (.gpr (Reg64.r15)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r13)), (.flag (CondCode.nz)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r8)), (.vec (RegMm.mm0)), (.gpr (Reg64.r9)), (.gpr (Reg64.rdi)),
  (.gpr (Reg64.rcx)), (.slot 1 .w64), (.gpr (Reg64.rsi)), (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_cec_art_read_pairs : x64Isa.Hints := _decH #[
  "B300102232101331104240530023200220000000439256471431111060010230450caWXm00YWWmWY00XWeW",
  "oW50ZWWWW00/y/l+x/H00004640200"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : x64Isa.Hints := _decH #[
  "C4112180940110A39042406053002340022000000014475BC8A224642231040730450cZnWWYJ0aWWWXWW00",
  "YWaYeXW40ZWuWWW00l/v/tvlz/N0000664027800"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : x64Isa.Hints := _decH #[
  "XF53030509010C1D13530105132305161B1C13092E2349240F0F04040G370G320000070F070204020A2702",
  "02072A0E0560023A00220000000157A4F4H685I05900047A684H5I134311267A684H5IECGD136J11384H68",
  "X8GX8JX6C5IX4BX262AE822340408101952315XG230AXG22900iXmWZpmcliXgmcWXgueW10eWWWWWWWWWWWW",
  "YWYmWWWo00aWWWXeWWWmWaWXWXeWWWf80aimWXnmYYcWWWZWWWiWW40X//p///zl//+//t/y/yd///b7000266",
  "4027800"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : x64Isa.Hints := _decH #[
  "L5E0G09030F3F000F030F01132F0C3C001C0F0C03054001300100000000000000024AG6A9E5I13411100ey",
  "uWXu10XWWWWWWWG0mYWWeaW80iaWWu00d+lx//lt/F0000000"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : x64Isa.Hints := _decH #[
  "A522941110A372309170540013001000000000000000057668925B441751111080290810730650ajuoWD0Y",
  "WWWWm00XXWXaWG0YiWW00/yz/yt+V0000664027800"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : x64Isa.Hints := _decH #[
  "B5E09036F01132F3C3C030520000000147G9E5I6A13411100kzmZ+10eWWWWW80aWWWmW40diuXs00Zp//+//",
  "N0000000"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : x64Isa.Hints := _decH #[
  "XC3020600107030A030I0303030G09031G0G010303030A0I0I0G0G0G0I1G0G051G0I0G0G0A03A3331A1G1C",
  "1E192001300100000000F040030655232102041423018431129012251322B2Q23393836A35134932352371",
  "423712238A542A625312214042102310YqoqmWWWWYYWWYWWWWWC0amWWWWWWWWfa00mWWWWWWWWWmWWmeWbWW",
  "H0ezoebmWWW00d/+/////////+Z/+ZZ/n/+T0009364000"]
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
  "D494G01230104270A0A0704060530023400220000000036B58422463123208069071083005420410iWW00a",
  "WWYX00YWWme10ZcWW00lv/+/lT0000664027800"]
@[expose] def ext_cec_art_read_aux : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_read_aux_olits : x64Isa.Hints := _decH #[
  "S74070933010103030324050A09132F0E3E000G010C0G0G2E0F0E030560013001000000000000000066BC7",
  "8672B45H06E000886C76B729K48BJ5H148R1148RA6BC78672B45I5H138T1140802B009071085323131432C",
  "306G22600iWkiWWiWW10XWWWWWWaWWe00mWXWWaYWYW80cmccWWcmW00Z+l+j//tv+h/F0003664027800"]
@[expose] def ext_cec_art_read_aux_olits : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_check_equiv_art_cut_aux : x64Isa.Hints := _decH #[
  "XO3020A001010E01070I0G1I030I0G0I0F1I0I0I0A090I1C0C010I0I0I030G0F0F0A0G030C0G0G0F1G0G05",
  "1F0G0A0C0IC30323131A1G1C1E192001300100000000L040030655235122301020414231122321822A0722",
  "9112252643312B5X1C39338B37136935534C32091123A9443A1031220C13230A5423925512217042112920",
  "2233722A40bfaqeWWWWWaaWWWeXWeWWWWWC0ofa00XWWWWWWWWWWXWWWYXWWWfgWWWH0XWWWWWWWnqkfWtWiWW",
  "WWW00X//z//////////yd//uil//bh//+T000B364000"]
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
  "J25192707091317294111022B03030B0B3026054001300100000000000000044AJH744FH16411150404306",
  "5K431A30112001A22A15208A0XmWifWcqW40mWWWWeWWY00eaWWoWeXW90mWaWWWWe00X//dt/+h/lz/D00026",
  "64027800"]
@[expose] def ext_cec_re_strash : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_exec_hint_op_hybrid : x64Isa.Hints := _decH #[
  "8492913400000171320013001000000006020659430A31302041E22900231A122910qWWfJ0oW00XgWY4000",
  "X///yZ/xN000226400"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 2024),
   (("cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool]), 31008),
   (("cec_re_strash", [i64, i32], [.bool]), 144),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : x64Isa.Hints := _decH #[
  "A5300292715230929290340013001000000001144010000244521720111040030650ZccYWc70eeW00emaWe",
  "G000X/tk/p/kV0000364000"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31056),
   (("cec_run_ctx", [i64], [i64]), 2056)]

@[expose] def hint_cec_check_bytes_hybrid : x64Isa.Hints := _decH #[
  "5600F1I102G200130010000000020C30B06C0C90B1093015822B00be8000Y1000//xT00011600"]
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
   (("cec_exec_hint_op", [i64], [.bool]), 2024),
   (("cec_run_ctx", [i64], [i64]), 2056),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art
