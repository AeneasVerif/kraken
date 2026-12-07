module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx, Reg64.rsi, Reg64.r15,
  Reg64.rbp, Reg64.rcx, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r12), (.gpr Reg64.r14), (.gpr Reg64.rax), (.flag CondCode.nz), (.flag CondCode.c),
  (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rbx),
  (.gpr Reg64.r15), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.gpr Reg64.rdx),
  (.flag CondCode.z)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L40000001000202011301120201130112020000120420014001000000004020010202302043X0100000XWa",
  "W00pmcWwO0i/z/t/V0000302400"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "G35000605277807050428042502040005700120010000000004594A619610401015B06196594A0500005B0",
  "594A619618501005B0594A619618501035594A6196B0050001060450060710eWbgrW00eWWaWqWWWW00aaWY",
  "WgWWWW80XWWWW00lrt/v/X////D000050247800"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592)]

@[expose] def hint_bv_fill_miter_olit : x64Isa.Hints := _decH #[
  "XB5332620502050003122B3B0B3838083B3B0B3838083B3B0B3838083B3B0B3838020504122B3B0B383802",
  "043000000015874C5D796E125P1126874C5D796EO0126XP111020090ZtZsWWzuzuzuzuzuzuzuzmWWlvO0YW",
  "WWWYmWWWWWWWWWWWWWWWWYaWW20XWWWWXeWWWWWWWWWWWWWWWWnYWW10XxnxWWkykukykukykukykuWmcuO0y/",
  "///yd///////////////+yx//T000020200"]
@[expose] def ext_bv_fill_miter_olit : List (SigEntry × Nat) := []

@[expose] def hint_bv_solve_bytes_arisca : x64Isa.Hints := _decH #[
  "Y66F0F0F020402040202020C0400082E041F1B1C0C3F1D0D0D0D17070D0C0C0C12020D0C1D120D0D0D291D",
  "0D090C040C0D0C0C050C0C0E0E040E08040C020B08182E022B1212372001200100000000K0402A001J630B",
  "3A9325522B0R63163493334235602265023630437329632353020A3L22B07239B263332352540223724389",
  "2940630131A366222101223302266622A10oqoiwWWWWWqWWWaayqWWWWW00oWWW00XYXWmWWWWWXWXaWYXaL0",
  "ceWWqweWuZcnmaWWWXeo00d////////yhy+l/////z/zt/vuoL000B20200"]
@[expose] def ext_bv_solve_bytes_arisca : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 640),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_fill_miter_olit", [i64, i64, i32, i32, i32], []), 24),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hint_bv_solve_bytes_arisca_native : x64Isa.Hints := _decH #[
  "S6F0F0F02040204020404050202020D04070802020402050D050D2208300120010000000000000001M2306",
  "0gWWWWWW0000ebfaL0bWao00X////YldWaoL0001000"]
@[expose] def ext_bv_solve_bytes_arisca_native : List (SigEntry × Nat) :=
  [(("bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64]), 30992)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_fill_miter_olit, hint_bv_solve_bytes_arisca,
    hint_bv_solve_bytes_arisca_native]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 592),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]), 31008),
   (("bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64]), 30992),
   (("bv_fill_miter_olit", [i64, i64, i32, i32, i32], []), 24),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 640),
   (("bv_check_miter_root", [i64], [LeanQbe.T.Ty.bool]), 32),
   (("bv_init_workspace", [i64, i64, i64, i64], [LeanQbe.T.Ty.bool]), 176),
   (("bv_eval_program", [i64], [LeanQbe.T.Ty.bool]), 592),
   (("bv_eval_node", [i64, i32], [LeanQbe.T.Ty.bool]), 560),
   (("bv_eval_ops_div_cpop", [i64, i32], [LeanQbe.T.Ty.bool]), 496),
   (("bv_eval_ops_shift_mul", [i64, i32], [LeanQbe.T.Ty.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [LeanQbe.T.Ty.bool]), 352),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 432),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [LeanQbe.T.Ty.bool]), 336),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [LeanQbe.T.Ty.bool]), 240),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 224),
   (("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [LeanQbe.T.Ty.bool]), 208),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 72),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 8),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 240),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_slice_ok", [i64, i32, i32], [LeanQbe.T.Ty.bool]), 0),
   (("bv_dimacs_write", [i64, i32], [LeanQbe.T.Ty.bool]), 208),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_dec", [i64, i32], [i64]), 32),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0),
   (("bv_hash_pair", [i32, i32], [i32]), 0),
   (("bv_validate", [i64, i64], [LeanQbe.T.Ty.bool]), 160),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [LeanQbe.T.Ty.bool]), 96),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]), 30928),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 704),
   (("ar_check_main", [i64, i64, i64, i64, i64], [LeanQbe.T.Ty.bool]), 688),
   (("arisca_check_aig", [i64, i64, i64], [LeanQbe.T.Ty.bool]), 656),
   (("ar_setup_dynamic", [i64], [LeanQbe.T.Ty.bool]), 64),
   (("ar_do_cone", [i64], [LeanQbe.T.Ty.bool]), 608),
   (("ar_do_gate", [i64], [LeanQbe.T.Ty.bool]), 312),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_install_rule", [i64, i32, i32], [LeanQbe.T.Ty.bool]), 112),
   (("ar_dcanon", [i64, i64], [i32]), 96),
   (("ar_daxpy", [i64, i64, i64], []), 0),
   (("ar_dmul", [i64, i64, i64], []), 32),
   (("ar_dlit", [i64, i32, i32], []), 32),
   (("ar_dzero", [i64], []), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [LeanQbe.T.Ty.bool, i64]), 152),
   (("ar_build_R", [i64, i32], [LeanQbe.T.Ty.bool]), 160),
   (("ar_store_rule", [i64, i32], [LeanQbe.T.Ty.bool]), 72),
   (("ar_load_rule", [i64, i32], [LeanQbe.T.Ty.bool]), 144),
   (("ar_build_sp0", [i64], [LeanQbe.T.Ty.bool]), 416),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [LeanQbe.T.Ty.bool]), 112),
   (("ar_apply", [i64, i32], [LeanQbe.T.Ty.bool]), 560),
   (("ar_merge_products", [i64, i32], []), 336),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_sort_combine", [i64], [i32]), 144),
   (("ar_compact", [i64], []), 40),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_mvanish", [i64, i64], [LeanQbe.T.Ty.bool]), 48),
   (("ar_msig", [i64], [i64]), 48),
   (("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [LeanQbe.T.Ty.bool]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_parse_art_header_and_tables", [i64, i64, i64], [LeanQbe.T.Ty.bool]), 112),
   (("ar_parse_aig", [i64, i64, i64], [LeanQbe.T.Ty.bool]), 104),
   (("ar_pvarint", [i64, i64, i64], [LeanQbe.T.Ty.bool, i64, i32]), 8),
   (("ar_pch", [i64, i64, i64, LeanQbe.T.Ty.bits 8], [LeanQbe.T.Ty.bool, i64]), 0),
   (("ar_pnum", [i64, i64, i64], [LeanQbe.T.Ty.bool, i64, i32]), 0),
   (("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_csub", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("u64_mul128", [i64, i64], [i64, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_next_word", [i64], [LeanQbe.T.Ty.bool, i32]), 16),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720)]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3
