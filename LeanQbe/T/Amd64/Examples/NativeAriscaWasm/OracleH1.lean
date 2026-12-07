module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rdx, Reg64.rbx, Reg64.rsi, Reg64.rax, Reg64.rdi, Reg64.r8, Reg64.r9,
  Reg64.r12, Reg64.r14, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rdx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.gpr Reg64.rdi), (.gpr Reg64.r9), (.gpr Reg64.rsi), (.gpr Reg64.r12),
  (.gpr Reg64.rax), (.flag CondCode.nz), (.gpr Reg64.r14), (.gpr Reg64.rcx), (.gpr Reg64.rbx),
  (.vec RegMm.mm0), (.vec RegMm.mm1), (.gpr Reg64.r15), (.slot 4 .w64), (.slot 6 .w64),
  (.slot 7 .w64), (.slot 13 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 10 .w64),
  (.slot 14 .w64), (.slot 5 .w64), (.slot 9 .w64), (.slot 8 .w64), (.slot 2 .w64),
  (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : x64Isa.Hints := _decH #[
  "bD6000000102030204040203050604161217181801090209020A001A030001031A090100000B0908090202",
  "03071C1C0003010203030209090903090309090109032D52190A01030D010C010109010C4E1F1901034D09",
  "03020A0109010D010109010D193E1F1901031D390D030C0932030A030G03020307091A197C0901032C0319",
  "196A010D1C321C321C321C320901031D3C09030A19010D14093C040C42040C42040C420901131914093D09",
  "0319K0019001000000008EP6X18N46G7CX62X6HL5VBVIT7RHMJ5D0EZu200JLYLKXS7YALYHMY0N6G7OX18P6",
  "X6HXLBL5VITPRHXQQXMRMJN4XN8Y720Lya0000LP6XN8X18XS7Y72XLBN4YLKYALYHMY0N6G7OX6HL5VITPRHX",
  "QQXMRMJ19LdWW4105LP6XN8X18XS7Y72XLBN4YLKYALYHMY0N6G7OX6HL5VITPRHXQQXMRMJ0LdWW4002MP6XN",
  "8X18XS7Y72XLBN4Z8CYLKYALYHMY0N6G7OX6HL5VITPRHXQQXMRMJ19MkWW4103JX6HXLBX18L5VITPRHXQQXM",
  "RMJN4P6YLKXS7YALYHMY0N6G7O0JZK000KYLKXS7YALYHMY0N6G7OX18ZR2P6X6HXLBL5VITPRHXQQXMRMJN41",
  "DKXua0114KYLKXS7YALYHMY0N6G7OX18ZR2P6X6HXLBL5VITPRHXQQXMRMJN40KXua0002LYLKXS7YALYHMY0N",
  "6G7OX18ZR2P6a5DX6HXLBL5VITPRHXQQXMRMJN419LZna0119EX18L5b77b3GXLBN4P6X6HVITPRHXQQXMRMJ0",
  "EXu1000EX6HXLBX18L5VITPRHXQQXMRMJb77b3GN4P61CEZK100EX6HXLBX18L5VITPRHXQQXMRMJb77b3GN4P",
  "61CEZK1035L5b77b3GX18P60580007X18L5b77b3GXLBN4P619711028X18L5b77b3GXLBN4c8DP619811035L",
  "5b77b3GX18P619581125L5b77b3GX18P619581106L5b77b3GX18P6dGD196X811X208001023045056K23777",
  "23683434129612214C2341C2341B23840221832353123EA123BA62391123AA222A8423C4022AB723B4622A",
  "512246B23D2722A8Z2224C0221B0830531632733302024C22331233328250233261272X222477224912224",
  "12245122461ZR6yWWZulXydWWWXuWZqzdfuWbgqoWeWbgrWWWWWWkWXbuWWWWWWyWatWWWWWXbgomWWWWYmWWW",
  "YWWXWWgrWWW00mWXYWWWWWWWWXWWgWWWWWWWWWWWaWqWWWWWWWWeWYmWWWWWWWmWgWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWW00eWWnWWWWWWWeemWbWWWWWWamWWWYWgWWWXXarWaWXeWWXanYeeWbWWWfaeoeWWWaYebbeYWgX",
  "ambggXWWXWoL0YWWWeXWaWmWWWWWWWWWWWWWWWWWWXWWWWWmWWWXWWWaWmeWWWWWWWWaYWWWWWWWWZWmWWmWWW",
  "WWWWeWWWqe00X//////d/+y///////dkl/m//////o////v/X///zyWr/p/yd//ysivld/m///bpcfl///qvWW",
  "Xlv/hzs/nheX//yygL000F4289000"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

@[expose] def hint_arisca_full_solve_and_check_bytes : x64Isa.Hints := _decH #[
  "XA500000090309090906030C040712190001090319760901032603390909030503051616262626261C0904",
  "500190010000000087PS5D6TK4JCL7N20700007PS5D6TK4JCL7N216701007PS5D6TK4JCL7N216701060202",
  "3I233162324X8431630A222A0222610XgrgqmWXeXWWrgqWXeWW00eWmYmWWWWWWWW00YeWWeXeWWWaqWeaL0e",
  "WWWWXYWWWWaWWWYWWbY00l///////vd//dyd///ot/dYL00041200"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104)]

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]), 30928),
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

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1
