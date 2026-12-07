module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r15), (Reg64.rdx), (Reg64.rax), (Reg64.rdi), (Reg64.r8), (Reg64.r9), (Reg64.r14),
  (Reg64.rbx), (Reg64.rcx), (Reg64.rsi), (Reg64.r12)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.rdx)), (.flag (CondCode.c)),
  (.gpr (Reg64.r8)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.r14)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.r12)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)),
  (.gpr (Reg64.rcx)), (.gpr (Reg64.rsi)), (.gpr (Reg64.r15)), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 8 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 4 .w64), (.slot 3 .w64),
  (.slot 13 .w64), (.slot 7 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : x64Isa.Hints := _decH #[
  "b460000001020302040402030506041617121819010A020A070B001B030001031B0A010000070A090A0202",
  "03081C1C000301020303020A0A0A030A030A0A010A032D522B014D4D4D4D0A0D01034D0A030D0B011A3202",
  "4C024C024C0A0201031A320A030C0A3E030B0302030E030D0A1B1A7C0A01032C031A1A6B011C381C381C38",
  "1C380A0C01031C380A030B1A01140A3704074C04074C04074C0A0401131A140A370A031AI001A001000000",
  "008CX19N46E7CP6L5V8TFRGMH5DX670Ck100JJYLIXS8YAJYHKY0L6E7MX19P6XL7L5VNTFRGXQOXMPMHN4Y72",
  "0Jka0000JX19XS8Y72XL7N4YLIYAJYHKY0L6E7MP6L5VNTFRGXQOXMPMH1AJXuW1100JX19XS8Y72XL7N4YLIY",
  "AJYHKY0L6E7MP6L5VNTFRGXQOXMPMH1AJXuW1105IXL7X19L5VNTFRGXQOXMPMHN4P6YLIXS8YAJYHKY0L6E7M",
  "0IXQ000JYLIXS8YAJYHKY0L6E7MX19ZVDP6XL7L5VNTFRGXQOXMPMHN41AJya0110JYLIXS8YAJYHKY0L6E7MX",
  "19ZVDP6XL7L5VNTFRGXQOXMPMHN41AJya011BDX19L5bJDbF2XL7N4P6VNTFRGXQOXMPMH0Dy1000DXL7X19L5",
  "VNTFRGXQOXMPMHbJDbF2N4P61CDXQ100DXL7X19L5VNTFRGXQOXMPMHbJDbF2N4P61CDXQ1035L5bJDbF2X19P",
  "60580007X19L5bJDbF2XL7N4P61A711007X19L5bJDbF2XL7N4P61A711055L5bJDbF2X19P61A581105L5bJD",
  "bF2X19P61A581105L5bJDbF2X19P61A5811T06001023034K2385B23611235652226V23920221932377123D",
  "812348623A11233822289423B202284723426228612227B23C9Z6229B0221406303314325F43493312A230",
  "294213241252X222287222A1222512226122271ZR6XuWWZulXydWWWZmWZqzdfuWgrfaWmWgrgWWWWWWyWW+d",
  "nykWWWyWXy+ldWbbgomWWWWYmWWWYWWXWWgrWWW00XWWYaWWWWWWWWYWWqWWWWWWWWWWWeXeWWWWWWWWmWbWWW",
  "WWWWWmWgWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00mWXYWWWWWWWmnWWgWWWWWWfWWWWaWqWWWYYfgWeWYmWWW",
  "WWYeeWbWWWWWYeWWWaYebbeYWgXambggXWWXWoL0aWXWeXWaWmWWWWXWWWWWWWWWWWWWYWWWWXWWWWYWeZWucX",
  "WWWWWmaYXWWWWWWWWZWmWWqWWWWWWWeWWWqe00Z/////+l/zv//////+ky//X//////b////p+Z///xuXh/d/u",
  "l/////vld/m/////vl///qvWWXlv/hzs/nheX//yygL000E47A6000"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 672)]

@[expose] def hint_arisca_full_solve_and_check_bytes : x64Isa.Hints := _decH #[
  "XA5000000A030A0A0A06030C040D121A00010A031A760A010326033A0A0A030503051616262626261C0A04",
  "5001A0010000000087PQ586LK4JCLDN20700007PQ586LK4JCLDN216701007PQ586LK4JCLDN216701060207",
  "9I233162322X8431430822280222410XgrgqmWXeXWWrgqWXeWW00eWmYmWWWWWWWW00YeWWeXeWWWaqWeaL0e",
  "WWWWXYWWWWaWWWYWWbY00l///////vd//dyd///ot/dYL00041700"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 672),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104)]

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]), 30928),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 720),
   (("ar_check_main", [i64, i64, i64, i64, i64], [.bool]), 704),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 672),
   (("ar_setup_dynamic", [i64], [.bool]), 64),
   (("ar_do_cone", [i64], [.bool]), 624),
   (("ar_do_gate", [i64], [.bool]), 312),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_install_rule", [i64, i32, i32], [.bool]), 112),
   (("ar_dcanon", [i64, i64], [i32]), 96),
   (("ar_daxpy", [i64, i64, i64], []), 0),
   (("ar_dmul", [i64, i64, i64], []), 32),
   (("ar_dlit", [i64, i32, i32], []), 32),
   (("ar_dzero", [i64], []), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [.bool, i64]), 152),
   (("ar_build_R", [i64, i32], [.bool]), 160),
   (("ar_store_rule", [i64, i32], [.bool]), 72),
   (("ar_load_rule", [i64, i32], [.bool]), 144),
   (("ar_build_sp0", [i64], [.bool]), 432),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_apply", [i64, i32], [.bool]), 576),
   (("ar_merge_products", [i64, i32], []), 352),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_sort_combine", [i64], [i32]), 160),
   (("ar_compact", [i64], []), 40),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48),
   (("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [.bool]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("ar_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("ar_pch", [i64, i64, i64, .bits 8], [.bool, i64]), 0),
   (("ar_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_csub", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("u64_mul128", [i64, i64], [i64, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720)]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH1
