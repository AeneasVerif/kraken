module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rax), (Reg64.rdi), (Reg64.r8), (Reg64.r9), (Reg64.r12), (Reg64.rbx), (Reg64.rcx),
  (Reg64.rbp), (Reg64.rdx), (Reg64.rsi)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.r8)), (.flag (CondCode.c)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r12)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)), (.gpr (Reg64.rcx)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)), (.slot 14 .w64), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 5 .w64), (.slot 8 .w64), (.slot 13 .w64), (.slot 12 .w64), (.slot 11 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : x64Isa.Hints := _decH #[
  "b46000000102030202020403050602161714181801090409070A001A030001031A09010000070908090404",
  "03041B1B0003010C03030C09090903090309090109032D5C2A014D4D4D4D090D01034D09030D0A01193C0C",
  "4B0C4B0C4B090C0103193C09030B0939030A030C0309030D091A1B790B0103290319196A011B341B341B34",
  "1B34090B01031B3409030A190112093702074B02074B02074B0902011319120937090319H001900108DX18",
  "N26C7EP6L5VBVFTGRHMI5DX670D+100JJYLJXS4YAKYHLY0M6N7EX18P6XL7L5VFTGRHXQOXMPMIN2Y7C0Jka0",
  "000JX18XS4Y7CXL7N2YLJYAKYHLY0M6N7EP6L5VFTGRHXQOXMPMI19JXuW1100JX18XS4Y7CXL7N2YLJYAKYHL",
  "Y0M6N7EP6L5VFTGRHXQOXMPMI19JXuW1105IXL7X18L5VFTGRHXQOXMPMIN2P6YLJXS4YAKYHLY0M6N7E0IXQ0",
  "00JYLJXS4YAKYHLY0M6N7EX18ZVDP6XL7L5VFTGRHXQOXMPMIN219Jya0110JYLJXS4YAKYHLY0M6N7EX18ZVD",
  "P6XL7L5VFTGRHXQOXMPMIN219Jya011BDX18L5bJDbFCXL7N2P6VFTGRHXQOXMPMI0Dy1000DXL7X18L5VFTGR",
  "HXQOXMPMIbJDbFCN2P619DXQ100DXL7X18L5VFTGRHXQOXMPMIbJDbFCN2P619DXQ1035L5bJDbFCX18P60580",
  "007X18L5bJDbFCXL7N2P619711007X18L5bJDbFCXL7N2P619711055L5bJDbFCX18P619581105L5bJDbFCX1",
  "8P619581105L5bJDbFCX18P6195811U04001012K238372374363653E62671235752206V239002269323A53",
  "23B6623381234622269423C00226B723B06226612207B23D9Z6229C0228B0630131232304090283E434933",
  "82A210294283221232X222087220A1220512206122071ZR6XuWWZulXydWWWZmWZqzdfuWgrfaWmWgrgWWWWW",
  "WyWW+dnykWWWyWXy+ldWbbgomWWWWYmWWWYWWXWWgrWWW00XWWYaWWWWWWWWYWWmWWWWWWWWWWWeXWWWWWWWWW",
  "mWaWWWWWWWWmWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00mWXYWWWWWWWmnWWgWWWWWWfWWWWaWqWWWYYfgWe",
  "WYmWWWWWYeeWbWWWWWYeWWWaYebbeYWgXambggXWWXWoL0aWXWeXWaWmWWWWXWWWWWWWWWWWWWYWWWWXWWWWYW",
  "eZWucXWWWWWmaYXWWWWWWWWZWmWWqWWWWWWWeWWWqe00X/////+l/zv//////+ky//X//////b////p+Z///xu",
  "Xh/d/ul/////vld/m/////vl///qvWWXlv/hzs/nheX//yygL000F3574"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

@[expose] def hint_arisca_full_solve_and_check_bytes : x64Isa.Hints := _decH #[
  "XA500000090309090906030B020D1C190001090316790601032903390909030503051616262626261B0902",
  "40019001087PQ5N6MK2JBLDNC0700007PQ5N6MK2JBLDNC19701007PQ5N6MK2JBLDNC1970106H2339123486",
  "2320X8431230622260222210XgrgqmWXeXWWrgqWXeWW00eWmYWWWWWWWWW00YeWWeXeWWWaqWeaL0eWWWWXYW",
  "WWWaWWWYWWbY00d///////vd//dyd///ot/dYL00050"]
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

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull
