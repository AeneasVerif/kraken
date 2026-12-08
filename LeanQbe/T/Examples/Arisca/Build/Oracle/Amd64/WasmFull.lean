module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r15), (Reg64.rdx), (Reg64.rbx), (Reg64.rsi), (Reg64.rax), (Reg64.rdi), (Reg64.r8),
  (Reg64.r9), (Reg64.r14), (Reg64.rcx), (Reg64.r12)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.rdx)), (.flag (CondCode.c)),
  (.gpr (Reg64.r8)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.r14)),
  (.gpr (Reg64.rsi)), (.gpr (Reg64.r12)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)),
  (.gpr (Reg64.rcx)), (.gpr (Reg64.rbx)), (.vec (RegMm.mm0)), (.vec (RegMm.mm1)),
  (.gpr (Reg64.r15)), (.slot 5 .w64), (.slot 4 .w64), (.slot 7 .w64), (.slot 13 .w64),
  (.slot 12 .w64), (.slot 11 .w64), (.slot 10 .w64), (.slot 14 .w64), (.slot 6 .w64),
  (.slot 9 .w64), (.slot 8 .w64), (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : x64Isa.Hints := _decH #[
  "aH60000001020302040402030506041617121819010A020A070B001B030001031B0A010000070A090A0202",
  "03081C1C000301020303020A0A0A030A030A0A010A032D521A0B01030D010C01010A010C4E1F1A01034D0A",
  "03020B010A010D01010A010D1A3E1F1A01031D3A0D030C0A32030B030G030203080A1B1E5A03032A031A1A",
  "6B1D3C0A030B1A0A0C011A140A3D0A031AH001A001000000008CP6X19N4L56G7CV8THRIMJ5DX670Ck200JK",
  "L5YLKXS8YALYHMY0N6G7OX19P6XL7VPTHRIXQQXMRMJN4XN9Y720Kke0000KP6XN9X19XS8Y72XL7N4L5YLKYA",
  "LYHMY0N6G7OVPTHRIXQQXMRMJ1AKZmW4105KP6XN9X19XS8Y72XL7N4L5YLKYALYHMY0N6G7OVPTHRIXQQXMRM",
  "J0KZmW4002LP6XN9X19XS8Y72XL7N4Z8CL5YLKYALYHMY0N6G7OVPTHRIXQQXMRMJ1ALdWW4103IXL7X19L5VP",
  "THRIXQQXMRMJP6N4YLKXS8YALYHMY0N6G7O0IXQ000JL5YLKXS8YALYHMY0N6G7OX19ZR2P6XL7VPTHRIXQQXM",
  "RMJN41DJye0114JL5YLKXS8YALYHMY0N6G7OX19ZR2P6XL7VPTHRIXQQXMRMJN40Jye0002KL5YLKXS8YALYHM",
  "Y0N6G7OX19ZR2P6a5DXL7VPTHRIXQQXMRMJN41AKXwe0119DL5b78b3GX19P6XL7N4VPTHRIXQQXMRMJ0Dy800",
  "0DXL7X19L5VPTHRIXQQXMRMJb78b3GP6N41ADXQ100EXL7X19L5VPTHRIXQQXMRMJbCEb78b3GP6N41AEXQ103",
  "5L5b78b3GX19P60580007L5b78b3GX19P6XL7N41A781025L5b78b3GX19P61A5811X108001023045056K237",
  "7B23511234852245V23840221832363123E9123B962391123A922298423C40229B723B46229512246B23D2",
  "72298Z2224C0221B0830532731633302024C2233123332225036233272261P224772249122441224512246",
  "1ZR6dWWWWZmbgqoWeWgqeWWWWWkWXbuWWWWWWyWatWWWWWXbgomWWWWYmWWWYWWXWWgrWWW00aWWWWYWWWWWWa",
  "WqWWWWWWWeWYmWWWWWWWmWgWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00YWWaWnWWmWWWYWgWWXXarWaWXeWWX",
  "anYeeWbWWWfaeoeWWWaYebbeYWgXambggXWWXWoL0mWWWWWWWWWWWWWWWWmWWWXWWWaWmeWWWWWWWWaYWWWWWW",
  "WWZWmWWmWWWWWWWeWWWqe00l/////v//mky/+////v/X//zyWr/p/yd//ysivld/m///bpcfl///qvWWXlv/hz",
  "s/nheX//yygL000F42A8000"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 752)]

@[expose] def hint_arisca_full_solve_and_check_bytes : x64Isa.Hints := _decH #[
  "X95000000A030A0A0A06030C0408121600010A031E5A03032A033A0A0A03080305181828282828180A0450",
  "01A0010000000087P65D6SK4JCL8N20700007P65D6SK4JCL8N21A701008P65D6SK4JCL8N2VE1A801050202",
  "3I2331XA632731630922290222610XgrgqmWXeXWXgnWXeWW00eWmYmWWWWWWW00YeWWeXeWWaqWeaL0eWWWWX",
  "YWWWWWWWYWWbY00l///////vd//dyd//ot/dYL00041200"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 752),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull
