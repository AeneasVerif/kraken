module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X13))), ((XRegOrSp.reg (XReg.X14))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X12))),
  ((XRegOrSp.reg (XReg.X15))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X2)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X14)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.slot 9 .w64), (.slot 10 .w64), (.slot 17 .w64),
  (.slot 14 .w64), (.slot 16 .w64), (.slot 18 .w64), (.slot 12 .w64), (.slot 11 .w64),
  (.slot 15 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : armIsa.Hints := _decH #[
  "bP6000000102030202020405060704181917121A01020B020C0D001D050001051D020100000C020B0B0202",
  "05021E1F0003010G03050H0B0B0B050E050E0E010E050B0B0I0B0B0B0B0B0G0B0E0D011G0H0G0J0H0H0H1J",
  "0H0H0H1J0H0H0H1J0B0H01031H0H1J0B030G0D015E0E4H0E4H0E4H0B0E01035E0B030B0G3G050D050K050G",
  "030I0F1D127F0201052F051F1F6D011702120B173B173B17320F02010312370F030D1601124702074B0207",
  "4B02074B0F0201131612470F0316H001600108DX1AN46K7FP8L6VGVLT7R9MM5IX6C0D+100JJYLNXS2YAOYH",
  "PY0F6K7QX1AP8XLCL6VLT7R9XQRXMSMMN4Y7H0Jka1000KX1AXS2Y7TXLCN4YTEYLNYAOYHPY0F6K7QP8L6VLT",
  "7R9XQRXMSMM1BKZmY1100KX1AXS2Y7TXLCN4YTEYLNYAOYHPY0F6K7QP8L6VLT7R9XQRXMSMM1BKZmY1105IXL",
  "CX1AL6VLT7R9XQRXMSMMN4P8YLNXS2YAOYHPY0F6K7Q0IYXQ000JYLNXS2YAOYHPY0F6K7QX1AZVGP8XLCL6VL",
  "T7R9XQRXMSMMN41BJya1110JYLNXS2YAOYHPY0F6K7QX1AZVGP8XLCL6VLT7R9XQRXMSMMN41BJya111BDX1AL",
  "6bJIbFKXLCN4P8VLT7R9XQRXMSMM0Dy1000DXLCX1AL6VLT7R9XQRXMSMMbJIbFKN4P81FDXQ100DXLCX1AL6V",
  "LT7R9XQRXMSMMbJIbFKN4P81FDXQ1035L6bJIbFKX1AP80580007X1AL6bJIbFKXLCN4P81F711007X1AL6bJI",
  "bFKXLCN4P81F711055L6bJIbFKX1AP81F581105L6bJIbFKX1AP81F581105L6bJIbFKX1AP81F5811S040010",
  "12O23A36239202249X823B21225A123C2323I6B224B443E03F7823G582289B23H9Z6229E0225G0K33A34B3",
  "0138337C31D32E3623D635F0600F0512F50226D6222G1229E222261436935F0406129H1I2A32B42102382C",
  "72962F52D12E2X2226A3222B3226C522690XyWWZulXydmWWZmWZqzdemWgrfaWmWgrgWWWWWW+WW+dnylWWWm",
  "WXWmeWWWWWWWWWWWYmWWWYWWXWWgrWWW00XWWYaWWWWWWWWYWWmWWWWWWWWWWWeXWWWWWWWWWmWaWWWWWWWWmW",
  "eWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00mWXYWWWWWWWmnWWgWWWWWWfWWWWaWqWWWYYfgWeWYmWWWWWYeeWb",
  "WWWWWYeWWWaYebbeYWgXambggXWWXWoL0aWXWeXWaWmWWWWXWWWWWWWWWWWWWYWWWWXWWWWYWeZWucXWWWWWma",
  "YXWWWWWWWeZWmWWqWWmWWWWeWWWqe00X/////+l/zv//////+ky//X//////b////p+Z///xuXh/d/ul/////v",
  "ld/m/////vl///qvWWXlv/hzs/nheX//yygL000J0"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

@[expose] def hint_arisca_full_solve_and_check_bytes : armIsa.Hints := _decH #[
  "XA50000007030707070B050F020I1E1800010603147B0401052B05370707050605061I1I2I2I2I2I1I0702",
  "40016001087P85G6KK2JFLINE0700007P85G6KK2JFLINE1B701007P85G6KK2JFLINE1B7010402049Y2A32E",
  "33434F31230622260222210XgrgqmWXeXWWrgqWXeWW00eWmYWWWWWWWWW00YeWWeXeWWWaqWeaL0eWWWWXYWW",
  "WWaWWWYWWbY00d///////vd//dyd///ot/dYL00050"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List armIsa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 96)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
