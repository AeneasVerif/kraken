module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X13))), ((XRegOrSp.reg (XReg.X12))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X10))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X15))),
  ((XRegOrSp.reg (XReg.X14))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X2)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X14)))),
  (.gpr ((XRegOrSp.reg (XReg.X15)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X12)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.slot 9 .w64), (.slot 17 .w64), (.slot 14 .w64),
  (.slot 16 .w64), (.slot 18 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 10 .w64),
  (.slot 15 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : armIsa.Hints := _decH #[
  "bR600000010203020202040506070814191A121B01020C0C020D001D050001051D0C0100000E0F0G0G020C",
  "0C05071H1I0003010C03050F0G0G0G050H050H0H010H050C0C0J0C0C0C0C0C0G0C0G0D011C0H0C0F0H0H0H",
  "1F0H0H0H1F0H0H0H1F020H01031H0H1F02030C0D015G0G4H0G4H0G4H020G01035G02030C023G050D050K05",
  "0G030J0I1D1I720I010522051I1I0I6D011702120C073C073C07320I02010312370I030D1601124702074C",
  "02074C02074C0I0201131612470I0316I0016001000000008DX1BN86K7IP4L6VGVLTAR9M75JX620D+100JJ",
  "YMMXT7YBNYIOY1I6K7PX1BP4XLEL6VLTAR9XRQXPRMSN8Y8F0Jka1000KX1BXT7Y8TXLEN8YUGYMMYBNYIOY1I",
  "6K7PP4L6VLTAR9XRQXPRMS12KZmY1100KX1BXT7Y8TXLEN8YUGYMMYBNYIOY1I6K7PP4L6VLTAR9XRQXPRMS12",
  "KZmY1105IXLEX1BL6VLTAR9XRQXPRMSN8P4YMMXT7YBNYIOY1I6K7P0IYXQ000JYMMXT7YBNYIOY1I6K7PX1Ba",
  "0CP4XLEL6VLTAR9XRQXPRMSN812Jya1110JYMMXT7YBNYIOY1I6K7PX1Ba0CP4XLEL6VLTAR9XRQXPRMSN812J",
  "ya111BDX1BL6bKJbGKXLEN8P4VLTAR9XRQXPRMS0Dy1000DXLEX1BL6VLTAR9XRQXPRMSbKJbGKN8P412DXQ10",
  "0DXLEX1BL6VLTAR9XRQXPRMSbKJbGKN8P412DXQ1035L6bKJbGKX1BP40580007X1BL6bKJbGKXLEN8P41I711",
  "007X1BL6bKJbGKXLEN8P41I711055L6bKJbGKX1BP41I581105L6bKJbGKX1BP41I581105L6bKJbGKX1BP41I",
  "5811Q04001012V239202239XD23A4323I5623C0123B2743E33F6823G782229B23H8Z6228E0223G0K33932A",
  "30138B37C34D31E3643D535F0600F0712F50225D6221G1228E222461436835F0405128H1I2932A22102B82",
  "C72862F52D42E1X2224A3222B4225C52259Y286260606062606F6X364606D6460606062636461626161616",
  "16261686062616361636163606863646D666666606D6H6260646F60696762606M6K606D6K676767606H6+W",
  "WXydm+ZuWWXuWXuykYWXgrYeXWWrgqWWWWWXyWXylZu+WWXWWYXWmWWWWWWWWWWWbWWWWYWWXWWgrWWW00mWXY",
  "WWWWWWWWXWWgWWWWWWWWWWWmYmWWWWWWWXWWgWWWWWWWXWWqWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00eWWnW",
  "WWWWWWeemWbWWWWWXaWWWWeXeWWWaaoqWmWbWWWWWWammWgWWWWWamWWWeamggmaWgXambggXWWXWoL0YWWmaW",
  "mYWeWWWWWmeaYWWWWWeWWWaWWWWYWWWWaWmcXmiYWWWWXWuicWWWWWWWmcXWWXaWWmWWWWeWWWqe00X//////d",
  "/+y///////dkl/m/////yt////dyd///tmYt+l/m//////o+l/X/////o////foWWY/p/hzs/nheX//yygL000",
  "J000"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 672)]

@[expose] def hint_arisca_full_solve_and_check_bytes : armIsa.Hints := _decH #[
  "XA500000070307070704050I020J1E1G00010603147C0401052C05370707050605061J1J2J2J2J2J1J0702",
  "500160010000000087PG5B6KK2JILJNE0700007PG5B6KK2JILJNE1C701007PG5B6KK2JILJNE1C70104020A",
  "8Y2A32333A34F3123052225022221J662606060626069636F60696D6062626N60606XgrgqmWXeXWWrgqWXe",
  "WW00eWmYmWWWWWWWW00YeWWeXeWWWaqWeaL0eWWWWXYWWWWaWWWYWWbY00l///////vd//dyd///ot/dYL0005",
  "000"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List armIsa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 672),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 96)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
