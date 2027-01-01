module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X14))), ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X7))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X13))),
  ((XRegOrSp.reg (XReg.X10))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X15))),
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X12))), ((XRegOrSp.reg (XReg.X20)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X12)))),
  (.gpr ((XRegOrSp.reg (XReg.X13)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X14)))), (.slot 13 .w64),
  (.slot 16 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 0 .w64), (.slot 6 .w64),
  (.slot 5 .w64), (.slot 14 .w64), (.slot 15 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_arisca_full_solve_and_check_aig : armIsa.Hints := _decH #[
  "b36000000102030202020405060708191A1B121C010204020D0E001E050001051E020100000F0704040G02",
  "02050G121H0003010I03050704040J050205020201020502020K02020202020402070E010502020L04040L",
  "0L020L0A140D040K121M1D3I0L03440I03070E01040L020L0L020L0A340D0K121M143I0L03540I030M0234",
  "050E05020504030J0D1E1D74050524051K1K0K6E1M370D030E1D0D0K011D1M470D031DH001D00100000000",
  "8DP9X1CN86N7ML6VIVOTBRAM7X6D5K0D+200JJYMPXTGYBJYIQY1H6N7RX1CP9XLFL6VOTBRSXRTXPUMVN8Y8X",
  "00Jka1000KP9X1CXTGY8X0XLFYU7N8YMPYBJYIQY1H6N7RL6VOTBRSXRTXPUMV1IKZma2105KP9X1CXTGY8X0X",
  "LFYU7N8YMPYBJYIQY1H6N7RL6VOTBRSXRTXPUMV0KZma2002LP9X1CXTGY8X0XLFYU7N8ZBAYMPYBJYIQY1H6N",
  "7RL6VOTBRSXRTXPUMV1ILdWe2103IXLFX1CL6VOTBRSXRTXPUMVP9N8YMPXTGYBJYIQY1H6N7R0IYXQ000JYMP",
  "XTGYBJYIQY1H6N7RX1Ca47P9XLFL6VOTBRSXRTXPUMVN81IJya1114JYMPXTGYBJYIQY1H6N7RX1Ca47P9XLFL",
  "6VOTBRSXRTXPUMVN80Jya1002KYMPXTGYBJYIQY1H6N7RX1Ca47P9aEAXLFL6VOTBRSXRTXPUMVN81IKXva111",
  "9DL6bMJbI2X1CP9XLFN8VOTBRSXRTXPUMV0Dy8000DXLFX1CL6VOTBRSXRTXPUMVbMJbI2P9N814DXQ100DXLF",
  "X1CL6VOTBRSXRTXPUMVbMJbI2P9N814DXQ1035L6bMJbI2X1CP90580007L6bMJbI2X1CP9XLFN81D781026L6",
  "bMJbI2X1CP92Y0KH1D6811N02001V23D10222DX523E35224E1235512361A4306317723F3823218228DB23G",
  "9C22A5XH223FXU42912A20G33534B37C38D39E3AF3BG3C00407120C722A242253123C10229G1E2B42C72D8",
  "2E92FA2GB21CX1A26028522625D23EXP86260606062606F6X364606D646060606263646162616161616261",
  "69606360656562606E6C646663656563606E6D6H6260646F696762606M6P6ZuWWWXuYrgamYWYrgmWWWWWdm",
  "WrbeuWWWWWXuWgoqWWWWWWWWWWWWWWWbWWWWYWWXWWgrWWW00YWWWWXWWWWWWXWbWWWWWWWWaWXeWWWWWWWWXW",
  "WqWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00XWWYWemWeWWWWmYmWWWmogmYWWqWWWWYfYammWgWWWWYfXXa",
  "mWWWeamggmaWgXambggXWWXWoL0eWWWWWWWWmWWWWWWWWeWWWWmWWWWeXWmWWWWWWWWWXWueWWWWWWmcXWWXaW",
  "WoWWXWeWWWse00d/////y//udkl/l///+lul//++Wg/v/+Z////vivo+l/X////viyyo////foWWY/p/hzs/nh",
  "eX//yygL000H24H00"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 640)]

@[expose] def hint_arisca_full_solve_and_check_bytes : armIsa.Hints := _decH #[
  "X9500000070307070704050M060K1A1900010D03147I05052I05370707050D050D1K1K2K2K2K2K1K070650",
  "01D0010000000087P95862K6JMLKNA0700007P95862K6JMLKNA1I701007P95862K6JMLKNA1I70104020E9Y",
  "1A30731C32D33E34122270222C1I662606060626069636F696D6062626N60606rgrgeWWqWmWrgqWXeWW00a",
  "WeXeWWWWWWWW00XaWWaWqWWWaqWeaL0aWWWWWnWWWWWWWWYWWbo00d///////yp//p+Z///ot/dYL0005000"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List armIsa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 640),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 96)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
