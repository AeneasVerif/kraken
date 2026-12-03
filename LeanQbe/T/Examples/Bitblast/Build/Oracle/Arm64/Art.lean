module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X23))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X6)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))), (.slot 0 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.slot 5 .w64), (.slot 8 .w64), (.slot 6 .w64),
  (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_bv_write_u32_le : armIsa.Hints := _decH #[
  "C3001020212020212020213030104001012436464636XXX000000YYY10///V00000"]
@[expose] def ext_bv_write_u32_le : List (SigEntry × Nat) := []

@[expose] def hint_bv_check_miter_root : armIsa.Hints := _decH #[
  "L4404040204000002150210000215021000040410061001000108020310204102301322204230222220423",
  "022222000000XWaW00omYWgO0y/z/t/V0001234"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : armIsa.Hints := _decH #[
  "G37040807297A0907062A062B0C040407600100010045D4E6F9814401015B46F985D4E0500005B45D4E6F9",
  "81A501005B45D4E6F981A5010355D4E6F98B4050001060560320710eWbgrW00eWWaWmWWWW00aaWYWgWWWW8",
  "0XWWWWXWWWW00dqd/v/X////D0000534578"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560)]

@[expose] def hint_bv_bitblast_to_amit : armIsa.Hints := _decH #[
  "YM6G0G000C000C05000C000F0F00062H0E1G100000001F0F0F100000000010000E021E180202022D1I0J06",
  "0I0I0K0K080202020G061L05113F0D0E0203030E0F0F0D0C121F2E3J0I053333071D0201330201330D0C00",
  "0050010001046849L4D7E6H520600098Y7MXP884Y3KY48XKNXLOQH080000BY7MXP884Y3KY48XKNXLOQHY0I",
  "YBLXUJ1DBXe01129Y7LY7MXP884Z0FZ7JZ8IZ3EY3K1D9b01170A09A04B0700C6031XN20815431832102081",
  "I2302X32211322120kZmWyyZsqWWXuYWWWXeWWWnXWWWWWW00eWWWWWXWWWmWWWWWWWWWWWWWWWfWWYW00aWWW",
  "aWWmWWeWWWeXeWeWWWWWWeWaWnf50dXuWiiXoWWmayWWZcWXWYgaiWWYmeaG0d//p///t/+///d///lzl/d///",
  "///l/p+jaL0003A34578DEF9C"]
@[expose] def ext_bv_bitblast_to_amit : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 608),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_write_u32_le", [i64, i64, i32], []), 0)]

@[expose] def hint_bv_solve_bytes_art : armIsa.Hints := _decH #[
  "ZR6G0G0G000C000C000C00010100062A0900061G121101220G120202021P0P020101011000020112120202",
  "0222110Q060102010Q0700000B0R06001Q790Q0706290642122112022G192R3S0510071Q3T3T0Q0T3U3U0Q",
  "0T3U3U0T0U3Q3Q0Q0T3U3U0T0U3Q3Q0Q0T3U3U0T0U3Q3Q0A0Q071C101Q3T3T0Q0T3U3U0A0C10700100010G",
  "DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR0DZW0000DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR19",
  "DZW0100DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR19DZW01048YI064737NY1PZL9ZSSZOR1A8c01108Y",
  "I064737NY1PZL9ZSSZOR1A8c01108YI064737NY1PZL9ZSSZOR1A8c011V08320046060031H23102434A30B5",
  "42B02010433B2A43230A322B352352E43123412226112362022260237102227023620226112381020G1022",
  "B3B2214122A052262XL430131G0202102210322B32422526632268022G162262022620XxmzuWWdkZtXxmzu",
  "kydkZtXxmWdjYYqorWaWYrgmWWWbWWWXXZbWWWWWW00XWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWWWYWeWWWWWW",
  "WWWWWWWWWWXaWWW00mWWWWYaWWWWWWWWWWWWWWWWWWmmWeWWWWXWbWWWWfYXWWWWWWeWfWWmfaL0zukuWYZtXx",
  "WzukudkZsXxmzmWZaWeWWWWWWmWWWWfmWaWfaiXWWWWgao00X///+l////xp/////////////////+k//l////",
  "y/m////avy//////l/j/+kaoL0009234"]
@[expose] def ext_bv_solve_bytes_art : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 608),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

@[expose] def hint_arisca_check_amit_bytes : armIsa.Hints := _decH #[
  "YE6G0G0G0615000C000C000C153G070K0J02070I0I000202020502020201060D0E1Q7P0Q07062P06421012",
  "0202220202220G0G0K05140E021E1A0938000008040C000510041007101E042214000610700100010E9XDD",
  "687O4FX2IPJOKQ0XEE0900009PJOKXDDQ0XEE687O4FX2I1P901009PJOKXDDQ0XEE687O4FX2I1P901055XDD",
  "6M7O4FX2I0500007XDD6M7O4FX2IPJYLK147Y01126XDD687J7O4FX2I14601180A07A03B086042051J23103",
  "20F1020D1YT23080230842081V22800ZWWWWWZmWWWmeaorWaWYrgmWWWWWWWWe00eWWWWWmWWWWWWWWWWYWeW",
  "WWWWWWWWWWWW00aWWaWeeWWWaqWWWWWXWbWWWWaYWegYfaoL0XWWWWWvuYWWYXmWWWWWmWWWYnzaWWaoW00///",
  "/n//t/ld///st/////y/m////px/dZxaowL0002834578DEF"]
@[expose] def ext_arisca_check_amit_bytes : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

@[expose] def hints : List armIsa.Hints := [hint_bv_write_u32_le, hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_bitblast_to_amit, hint_bv_solve_bytes_art,
    hint_arisca_check_amit_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art
