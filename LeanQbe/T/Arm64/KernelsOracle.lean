module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KernelsOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64
open Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X12))), ((XRegOrSp.reg (XReg.X14))),
  ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X15))), ((XRegOrSp.reg (XReg.X13))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X0)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X12)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X14)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X15)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.gpr ((XRegOrSp.reg (XReg.X0)))), (.slot 8 .w64),
  (.slot 7 .w64), (.slot 6 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.slot 0 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.eq))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_mul4x4_mul4x4 : armIsa.Hints := _decH #[
  "Z6301112130415161708090A0B090C0A0D0B0C040A0D0C0A0C040E090F040G0B0E0F0H040B0D0E040D050G",
  "0A0B050A0G0C0G0C0A0B0F0A0D0E040B0D0H040A050B0405060E0G0A06050E0C0E0C00050D00010A040501",
  "0002040605020003070E040300070C070C000rgqWWWWWWWWWbfA0000000Z//////////yZ//V000020100"]
@[expose] def ext_mul4x4_mul4x4 : List (SigEntry × Nat) := []

@[expose] def hint_addMod25519_addMod25519 : armIsa.Hints := _decH #[
  "S3217101103151618020C070C000C010C030I040I050I060I0307000101020230YqWWbfA0000000l+We//V",
  "0000000"]
@[expose] def ext_addMod25519_addMod25519 : List (SigEntry × Nat) := []

@[expose] def hint_subMod25519_subMod25519 : armIsa.Hints := _decH #[
  "S3710111203151618070I000I010I0203040C050C060C080C0700010201020230YqWWbfA0000000l/ye//V",
  "0000000"]
@[expose] def ext_subMod25519_subMod25519 : List (SigEntry × Nat) := []

@[expose] def hint_chacha20_chacha20Block : armIsa.Hints := _decH #[
  "fM2J1K1L1M1N1O1P111Q1D1F1G1A1E1B1HH204050608090A0B08090A0B0D0E0F0G03070001030700010204",
  "050608090A0B08090A0B0D0H0F0G0307000103070001030707030001010700030301070703010103070000",
  "0700000303010107070D0H0H0H0F0G0G0F0E0H0H0D0F0F0D0F0F0D0E0H0H0E0G0G0H0H0F0F0Q0Q08090908",
  "0A0B0B0A090B0B0D0A0A0A0909080B0D0D0E0A0A08080B0B0E0E020405060A090B0E08090A0B0D0H0F0G00",
  "030107000301070204050608090A0B08090A0B0D0H0F0G000301070003010700030303010707070003030E",
  "070707000007030E0E0103030707000001010D0H0H0H0F0G0G0F0E0H0H0D0F0F0D0F0F0D0E0H0H0E0Q0Q0D",
  "0D0F0F0G0G080909080A0B0B0A0B0808090A0A080909080A0B0B0H0A0A09090B0B0H0H0R0S0J0K0L0M0N0O",
  "0P010Q0D0F0G0A090B0H10H4TX4UX2VX0X0UX1SX2QX3OX4MX5KX6IPGOENCMAL8K6JH24563701QEFGA9BHRH",
  "Z//UHZ//V3VI38137436535634733032831930AeUA2B02312C22D3224482B52562372C8XSX060606068606",
  "06068606060686060606U636P636P63636060606860606068606060686060606U636P636P6366606060606",
  "0606060606060606060606YrgrgreWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWrgrgrA0XWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00mWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00YrivavorivavorixavmWWWWWWWWWgrpipcgr",
  "papcgrpapcWWWWWWWWWWWWWWW00/////////+l////////////////////////////////////////////////",
  "////////////V0009B01E9FGHIJKL00"]
@[expose] def ext_chacha20_chacha20Block : List (SigEntry × Nat) := []

@[expose] def hint_uf_find : armIsa.Hints := _decH #[
  "A4T0X72T13000X74T13000X72001T00101147230102010203M2A6A6XcWp3000eWaW80XYWn10ll/t/F00000",
  "00"]
@[expose] def ext_uf_find : List (SigEntry × Nat) := []

@[expose] def hint_uf_union : armIsa.Hints := _decH #[
  "15X7100000002040E300M0201M0XG00040G0/N0000301E00"]
@[expose] def ext_uf_union : List (SigEntry × Nat) := [(("find", [i64, i64], [i64]), 0)]

@[expose] def hint_uf_unionInline : armIsa.Hints := _decH #[
  "F40010X74310010X731020X74711020X71X75000000002674T203202002674T201202022K0L317201003K0",
  "L34T21230200416A666A6pWeYi1000YaWYWmW80nWeYa10Zxt/x+//F0000000"]
@[expose] def ext_uf_unionInline : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_mul4x4_mul4x4, hint_addMod25519_addMod25519,
    hint_subMod25519_subMod25519, hint_chacha20_chacha20Block, hint_uf_find, hint_uf_union,
    hint_uf_unionInline]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def mul4x4Hints : List armIsa.Hints := [hint_mul4x4_mul4x4]
@[expose] def addMod25519Hints : List armIsa.Hints := [hint_addMod25519_addMod25519]
@[expose] def subMod25519Hints : List armIsa.Hints := [hint_subMod25519_subMod25519]
@[expose] def chacha20Hints : List armIsa.Hints := [hint_chacha20_chacha20Block]
@[expose] def ufHints : List armIsa.Hints := [hint_uf_find, hint_uf_union, hint_uf_unionInline]

end LeanQbe.T.Arm64.KernelsOracle
