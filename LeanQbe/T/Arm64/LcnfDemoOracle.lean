module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfDemoOracle

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64
open Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X21)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ge)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_e2eAddNat_0 : armIsa.Hints := _decH #[
  "5301112020310012001010200120656200040Y00dtN0000000"]
@[expose] def ext_e2eAddNat_0 : List (SigEntry × Nat) := []

@[expose] def hint_e2eFactAcc_0 : armIsa.Hints := _decH #[
  "X364120502150205060702180202171117090709000901070027050609071107050609076014A2BC102004",
  "4A8C7BA4124010218C01000244A7BA48C12401015Q24A8C7BA410501024Q2X904A8C04000906023045061X",
  "3230104071210A2301040712109430131704210271C4301317042102715I6A5l///////////U26N6D6aWWW",
  "WWeWWWWW20XWXWWYW80YeWaWeWmWWWnW00aWWXYmWmWWWW20X/Zl+d/d++l/uztV00024428600"]
@[expose] def ext_e2eFactAcc_0 : List (SigEntry × Nat) := []

@[expose] def hint_recDemo_0 : armIsa.Hints := _decH #[
  "I31120202151C1712111202033107050602074001C00100244571220102244IB1C201021RC01000402081F",
  "204142021520213G656D6eWagW9000amWeWm20aWWW00/+c/ll+/R0000342800"]
@[expose] def ext_recDemo_0 : List (SigEntry × Nat) := []

@[expose] def hint_treeDemo_0 : armIsa.Hints := _decH #[
  "X431120202151C121712111202033102050609021211120203310705060907110705060907700120010024",
  "B57122010234BJDK41C3010234BTCJD03000234BTCX5412301023XE24BTC0300021XE201000A02041G2305",
  "020814202152021F2081M230102210C2301022107I656D66656D6D6YWWaWYWWXWWngW9000XaWYeWaWWoWXW",
  "Wm20YWWWWWmWWW00d/nt/Zltt/uxzz/+/R0001342800"]
@[expose] def ext_treeDemo_0 : List (SigEntry × Nat) := []

@[expose] def hint_treeDemo_1 : armIsa.Hints := _decH #[
  "X0311202021512172A1C03220506090212111A0A033107050602071107050602077001A0010024B5712201",
  "0244BHDI4KA1C4010234BPCHD03000234BPCV41A301023X8A4BPC0300021X8A01000802041E23050208132",
  "02142021D208142061520615X066656D6D6XWWYWXWWWWYgW9000oWXaWYWWeWWWm20XWWWWWYWW00Z/ux/ntx",
  "x/ylx/+/R00014428600"]
@[expose] def ext_treeDemo_1 : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_e2eAddNat_0, hint_e2eFactAcc_0, hint_recDemo_0,
    hint_treeDemo_0, hint_treeDemo_1]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def e2eAddNatHints : List armIsa.Hints := [hint_e2eAddNat_0]
@[expose] def e2eFactAccHints : List armIsa.Hints := [hint_e2eFactAcc_0]
@[expose] def recDemoHintsOf (_ : Fn) : armIsa.Hints := hint_recDemo_0
@[expose] def treeDemoHintsOf (f : Fn) : armIsa.Hints :=
  if f.name == "l_LeanQbe_T_LeanLCNF_TreeDemo_treeSum" then hint_treeDemo_0 else hint_treeDemo_1

end LeanQbe.T.Arm64.LcnfDemoOracle
