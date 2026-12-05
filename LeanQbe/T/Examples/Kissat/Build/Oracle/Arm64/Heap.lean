module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.eq), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_bubble_up : armIsa.Hints := _decH #[
  "O201102131415260617020821092A09170731010B022B0C593000000044D46050B316441107D46050B3UAF",
  "54D16741101X16kWjuudWccXcr20YWWWWWWWWWW00XWYYWWmmqWW80cWaueZeYYWYW00Z//z/xx/+++d//F000",
  "0000"]
@[expose] def ext_kissat_bubble_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bubble_down : armIsa.Hints := _decH #[
  "X53B000C111E1F2G140G0C0H2D092I070D0C66060C2A03082707082J0H0D060732550G070D0C4000000044",
  "DE8050B115441108DE8050B1FF7BK4UI4G7D584482AX55DE8050B1FF7BK4X2GUI3D67A93203U6D6U6yWXxW",
  "ZWucZWccWsr10eYWWWWWWWW00YWWeWaXWmYWmqWW80iWWvWXWeYXWYYWYW00d//v//iltz+/v++d//F0000000"]
@[expose] def ext_kissat_bubble_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_push_heap : armIsa.Hints := _decH #[
  "X2201102131726091602010631020B0514160607020821092A09170731010302230C594000000030000004",
  "4T56050SB16441107T56050SBXCAV44D16741102J6X16kWjuudWccWgWkWnr20YWWWWWWWWWWWWWW00XWYYWW",
  "mmqWaWYaW80cWaueZeYYWWWcWWW00X///z/xx/+++d/t/xt/F0000000"]
@[expose] def ext_kissat_push_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_pop_heap : armIsa.Hints :=
  let h := _decH #[
  "XL2K100L0H161701012I0008290I082B02060J1G1A050A0C0H2D092E010D0C60000C2407082101082F0H0D",
  "000132530A010D0C4D0C0D6001D0010276KFMJI4DE7C6G107600126KFM02200666KFMX0JPIJIV6136I110A",
  "6KFMX0JPIJIV6X2GTBX55XFE4A1D3AI482CXM36KFMX0JPIJIV6X2GTBX55XJAXFE3D01CX5323D230042210Z",
  "822204D6XF6D6U6XuWZsWcXmicWiiWqXmWiZXe50maWWWWWWWWYaXWWW00aWWmWeYXWaXXeWeXYWmWYG0uWXoW",
  "YWmaYWaaWWWWWaXWW00+///p/+u/lxz/pzyl/Xrx+//uV0001000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_pop_heap }
@[expose] def ext_kissat_pop_heap : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_bubble_up, hint_kissat_bubble_down,
    hint_kissat_push_heap, hint_kissat_pop_heap]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap
