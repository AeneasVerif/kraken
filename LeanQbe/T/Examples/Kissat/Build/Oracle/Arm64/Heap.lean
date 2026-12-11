module

public import LeanQbe.T.Main
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Heap
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X20)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_bubble_up : armIsa.Hints := _decH #[
  "N3001021314152606170809270A2B0A16063C0C022D025A3000000044D48151B317441107D48151B3UBF57",
  "017741101X16dWcyidWccXcr10XWWWWWWWWWW00mXXWWmmqWW80ZWYiaZeYYWYW00X//+/zz/+++d//F000000", "0"]
@[expose] def ext_kissat_bubble_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bubble_down : armIsa.Hints := _decH #[
  "X6300102141E1F2316030209270A2G0D0H025C170702250D0I1B0B0I2C090H0705385J030D0H0240000000",
  "44DE8151B41J441108DE8151B4FF70K6UG43DHJ84482AX5JDE8151B4FF70K6X23UG3H75A93204U65686T6y",
  "WXxWZWmibWccWsr10eaWWWWWWWW00YWWeWaYXWYWmqWW80iWWvWXWWaXWYYWYW00d//v//iltxz/v++d//F000",
  "0000"]
@[expose] def ext_kissat_bubble_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_push_heap : armIsa.Hints := _decH #[
  "X1211C081D13260A16080C0630080305141606070809270A2B0A16063C0C022D025A40000000300000044T",
  "56151S317441107T56151S3XCBV4Q017741102J6X16dWcyidWccWgWkWnr20XWWWWWWWWWWWWWW00mXXWWmmq",
  "WaWYaW80ZWYiaZeYYWWWcWWW00///+/zz/+++d/t/xt/F0000000"]
@[expose] def ext_kissat_push_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_pop_heap : armIsa.Hints := _decH #[
  "H2K110L0916130M012C0M0I2A0C0I2M020M4001M00100000000276KFM47JCE3C6G107A00126KFM0220001D",
  "6XmWiZXe50YaXWWW00XYWmWYG0mWaXWW00Zz/zx+//uV000020100"]
@[expose] def ext_kissat_pop_heap : List (SigEntry × Nat) :=
  Oracle.Heap.sigs_kissat_pop_heap.zip [0]

@[expose] def hints : List armIsa.Hints := [hint_kissat_bubble_up, hint_kissat_bubble_down,
    hint_kissat_push_heap, hint_kissat_pop_heap]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap
