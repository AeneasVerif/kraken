module

public import LeanQbe.T.BinaryLayoutArch
public import LeanQbe.T.Arm64.TargLemmas
public import Kraken.AArch64.WP.Host

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

/-- Per-ISA `BinaryHostKit` adapter for Kraken AArch64. -/
@[reducible, expose] def armBinaryHostKit :
    LeanQbe.T.BinaryHostKit armTarget _root_.Instr _root_.ConstExpr rfl where
  mkHost := _root_.Host.ofLayout
  prog_mkHost _ _ _ := rfl
  labelsUnique_mkHost _ _ _ h := h

/-- Construct an AArch64 `Layout` from a binary start VMA and size table. -/
abbrev armBinaryLayout :=
  LeanQbe.T.archBinaryLayout _root_.Instr _root_.ConstExpr

/-- Construct a concrete AArch64 `Host` from a verified program and binary size table. -/
abbrev armHostOfBinary :=
  LeanQbe.T.archHostOfBinary armBinaryHostKit

theorem armHostOfBinary_prog (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) (prog : _root_.Program)
    (hsmall : LeanQbe.T.tableProgSmall sizes prog = true) :
    @_root_.Host.prog (armHostOfBinary start sizes hpos prog hsmall) = prog :=
  rfl

theorem armHostOfBinary_labelsUnique (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) {prog : _root_.Program}
    (hsmall : LeanQbe.T.tableProgSmall sizes prog = true)
    (hnodup : labelsNodupBy LeanQbe.T.dirLabel? prog = true) :
    @_root_.Host.LabelsUnique (armHostOfBinary start sizes hpos prog hsmall) :=
  LeanQbe.T.archHostOfBinary_labelsUnique armBinaryHostKit start sizes hpos hsmall hnodup

/-- Wrap a binary-derived size table as a `TargetLayout armTarget`. -/
abbrev armBinaryTargetLayout :=
  LeanQbe.T.archBinaryTargetLayout armBinaryHostKit

end LeanQbe.T.Arm64

end
