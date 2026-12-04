module

public import LeanQbe.T.BinaryLayoutArch
public import LeanQbe.T.Amd64.TargLemmas
public import Kraken.X64.WP.Host

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

/-- Per-ISA `BinaryHostKit` adapter for Kraken x86-64. -/
@[reducible, expose] def x64BinaryHostKit :
    LeanQbe.T.BinaryHostKit x64Target _root_.Instr _root_.ConstExpr rfl where
  mkHost := _root_.Host.ofLayout
  prog_mkHost _ _ _ := rfl
  labelsUnique_mkHost _ _ _ h := h

/-- Construct an x86-64 `Layout` from a binary start VMA and size table. -/
abbrev x64BinaryLayout :=
  LeanQbe.T.archBinaryLayout _root_.Instr _root_.ConstExpr

/-- Construct a concrete x86-64 `Host` from a verified program and binary size table. -/
abbrev x64HostOfBinary :=
  LeanQbe.T.archHostOfBinary x64BinaryHostKit

theorem x64HostOfBinary_prog (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) (prog : _root_.Program)
    (hsmall : LeanQbe.T.tableProgSmall sizes prog = true) :
    @_root_.Host.prog (x64HostOfBinary start sizes hpos prog hsmall) = prog :=
  rfl

theorem x64HostOfBinary_labelsUnique (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) {prog : _root_.Program}
    (hsmall : LeanQbe.T.tableProgSmall sizes prog = true)
    (hnodup : labelsNodupBy LeanQbe.T.dirLabel? prog = true) :
    @_root_.Host.LabelsUnique (x64HostOfBinary start sizes hpos prog hsmall) :=
  LeanQbe.T.archHostOfBinary_labelsUnique x64BinaryHostKit start sizes hpos hsmall hnodup

/-- Wrap a binary-derived size table as a `TargetLayout x64Target`. -/
abbrev x64BinaryTargetLayout :=
  LeanQbe.T.archBinaryTargetLayout x64BinaryHostKit

end LeanQbe.T.Amd64

end
