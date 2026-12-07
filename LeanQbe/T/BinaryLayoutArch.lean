module

public import LeanQbe.T.BinaryLayout
public import LeanQbe.T.MainLemmas

/-!
# Arch-Parametric Binary Layout Host & `TargetLayout` Core (`BinaryLayoutArch`)

Arch-free (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64` imports) shared builders for
per-ISA `BinaryLayout` modules (`{Amd64,Arm64}/BinaryLayout.lean`):

- `BinaryHostKit`: thin per-ISA adapter supplying `Host.ofLayout`, its `prog` projection, and
  `Target.LabelsUnique` lifting.
- `archBinaryLayout`, `archHostOfBinary`, `archHostOfBinary_prog`,
  `archHostOfBinary_labelsUnique`, `archBinaryTargetLayout`: single canonical definitions and
  theorems instantiated as `@[expose]` abbreviations/wrappers by each ISA.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Per-ISA `Host.ofLayout` adapter tying a `Target` to a `Kraken.LayoutSpec`. -/
structure BinaryHostKit (T : Target) (Instr Const : Type)
    (hProg : List T.Directive = List (Kraken.Directive Instr Const)) where
  mkHost :
    (prog : List (Kraken.Directive Instr Const)) →
    (layout : Kraken.LayoutSpec Instr Const) →
    ((layout.apply prog).sizeBefore prog.length < 2 ^ 64) →
    T.mach.Host
  prog_mkHost : ∀ prog layout hsmall,
    T.mach.prog (mkHost prog layout hsmall) = hProg ▸ prog
  labelsUnique_mkHost : ∀ prog layout hsmall,
    (∀ (i j : Nat) (l : String),
      prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j) →
    T.LabelsUnique (mkHost prog layout hsmall)

theorem dirCast_roundtrip {α β : Type} (h : α = β) (x : α) :
    (h ▸ (h ▸ x : β) : α) = x := by
  cases h; rfl

/-- Construct a `Kraken.LayoutSpec` from a binary start VMA and size table. -/
@[instance_reducible, expose] def archBinaryLayout (Instr Const : Type) (start : Int64)
    (sizes : Array Nat) (hpos : sizes.all (· > 0) = true) : Kraken.LayoutSpec Instr Const :=
  tableLayout Instr Const start sizes hpos

/-- Construct a concrete `T.mach.Host` from a verified program and binary size table. -/
@[reducible, expose] def archHostOfBinary {T : Target} {Instr Const : Type}
    {hProg : List T.Directive = List (Kraken.Directive Instr Const)}
    (kit : BinaryHostKit T Instr Const hProg) (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) (prog : List (Kraken.Directive Instr Const))
    (hsmall : tableProgSmall sizes prog = true) : T.mach.Host :=
  kit.mkHost prog (archBinaryLayout Instr Const start sizes hpos)
    (tableLayout_small start sizes hpos prog hsmall)

theorem archHostOfBinary_prog {T : Target} {Instr Const : Type}
    {hProg : List T.Directive = List (Kraken.Directive Instr Const)}
    (kit : BinaryHostKit T Instr Const hProg) (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) (prog : List (Kraken.Directive Instr Const))
    (hsmall : tableProgSmall sizes prog = true) :
    T.mach.prog (archHostOfBinary kit start sizes hpos prog hsmall) = hProg ▸ prog :=
  kit.prog_mkHost prog (archBinaryLayout Instr Const start sizes hpos)
    (tableLayout_small start sizes hpos prog hsmall)

theorem archHostOfBinary_labelsUnique {T : Target} {Instr Const : Type}
    {hProg : List T.Directive = List (Kraken.Directive Instr Const)}
    (kit : BinaryHostKit T Instr Const hProg) (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) {prog : List (Kraken.Directive Instr Const)}
    (hsmall : tableProgSmall sizes prog = true)
    (hnodup : labelsNodupBy dirLabel? prog = true) :
    T.LabelsUnique (archHostOfBinary kit start sizes hpos prog hsmall) :=
  kit.labelsUnique_mkHost prog (archBinaryLayout Instr Const start sizes hpos)
    (tableLayout_small start sizes hpos prog hsmall)
    (eq_of_filterMap_dirLabel?_nodup prog (labelsNodupBy_nodup dirLabel? hnodup))

/-- Wrap a binary-derived size table as a `TargetLayout T`. -/
@[expose] def archBinaryTargetLayout {T : Target} {Instr Const : Type}
    {hProg : List T.Directive = List (Kraken.Directive Instr Const)}
    (kit : BinaryHostKit T Instr Const hProg) (start : Int64) (sizes : Array Nat)
    (hpos : sizes.all (· > 0) = true) : TargetLayout T where
  progSmall p := tableProgSmall sizes (hProg ▸ p)
  layoutOf p h := archHostOfBinary kit start sizes hpos (hProg ▸ p) h
  prog_layoutOf p h :=
    (archHostOfBinary_prog kit start sizes hpos (hProg ▸ p) h).trans (dirCast_roundtrip hProg p)
  labelsNodup p := labelsNodupBy dirLabel? (hProg ▸ p)
  labelsUnique_layoutOf {_} h hnd := archHostOfBinary_labelsUnique kit start sizes hpos h hnd

end LeanQbe.T

end
