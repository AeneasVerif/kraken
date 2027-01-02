module

public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.Arm64.IselPair
public import LeanQbe.T.Arm64.BlockLayout
public import LeanQbe.T.Arm64.Frame
public import LeanQbe.T.Legal

/-!
# AAPCS64 Arm64 Pure `Isa` & `LegalTarget`

Provides `armIsa : Isa` and `armLegalTarget : LegalTarget` with zero `*Lemmas*` imports so
executables (`leanqbe-arm64`) and pure compilation consumers do not link verification proof objects.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-- True iff `armLoad`/`armStore` encodes `[base + disp]` as one scaled unsigned (`LDR`/`STR`)
or unscaled signed (`LDUR`/`STUR`, `-256..255`) offset without `.X16` fallback. -/
def armSupportsAddrDisp (t : Ty) (d : BitVec 64) : Bool :=
  match armMemScale t with
  | some sc =>
    let disp := Int64.ofBitVec d
    armFitsScaledOff sc disp || armFitsUnscaledOff disp
  | none => false

/-- True iff `armLoad`/`armStore` encodes `[base + idx*scale + disp]` using `armSetupAddrIns`
and scratch `.X16` only. -/
def armSupportsAddrIdx (t : Ty) (sc : AddrScale) (d : BitVec 64) : Bool :=
  match armMemScale t with
  | some scale => armAddrIdxValid scale sc (Int64.ofBitVec d)
  | none => false

/-- Untrusted `cmpMem` load-fusion predicate: narrow `8`/`16`-bit loads only (`ldrsb`/`ldrsh`/
`ldrb`/`ldrh` + `cmp` saves the `sxtb`/`uxtb`); wider loads and SP spill slots gain nothing on
AArch64 (`cmp` has no memory operand), so they keep the plain load path. -/
def armSupportsCmpMem : Ty → Bool
  | .bits n => [8, 16].contains n
  | _ => false

/-- Pure AAPCS64 Arm64 scalar `Isa` (`VecIsa.empty`, zero `*Lemmas*` imports). -/
@[reducible] def armIsa : Isa where
  Reg := Reg
  VReg := Empty
  Cond := ArmCond
  Directive := Directive
  gpr := armGpr
  vec := VecIsa.empty Reg ArmCond Directive
  frame := armFrame
  supportsAddrDisp := armSupportsAddrDisp
  supportsAddrIdx := armSupportsAddrIdx
  supportsTestFuse := true
  supportsAddrZextIdx := armSupportsAddrIdx
  supportsCmpMem := armSupportsCmpMem
  supportsCmpMemZextIdx := armSupportsCmpMem
  postPair? := some (fun ds => pairDirs (armLayoutDirs ds))

/-- AArch64 scalar legalization capability record (`LegalTarget.aarch64`, no vectors/floats). -/
def armLegalTarget : LegalTarget := LegalTarget.aarch64

theorem armLegalTarget_valid : armLegalTarget.valid = true := by
  decide

end LeanQbe.T.Arm64
