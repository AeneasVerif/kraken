module

public import KrakenASL.Encode

open Kraken.AArch64

/-!
# `memShiftS` and `narrowShiftS` without catch-all arms

`memShiftS` and `narrowShiftS` (`Encode.lean`) name every case, so that a new `MemWidth` or
`MemExtendAmount` breaks the build there instead of falling silently into "no encoding". They had
catch-all arms before; this file keeps those definitions and checks, case by case, that the
meaning did not change.
-/

public section

namespace KrakenASL.Proofs

/-- `memShiftS` as it was, with catch-all arms. -/
def memShiftSWild : MemWidth → MemExtendAmount → Option (BitVec 1)
  | _, .E0 => some 0
  | .W16, .E1 | .W32, .E2 | .W64, .E3 => some 1
  | _, _ => none

/-- `narrowShiftS` as it was, with catch-all arms. -/
def narrowShiftSWild (mw : MemWidth) (a : MemExtendAmount) : Option (BitVec 1) :=
  match mw with
  | .W8 => match a with
    | .E0 => some 1
    | _ => none
  | _ => memShiftSWild mw a

theorem memShiftS_eq_wild (mw : MemWidth) (a : MemExtendAmount) :
    memShiftS mw a = memShiftSWild mw a := by
  cases mw <;> cases a <;> rfl

theorem narrowShiftS_eq_wild (mw : MemWidth) (a : MemExtendAmount) :
    narrowShiftS mw a = narrowShiftSWild mw a := by
  cases mw <;> cases a <;> rfl

end KrakenASL.Proofs
