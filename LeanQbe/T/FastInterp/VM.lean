/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VMStep

/-!
# Concrete Fuel-Free Proof-Carrying VM (`LeanQbe.T.FastInterp.VM`)

Re-exports `VMTypes` and `VMStep` and provides the fuel-free `runSafe` entry point.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

namespace VM

public theorem mem_lt_2p40_of_size_u64 {mem : ByteArray} (hsz : mem.size < USize.size)
    (hlt : mem.size.toUInt64 < (0x10000000000 : UInt64)) : mem.size < 2 ^ 40 := by
  have hlt64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
  rw [UInt64.lt_iff_toNat_lt] at hlt
  have h1 : mem.size.toUInt64.toNat = mem.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  have h2 : (0x10000000000 : UInt64).toNat = 2 ^ 40 := by decide
  omega

/-- Fuel-free proof-carrying VM entry wrapper (`_lo : Unit` erased). -/
@[expose, inline] public def runSafe (P : Prog) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  runSafeSlow P pc hi mem stk retCount h

/-- `runSafe` is definitionally equal to `runSafeSlow`. -/
public theorem runSafe_eq_slow (P : Prog) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafe P pc lo hi mem stk retCount h =
    runSafeSlow P pc hi mem stk retCount h :=
  rfl

end VM

end LeanQbe.T.FastInterp
