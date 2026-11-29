module

public import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Concrete Initial Memory Fixtures (`Common.MemFixtures`)

Parameterized single-word `bytes64 [v]` initial memory byte vectors and separation-logic framing
lemmas shared by linking, chunked-certificate, inline-certificate, and scalar-target execution
tests.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.MemFixtures

open Std.ExtHashMap LeanQbe.T

/-- Concrete single-64-bit-cell initial memory image at address `0x1000#64`. -/
@[expose] def initMemBytesOf (v : BitVec 64) : List UInt8 :=
  bytes64 [v]

/-- Length bound required by `TargetInit.run_ret1_sep` / `LinkedCert.eventually_ret1_sep_i64`. -/
theorem initMemBytesOf_len (v : BitVec 64) : (initMemBytesOf v).length ≤ 8192 := by
  simp [initMemBytesOf, bytes64_length]

/-- Separation-logic cell witness for `initMemBytesOf v` placed at `0x1000#64`. -/
theorem initMemBytesOf_cell (v : BitVec 64) :
    (cell64 0x1000#64 v ⋆ emp) ((initMemBytesOf v).At 0x1000#64) := by
  have h := array64_bytes 0x1000#64 [v] (by simp)
  simpa [initMemBytesOf, array64, array] using h

end LeanQbeTest.T.Common.MemFixtures
