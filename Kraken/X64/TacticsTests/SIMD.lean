module

import Kraken.X64.SIMD

-- This should fail with a type mismatch, not with max recursion depth errors
-- during whnf reduction.

/-- warning: declaration uses `sorry` -/
#guard_msgs in
example (a b c : BitVec 64) (h : BitVec.clmul a b = BitVec.clmul b a) :
    BitVec.clmul a c = BitVec.clmul b a := by
  try exact h
  sorry
