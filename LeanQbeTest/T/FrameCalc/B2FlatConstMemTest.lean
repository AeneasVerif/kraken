module

import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `FlatConstMem.v` (`silly1`), memory safety + frame

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/FlatConstMem.lean`. `silly1` loads 4 bytes at `a + 16`,
stores them (unaligned) at `a + 14`, and loads `a + 16` again: the store overlaps the bytes of both
loads. One 32-byte buffer `bytes a bs`; framecalc carves the 4-byte subranges and repacks after the
store. Spec: Bedrock2's (`True`) strengthened by the frame: the buffer keeps its length.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2FlatConstMemTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! flatconstmem "
u64 silly1(u8 *a) {
  u64 b = (u64)*(u32 *)(a + 16ULL);
  *(u32 *)(a + 14ULL) = (u32)b;
  u64 c = (u64)*(u32 *)(a + 16ULL);
  return c;
}
"

fc_budget 1300 in
theorem silly1_safe (Γ : Env) (X : XPost) (a : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = 32)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ silly1_body (a, ()) m
      (fun _ m' => ∃ bs' : List UInt8, bs'.length = bs.length ∧ (bytes a bs' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``silly1_safe

end FCB2FlatConstMemTest
