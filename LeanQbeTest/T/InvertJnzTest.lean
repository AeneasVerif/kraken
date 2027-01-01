module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds

/-!
# InvertJnz Regression and Fallthrough Layout Tests on x64

Validates execution-weight cold branch inversion & hot fallthrough layout in
`Rega.lean` (`jnzSetup` / `fuseJnzChoice`) and `Spill.lean` (`invertJnz` hint gathering)
on the x64 target:
1. `hotLoopFn`: loop back-edge in `then` arm (`mT > mE`) sets `invertJnz = true`.
2. Lowering inverts the flag condition from `.eq` (`je`) to `.ne` (`jne`), targeting
   the cold exit block while the hot loop body falls through straight-line.
3. `coldThenFn`: exit in `then` arm and loop back-edge in `else` arm (`mT < mE`) leaves
   `invertJnz = false`. Lowering preserves non-inverted `.eq` (`je`) targeting the cold
   exit while the hot loop body falls through straight-line.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.InvertJnzTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.X64DirPreds

/-! ## Helpers -/

meta def isJneDir : Directive → Bool
  | .instr (.regular _ _ (.jcc .ne _)) => true
  | _ => false

meta def isJeDir : Directive → Bool
  | .instr (.regular _ _ (.jcc .e _)) => true
  | _ => false

/-! ## Test Programs -/

/-- Loop where then-arm continues the loop and else-arm exits. -/
def hotLoopFn : Fn := RegaTestKit.hotLoopFn

/-- Loop where then-arm exits and else-arm continues the loop. -/
def coldThenFn : Fn := RegaTestKit.coldThenFn

/-! ## Guard Checks -/

/- Hot loop lowers and compiles cleanly through verified `Rega.lowerFn`. -/
#guard x64Chk [hotLoopFn]

/- Cold-then loop lowers and compiles cleanly through verified `Rega.lowerFn`. -/
#guard x64Chk [coldThenFn]

/- `hotLoopFn` has `invertJnz = true` for its branch IP. -/
#guard match (x64HintsOf [hotLoopFn]).head? with
  | some h => (h.invertJnz.find? 1 == some true) || (h.invertJnz.find? 12 == some true)
  | none => false

/- `coldThenFn` has `invertJnz = false` (none) for its branch IP. -/
#guard match (x64HintsOf [coldThenFn]).head? with
  | some h => (h.invertJnz.find? 1 == none) && (h.invertJnz.find? 12 == none)
  | none => false

/- Inverted `hotLoopFn` emits `jne` to exit, allowing hot loop body to fall through. -/
#guard (x64Code [hotLoopFn]).any isJneDir

/- Non-inverted `coldThenFn` emits `je` to exit, allowing hot loop body to fall through. -/
#guard (x64Code [coldThenFn]).any isJeDir

/-! ## Axiom Audit -/

theorem invertJnz_empty_rfl (ip : Nat) :
    (Trie.empty : Trie Bool).getD ip false = false := by
  rfl

#assert_std3 invertJnz_empty_rfl

end LeanQbeTest.T.InvertJnzTest
