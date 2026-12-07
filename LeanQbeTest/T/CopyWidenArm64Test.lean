module

import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Driver
import LeanQbeTest.T.CopyWidenTest
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.CopyWidenTest

/-!
# AArch64 Codegen Tests for `LeanQbe.T.CopyWiden`

Verifies end-to-end Arm64 lowering (`compileFnFlat armTarget.toIsa armLegalTarget`) on 1-stream
(`u32`), 2-stream (`u64`), and 4-stream `(u32 + 3×u64)` multi-IV copy loops, confirming that
paired `i64` loads/stores fuse cleanly into AArch64 `LDP`/`STP` pairs inside the widened loop body.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CopyWidenArm64Test

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.CopyWidenTest

private def isLdpDir : Directive → Bool
  | .instr ⟨_, .LDP _ _ _⟩ => true
  | _ => false

private def isStpDir : Directive → Bool
  | .instr ⟨_, .STP _ _ _⟩ => true
  | _ => false

private def countLdpStp (fn : Fn) (cfg : OptConfig := {}) : Nat × Nat :=
  match Driver.compileFnFlatWith cfg armTarget.toIsa armLegalTarget fn with
  | .ok ds => ((ds.filter isLdpDir).length, (ds.filter isStpDir).length)
  | .error _ => (0, 0)

private def compilesOk (fn : Fn) (cfg : OptConfig := {}) : Bool :=
  match Driver.compileFnFlatWith cfg armTarget.toIsa armLegalTarget fn with
  | .ok _ => true
  | .error _ => false

private def fn1 : Fn := ⟨"copy1_u32", _, _, copy1U32⟩
private def fn2 : Fn := ⟨"copy2_u64", _, _, copy2U64Abi⟩
private def fn4 : Fn := ⟨"copy4_arisca", _, _, copy4AriscaAbi⟩

#guard compilesOk fn1
#guard compilesOk fn2
#guard compilesOk fn4

-- Widened 2-stream & 4-stream u64 copies produce more LDP/STP pairs than scalar baseline
#guard (countLdpStp fn2).1 > (countLdpStp fn2 { copyWiden := false }).1
#guard (countLdpStp fn2).2 > (countLdpStp fn2 { copyWiden := false }).2
#guard (countLdpStp fn4).1 ≥ (countLdpStp fn4 { copyWiden := false }).1 + 3
#guard (countLdpStp fn4).2 ≥ (countLdpStp fn4 { copyWiden := false }).2 + 3

end LeanQbeTest.T.CopyWidenArm64Test
