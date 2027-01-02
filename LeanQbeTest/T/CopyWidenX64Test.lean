module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Driver
import LeanQbeTest.T.CopyWidenTest
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.CopyWidenTest

/-!
# x86-64 Codegen Tests for `LeanQbe.T.CopyWiden`

Verifies end-to-end x64 lowering (`compileFnFlat x64Isa x64LegalTarget`) on 1-stream
(`u32`), 2-stream (`u64`), and 4-stream `(u32 + 3×u64)` multi-IV copy loops, confirming that
VEX `vmovups` 16-byte vector loads/stores are emitted for every `u64` copy stream.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CopyWidenX64Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.CopyWidenTest

private def isVmovupsDir : Directive → Bool
  | .instr (.avx _ _ (.vmovups _ _)) => true
  | _ => false

private def countVmovups (fn : Fn) (cfg : OptConfig := {}) : Nat :=
  match Driver.compileFnFlatWith cfg x64Isa x64LegalTarget fn with
  | .ok ds => (ds.filter isVmovupsDir).length
  | .error _ => 0

private def compilesOk (fn : Fn) (cfg : OptConfig := {}) : Bool :=
  match Driver.compileFnFlatWith cfg x64Isa x64LegalTarget fn with
  | .ok _ => true
  | .error _ => false

private def fn1 : Fn := ⟨"copy1_u32", _, _, copy1U32⟩
private def fn2 : Fn := ⟨"copy2_u64", _, _, copy2U64Abi⟩
private def fn4 : Fn := ⟨"copy4_arisca", _, _, copy4AriscaAbi⟩

#guard compilesOk fn1
#guard compilesOk fn2
#guard compilesOk fn4

-- 2-stream u64 emits ≥ 4 vmovups (2 loads + 2 stores); 4-stream (u32 + 3×u64) emits ≥ 6 vmovups
#guard countVmovups fn2 ≥ 4
#guard countVmovups fn4 ≥ 6
-- With copyWiden disabled, zero vmovups are emitted
#guard countVmovups fn2 { copyWiden := false } == 0
#guard countVmovups fn4 { copyWiden := false } == 0

end LeanQbeTest.T.CopyWidenX64Test
