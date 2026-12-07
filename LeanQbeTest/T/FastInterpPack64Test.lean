/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FastInterp.Pack64.LratArisca
import LeanQbeTest.T.FastInterp.Pack64.Bv
import LeanQbeTest.T.FastInterp.Pack64.BigNum
import LeanQbeTest.T.FastInterp.Pack64.Kissat
import LeanQbeTest.T.FastInterp.Pack64.CfgAndOps
import LeanQbeTest.T.FastInterp.Pack64.PoolAndJumps
import LeanQbeTest.T.FastInterp.Pack64.AttestBridge
import LeanQbeTest.T.FastInterp.Pack64.Axioms

/-!
# FastInterp Pack64 Bytecode VM Test & Axiom Audit (`FastInterpPack64Test`)

Thin aggregator over the parallel-compiling `LeanQbeTest.T.FastInterp.Pack64.*` shards:
1. `Pack64.LratArisca`: `#guard` `checkPacked` + parity for `lratBytesModule` and `ariscaFiMod`.
2. `Pack64.Bv`: live `#guard` `checkPacked` + parity for `519`-fn `bvFiModOf`.
3. `Pack64.BigNum`: `81`-fn `bignumFiOptMod` parity + `bn_pack64_sound`.
4. `Pack64.Kissat`: `419`-fn `kissatFiOptDualMod` checks (`php_4_3 -> 20`, `r3sat_75_320_sat -> 10`)
   and `ks_pack64_sound`.
5. `Pack64.CfgAndOps`: negative CFG-safety, dirty-frame gate, and promoted opcodes `114..126`.
6. `Pack64.PoolAndJumps`: fused `.jvgt`/`.jsgt8` and `> 256`-entry `UInt16` constant-pool proofs.
7. `Pack64.Axioms`: single-line `#print axioms` audit (`<= std3`) across all `Pack64*` & `Entry`
   exports.
-/
