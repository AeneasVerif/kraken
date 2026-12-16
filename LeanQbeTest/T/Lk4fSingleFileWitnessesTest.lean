/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SingleFile Concrete `LKSF` & `LKMV` Non-Vacuity Witness Verification Suite

Strictly architecture-free (`checkEnvNoArm` + `checkEnvNoX64`, `0` `public import`, `<= std3`,
`0` `sorry`, `0` `maxHeartbeats`) fast verification test for
`SingleFile.ConcreteWitnesses`:
1. Verifies zero X64 / Arm64 imports.
2. Verifies byte-for-byte parity `sfWitness1Bytes == sfStreamValid7`, exact pure-Lean `LKSF` &
   `LKMV` wire decoding, domain guards (`lkSfArenaDom`, `LkSfArenaModeVDom`), and negative
   fail-closed wire decoder rejections (bad magic, truncation, trailing garbage, wrong length,
   zero pins).
3. Executes BOTH concrete witnesses (`sfWitness1Bytes` plain mode AND
   `(sfWitness2FileBytes, sfWitness2MvBytes)` live Mode-V JIT mode!) directly on the **REAL**
   `lkSfFullMod` `lk_sf_check_arena_native` kernel via `FastInterp.RB64`, verifying `rc == 0`
   (plain: `hits == 0`; Mode-V: **`hits >= 1`**!).
4. Audits `<= std3` axioms via BOTH `checkAllowedAxioms` and `#assert_std3` across ALL exported
   theorems in `SingleFile.ConcreteWitnessesCodec` and `SingleFile.ConcreteWitnesses`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileWitnessesTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbeTest.T.Lk4fSingleFileCommon

/-! ## 1. Architecture-Isolation Guards (`0` X64, `0` Arm64) -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileWitnessesTest"
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileWitnessesTest"

/-! ## 2. Exact Wire-Format Parity, Domain Guards & Negative Fail-Closed Checks -/

#guard sfWitness1Bytes == sfStreamValid7
#guard decodeLksfStream sfWitness1Bytes == some sfWitness1Decls
#guard sfDeclsOf sfWitness1Ins == sfWitness1Decls
#guard lkSfArenaDom (lkSfArenaAbi lkSfDefaultSlabLen) lkSfDefaultSlabLen
  (fun _ => true) sfWitness1Ins == true

#guard decodeLksfStream sfWitness2FileBytes == some sfWitness2Decls
#guard sfDeclsOf sfWitness2Ins == sfWitness2Decls
#guard decodeLkmvBlob sfWitness2MvBytes == some sfWitness2MvSpec
#guard decodeU64LE sfWitness2MvBytes == sfWitness2MvBytes.length
#guard LkSfArenaModeVDom lkSfDefaultSlabLen sfWitness2MvBytes
  (fun _ => true) sfWitness2Ins == true

-- Negative fail-closed wire-decoder checks
#guard decodeLksfStream [] == none
#guard decodeLksfStream (sfWitness1Bytes.drop 1) == none
#guard decodeLksfStream (sfWitness1Bytes ++ [0]) == none
#guard decodeLksfStream ([0, 0, 0, 0] ++ sfWitness1Bytes.drop 4) == none
#guard decodeLkmvBlob [] == none
#guard decodeLkmvBlob (sfWitness2MvBytes ++ [0]) == none
#guard decodeLkmvBlob (encodeU64LE 32 ++ [0, 0, 0, 0] ++ List.replicate 20 0) == none
#guard decodeLkmvBlob (encodeU64LE 32 ++ [0x4C, 0x4B, 0x4D, 0x56] ++ List.replicate 20 0) == none

/-! ## 3. Live `FastInterp.RB64` Execution on REAL `lkSfFullMod` (Plain + Live Mode-V!) -/

private def mkTestArenaMem (slabBase : BitVec 64) (slabLen : Nat) (inBase : BitVec 64)
    (inBytes : List UInt8) (mvBase : BitVec 64) (trustedMv? : Option (List UInt8))
    (hitsBase : BitVec 64) : Mem 64 :=
  let m0 := (List.replicate slabLen (0 : UInt8)).At slabBase
  let m1 := m0.union (inBytes.At inBase)
  let m2 := match trustedMv? with
    | some mvBs => m1.union (mvBs.At mvBase)
    | none => m1
  m2.union ((encodeU64LE 0xDEADBEEF).At hitsBase)

private def readU64TestMem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  decodeU64LE bs

#eval show IO Unit from do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lkSfFullMod
      0x1000_0000 0x2000_0000 true true true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile lkSfFullMod failed: {repr e}")
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 262144
  let inAddr : Nat := 0x80000
  let mvAddr : Nat := 0xC0000
  let hitsAddr : Nat := 0x4000
  -- Witness 1 (Plain mode, `trusted_mv_ptr = 0`, `rc == 0`, `hits == 0`)
  let m1 := mkTestArenaMem (BitVec.ofNat 64 slabAddr) slabLen (BitVec.ofNat 64 inAddr)
    sfWitness1Bytes (BitVec.ofNat 64 mvAddr) none (BitVec.ofNat 64 hitsAddr)
  let args1 : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat sfWitness1Bytes.length, 0, UInt64.ofNat hitsAddr ]
  match FastInterp.AVM.run prog 64000000
      (FastInterp.AVM.init prog "lk_sf_check_arena_native" args1 m1) with
  | .done [rc] memF =>
    let hits := readU64TestMem memF (BitVec.ofNat 64 hitsAddr)
    if rc.toNat != 0 || hits != 0 then
      throw (IO.userError s!"Witness 1 unexpected result: rc={rc.toNat} hits={hits}")
  | .done vs _ => throw (IO.userError s!"Witness 1 unexpected return arity: {vs.length}")
  | _ => throw (IO.userError "Witness 1 execution did not return normally")
  -- Witness 2 (Live Mode-V JIT mode, `trusted_mv_ptr = mvAddr`, `rc == 0`, `hits >= 1`)
  let m2 := mkTestArenaMem (BitVec.ofNat 64 slabAddr) slabLen
    (BitVec.ofNat 64 inAddr) sfWitness2FileBytes (BitVec.ofNat 64 mvAddr)
    (some sfWitness2MvBytes) (BitVec.ofNat 64 hitsAddr)
  let args2 : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat sfWitness2FileBytes.length, UInt64.ofNat mvAddr, UInt64.ofNat hitsAddr ]
  match FastInterp.AVM.run prog 64000000
      (FastInterp.AVM.init prog "lk_sf_check_arena_native" args2 m2) with
  | .done [rc] memF =>
    let hits := readU64TestMem memF (BitVec.ofNat 64 hitsAddr)
    if rc.toNat != 0 || hits < 1 then
      throw (IO.userError s!"Witness 2 Mode-V unexpected result: rc={rc.toNat} hits={hits}")
  | .done vs _ => throw (IO.userError s!"Witness 2 unexpected return arity: {vs.length}")
  | _ => throw (IO.userError "Witness 2 Mode-V execution did not return normally")

/-! ## 4. Formal `<= std3` Bundle & Axiom Audit (`#assert_std3` + `checkAllowedAxioms`) -/

private theorem lkSfWitnessesTest_std3_bundle : True := by
  let _ := @sfWitness1_dom_true
  let _ := @sfWitness1_dom_true_default
  let _ := @sfWitness1_decode_ok
  let _ := @sfWitness1_seqB8
  let _ := @sfWitness1_seqStd3
  let _ := @sfWitness2_modeVDom_true
  let _ := @sfWitness2_modeVDom_true_default
  let _ := @sfWitness2_decode_ok
  let _ := @sfWitness2_mv_decode_ok
  let _ := @sfWitness2_seqB8
  let _ := @sfWitness2_seqStd3
  let _ := @sfWitness2_faithful_copyXor_coupled
  let _ := @lkSf_roSpec_nonvacuity_at
  let _ := @lkSf_roSpec_plain_witness1_corollaries.{0}
  let _ := @lkSf_roSpec_modeV_witness2_corollaries.{0}
  let _ := @lkSf_roSpec_dual_witnesses_corollaries
  trivial

#assert_std3 lkSfWitnessesTest_std3_bundle

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``sfWitness1_dom_true
  , ``sfWitness1_dom_true_default
  , ``sfWitness1_decode_ok
  , ``sfWitness1_seqB8
  , ``sfWitness1_seqStd3
  , ``sfWitness2_modeVDom_true
  , ``sfWitness2_modeVDom_true_default
  , ``sfWitness2_decode_ok
  , ``sfWitness2_mv_decode_ok
  , ``sfWitness2_seqB8
  , ``sfWitness2_seqStd3
  , ``sfWitness2_faithful_copyXor_coupled
  , ``lkSf_roSpec_nonvacuity_at
  , ``lkSf_roSpec_plain_witness1_corollaries
  , ``lkSf_roSpec_modeV_witness2_corollaries
  , ``lkSf_roSpec_dual_witnesses_corollaries ]

end LeanQbeTest.T.Lk4fSingleFileWitnessesTest
