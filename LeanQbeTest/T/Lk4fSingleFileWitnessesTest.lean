/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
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
   `(sfWitness2FileBytes, sfWitness2MvBytes)` live 8-pin Mode-V JIT mode!) plus two live negative
   Mode-V adversarial streams (`ADV_bad_eq_modeV` and `ADV_forged_cs_modeV`) directly on the
   **REAL** `lkSfFullMod` `lk_sf_check_arena_native` kernel via `FastInterp.RB64`, verifying
   `rc == 0` on both valid witnesses (plain: `hits == 0`; Mode-V: **`hits >= 1`**!) and `rc != 0`
   on both adversarial Mode-V streams!
4. Audits `<= std3` axioms via BOTH `checkAllowedAxioms` and `#assert_std3` across ALL exported
   theorems in `SingleFile.ConcreteWitnessesCodec` and `SingleFile.ConcreteWitnesses`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileWitnessesTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel (encodeMod0)
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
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
#guard sfWitness2MvSpec.pins.length == 8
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
  -- Negative Live Mode-V #A (`ADV_bad_eq_modeV`): pinned 3-index `CallSafe` rejects `sampleInBuf+1`
  let advBadEqBytes : List UInt8 :=
    let names : List SfNameEnc :=
      [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ", .str 0 "Pair"
      , .str 5 "mk", .str 0 "Eq", .str 7 "refl", .str 0 "CallSafe", .str 9 "mk_copyxor"
      , .str 0 "evalWpLqb0", .str 0 "test_bad", .str 0 "a", .str 0 "b", .str 0 "p"
      , .str 0 "i", .str 0 "s", .str 0 "h", .str 0 "u", .str 0 "α" ]
    let levels : List SfLevelEnc := [.zero, .succ 0, .param 19]
    let exprs : List SfExprEnc :=
      sfW2EncExprs (encodeMod0 progCopyXor) sampleInBuf sampleOutBuf ++
      [ .litNat (sampleInBuf + 1), .app 48 59, .app 60 29, .app 61 46, .app 53 62, .app 63 41 ]
    let decls : List SfDeclEnc :=
      [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
      , .inductDecl [] 0 0 [(5, 1, [(6, 6)])], .inductDecl [19] 2 0 [(7, 13, [(8, 19)])]
      , .inductDecl [] 0 0 [(9, 22, [(10, 32)])], .defnDecl 11 [] 36 45 2 1 1
      , .thmDecl 12 [] 64 58 ]
    encLksfStream names levels exprs decls
  let mAdvA := mkTestArenaMem (BitVec.ofNat 64 slabAddr) slabLen
    (BitVec.ofNat 64 inAddr) advBadEqBytes (BitVec.ofNat 64 mvAddr)
    (some sfWitness2MvBytes) (BitVec.ofNat 64 hitsAddr)
  let argsAdvA : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat advBadEqBytes.length, UInt64.ofNat mvAddr, UInt64.ofNat hitsAddr ]
  match FastInterp.AVM.run prog 64000000
      (FastInterp.AVM.init prog "lk_sf_check_arena_native" argsAdvA mAdvA) with
  | .done [rc] _ =>
    if rc.toNat == 0 then
      throw (IO.userError "ADV_bad_eq_modeV unexpectedly accepted (rc == 0)!")
  | .done vs _ => throw (IO.userError s!"ADV_bad_eq_modeV unexpected arity: {vs.length}")
  | _ => throw (IO.userError "ADV_bad_eq_modeV execution did not return normally")
  -- Negative Live Mode-V #B (`ADV_forged_cs_modeV`): forged permissive `CallSafe.intro` +
  -- `sampleInBuf + 1` -> 8-pin `sfWitness2MvBytes` refuses to fire (`hits == 0`) & `rc != 0`!
  let advForgedCsBytes : List UInt8 :=
    let names : List SfNameEnc :=
      [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ", .str 0 "Pair"
      , .str 5 "mk", .str 0 "Eq", .str 7 "refl", .str 0 "CallSafe", .str 9 "intro"
      , .str 0 "evalWpLqb0", .str 0 "test_forged", .str 0 "a", .str 0 "b", .str 0 "p"
      , .str 0 "i", .str 0 "s", .str 0 "h", .str 0 "u", .str 0 "α" ]
    let levels : List SfLevelEnc := [.zero, .succ 0, .param 19]
    let exprs : List SfExprEnc :=
      [ .sort 0, .sort 1, .const 2 [], .forallE 13 2 2, .const 5 [], .forallE 14 2 4
      , .forallE 13 2 5, .bvar 0, .bvar 1, .bvar 2, .forallE 14 8 0, .forallE 13 7 10
      , .sort 2, .forallE 20 12 11, .const 7 [2], .app 14 8, .app 15 7, .app 16 7
      , .forallE 13 7 17, .forallE 20 12 18, .forallE 17 2 0, .forallE 16 2 20
      , .forallE 15 2 21, .const 9 [], .app 23 9, .app 24 8, .app 25 7, .forallE 17 2 26
      , .forallE 16 2 27, .forallE 15 2 28, .forallE 18 26 4, .forallE 17 2 30
      , .forallE 16 2 31, .forallE 15 2 32, .const 6 [], .litNat 4, .litNat sampleOutBuf
      , .app 34 35, .app 37 36, .lam 18 26 38, .lam 17 2 39, .lam 16 2 40, .lam 15 2 41
      , .litNatBig (encodeMod0 progCopyXor), .litNat (sampleInBuf + 1), .litNat 8
      , .const 10 [], .app 46 43, .app 47 44, .app 48 45, .const 11 [], .app 50 43
      , .app 51 44, .app 52 45, .app 53 49, .const 7 [1], .app 55 4, .app 56 54
      , .litNat (sampleOutBuf - 1), .app 37 58, .app 57 59, .const 8 [1], .app 61 4, .app 62 59 ]
    let decls : List SfDeclEnc :=
      [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
      , .inductDecl [] 0 0 [(5, 1, [(6, 6)])], .inductDecl [19] 2 0 [(7, 13, [(8, 19)])]
      , .inductDecl [] 3 0 [(9, 22, [(10, 29)])], .defnDecl 11 [] 33 42 2 1 1
      , .thmDecl 12 [] 60 63 ]
    encLksfStream names levels exprs decls
  let mAdvB := mkTestArenaMem (BitVec.ofNat 64 slabAddr) slabLen
    (BitVec.ofNat 64 inAddr) advForgedCsBytes (BitVec.ofNat 64 mvAddr)
    (some sfWitness2MvBytes) (BitVec.ofNat 64 hitsAddr)
  let argsAdvB : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat advForgedCsBytes.length, UInt64.ofNat mvAddr, UInt64.ofNat hitsAddr ]
  match FastInterp.AVM.run prog 64000000
      (FastInterp.AVM.init prog "lk_sf_check_arena_native" argsAdvB mAdvB) with
  | .done [rc] memF =>
    let hits := readU64TestMem memF (BitVec.ofNat 64 hitsAddr)
    if rc.toNat == 0 || hits != 0 then
      throw (IO.userError s!"ADV_forged_cs_modeV unexpected: rc={rc.toNat} hits={hits}")
  | .done vs _ => throw (IO.userError s!"ADV_forged_cs_modeV unexpected arity: {vs.length}")
  | _ => throw (IO.userError "ADV_forged_cs_modeV execution did not return normally")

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
  let _ := @lkSf_roSpec_dual_witnesses_corollaries.{0}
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
