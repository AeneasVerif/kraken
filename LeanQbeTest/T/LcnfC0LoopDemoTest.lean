module

import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
import LeanQbe.T.LeanLCNF.LcnfC0LoopDemoProof
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.LeanLCNF.LcnfC0LoopDemo
meta import LeanQbe.T.LeanLCNF.LcnfC0LoopDemoProof

/-!
# Target-Generic Verification Suite for `FactLoop` (`LcnfC0LoopDemo`)

1. Architecture-isolation `#eval` audit (zero `Kraken.X64` / `Kraken.AArch64` / `LeanQbe.T.Amd64` /
   `LeanQbe.T.Arm64` imports).
2. Kernel `#guard` checks on `factLoopTfs`, `factLoopProgMod`, `factLoopLinkedMod`,
   `FactLoop.factAcc 25 1`, and `fact25Bytes`.
3. Single-line `#print axioms` audit (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfC0LoopDemoTest

open LeanQbe.T LeanQbe.T.LeanLCNF

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LcnfC0LoopDemoTest leaked arch imports: {arch.toList}"

#guard factLoopProgMod.fns.length == 2
#guard factLoopProgMod.externs.isEmpty
#guard factLoopProgMod.exits == rtExitSyms
#guard factLoopLinkedMod.fns.length == 82
#guard factLoopLinkedMod.externs.isEmpty
#guard factLoopLinkedMod.exits == rtExitSyms
#guard factLoopLinkedMod.checkAcyclic
#guard FactLoop.factAcc 25 1 == 15511210043330985984000000
#guard fact25Bytes.length == 26
#guard fact25Bytes ==
  "15511210043330985984000000".toList.map (fun c => UInt8.ofNat c.toNat)

#assert_std3 fact25_acc_eq
#assert_std3 fact25Bytes_len
#assert_std3 fact25Bytes_eq_ascii
#assert_std3 fact25_dec
#assert_std3 lcnf_nat_alloc_rem_wp
#assert_std3 bn_nat_from_limbs_rem_wp
#assert_std3 lcnf_nat_mul_arith_wp
#assert_std3 lcnf_nat_mul_slow_wp
#assert_std3 lcnf_nat_to_str_two_limb_wp
#assert_std3 rtC0CoreMod_loop_wp
#assert_std3 rtC0CoreMod_loopModuleOk
#assert_std3 factAcc_wp
#assert_std3 factStr_wp
#assert_std3 factLoopLinkedMod_wp
#assert_std3 factLoopLinkedMod_fns_wf
#assert_std3 factLoopLinkedMod_acyclic
#assert_std3 factLoopLinkedMod_moduleOk
#assert_std3 factLoopEnv_noex
#assert_std3 loopRtMem_ok
#assert_std3 fact25_str_spec

end LeanQbeTest.T.LcnfC0LoopDemoTest
