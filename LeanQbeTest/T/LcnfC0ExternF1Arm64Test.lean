module

import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.LeanLCNF.Lower1Fast
meta import Lean
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.LeanLCNF.Lower
meta import LeanQbe.T.MainHints

/-!
# Shard `F1` Arm64 `LinkedCert.weakenNoExit` Test (`LcnfC0ExternF1Arm64Test`)

AAPCS64 Arm64 companion to `LcnfC0ExternF1Test`: verifies zero-recompilation
`LinkedCert.weakenNoExit`, `LinkedCert.weakenExits`, definitional `code`/`bounds` preservation,
`LinkedCert.append` composition with `rtExitSyms` (`nX = 64`), `defined_exit_host`, and negative
exit-check rejection on `armTarget` (`<= std3` axioms, zero `Amd64`/`Kraken.X64` imports).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfC0ExternF1Arm64Test

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.LeanLCNF

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !bad.isEmpty then
    throwError "LcnfC0ExternF1Arm64Test leaked Amd64 imports: {bad.toList}"

/-- Pure leaf function (`f1_leaf x = x + 7`), zero exits. -/
def fnF1LeafArm : Fn :=
  ⟨"f1_leaf", [i64], [i64], fun _ _ (x, ()) =>
    .let_ ⟨.add i64, (.var x, .imm 7#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Pure caller (`f1_callee x = f1_leaf(x) + 1`), zero exits. -/
def fnF1CalleeArm : Fn :=
  ⟨"f1_callee", [i64], [i64], fun _ _ (x, ()) =>
    .call "f1_leaf" (as := [i64]) (bs := [i64]) (.var x, ()) fun (y, ()) =>
    .let_ ⟨.add i64, (.var y, .imm 1#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Exit-capable caller calling `.exit "lcnf_panic"` on `x = 0` else `f1_callee x`. -/
def fnF1CheckedArm : Fn :=
  ⟨"f1_checked", [i64], [i64], fun _ _ (x, ()) =>
    .let_ ⟨.cmp .eq i64, (.var x, .imm 0#64, ())⟩ fun (b, ()) =>
    .jnz (.var b)
      (.exit (as := [i64, i64]) "lcnf_panic" (.imm 0#64, .imm 1#64, ()))
      (.call "f1_callee" (as := [i64]) (bs := [i64]) (.var x, ()) fun (y, ()) =>
        .ret (.var y, ()))⟩

def noExitModArm : Module :=
  { fns := [fnF1LeafArm, fnF1CalleeArm], externs := [], exits := [] }

def exitRtModArm : Module :=
  { fns := [fnF1CheckedArm]
    externs := [{ name := "f1_callee", as := [i64], rs := [i64] }]
    exits := rtExitSyms }

def fullF1ModArm : Module :=
  { fns := noExitModArm.fns ++ exitRtModArm.fns, externs := [], exits := rtExitSyms }

linked_seg_cert! armNoExitCert
  armTarget armLayout armLegalTarget armLabelClean noExitModArm (hints := live) (chunkSize := 1)
  (compileExt := true)

linked_seg_cert! armExitCert
  armTarget armLayout armLegalTarget armLabelClean exitRtModArm (hints := live)
  (ext := armNoExitCert.exportedExt) (exits := rtExitSyms) (nX := 64) (chunkSize := 1)

/-- Lift zero-exit `armNoExitCert` to `exits = rtExitSyms`, `nX = 64` with zero recompilation. -/
noncomputable def armWeakCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      noExitModArm [] rtExitSyms 64 2048 :=
  armNoExitCert.weakenNoExit rtExitSyms 64 (by t_kernel_rfl) (by t_kernel_rfl)

theorem armWeakCert_numChunks : armWeakCert.numChunks = armNoExitCert.numChunks :=
  by rfl

theorem armWeakCert_bounds : armWeakCert.bounds = armNoExitCert.bounds :=
  armNoExitCert.weakenNoExit_bounds rtExitSyms 64 (by t_kernel_rfl) (by t_kernel_rfl)

theorem armWeakCert_code0 :
    (armWeakCert.chunks[0]'(by decide)).compiled.code =
      (armNoExitCert.chunks[0]'(by decide)).compiled.code :=
  by rfl

theorem armWeakCert_defined_panic :
    armTarget.Defined armWeakCert.host "lcnf_panic" :=
  armWeakCert.defined_exit_host (by simp [rtExitSyms])

noncomputable def armComposedCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      fullF1ModArm [] rtExitSyms 64 2048 :=
  armWeakCert.append armExitCert rfl (by t_kernel_rfl)

theorem armComposedCert_bounds_len : armComposedCert.bounds.length = 3 := by
  rw [armComposedCert.bounds_length, armComposedCert.fns_eq]
  decide

noncomputable def armExtraExitCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      noExitModArm [] (rtExitSyms ++ ["f1_extra_arm"]) 64 2048 :=
  armWeakCert.weakenExits (rtExitSyms ++ ["f1_extra_arm"])
    (fun _ hs => List.mem_append_left _ hs) (by t_kernel_rfl) (by t_kernel_rfl)

theorem armExtraExitCert_defined :
    armTarget.Defined armExtraExitCert.host "f1_extra_arm" :=
  armExtraExitCert.defined_exit_host (by simp [rtExitSyms])

theorem weakenCheck_rejects_dup_fn_arm :
    checkWeakenExitsChunks armLayout ["f1_leaf"] armNoExitCert.chunks = false := by
  t_kernel_rfl

/-- `LinkedCertScc.weakenNoExit` + `LinkedCertScc.append` + `weakenExits` on `armTarget`. -/
noncomputable def armNoExitSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean noExitModArm [] [] 0 2048 :=
  LinkedCertScc.ofLinkedCert armNoExitCert rfl (by t_kernel_rfl)

noncomputable def armExitSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      exitRtModArm armNoExitCert.exportedExt rtExitSyms 64 2048 :=
  LinkedCertScc.ofLinkedCert armExitCert (by decide) (by t_kernel_rfl)

noncomputable def armWeakSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      noExitModArm [] rtExitSyms 64 2048 :=
  armNoExitSccCert.weakenNoExit rtExitSyms 64 (by t_kernel_rfl) (by t_kernel_rfl)

theorem armWeakSccCert_code : armWeakSccCert.code = armNoExitSccCert.code :=
  armNoExitSccCert.weakenNoExit_code rtExitSyms 64 (by t_kernel_rfl) (by t_kernel_rfl)

theorem armWeakSccCert_bound (nm : Sym) : armWeakSccCert.bound nm = armNoExitSccCert.bound nm :=
  armNoExitSccCert.weakenNoExit_bound rtExitSyms 64 (by t_kernel_rfl) (by t_kernel_rfl) nm

noncomputable def armComposedSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      fullF1ModArm [] rtExitSyms 64 2048 :=
  armWeakSccCert.append armExitSccCert rfl (by t_kernel_rfl) (by t_kernel_rfl)

noncomputable def armExtraExitSccCert :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      noExitModArm [] (rtExitSyms ++ ["f1_extra_scc_arm"]) 64 2048 :=
  armWeakSccCert.weakenExits (rtExitSyms ++ ["f1_extra_scc_arm"])
    (fun _ hs => List.mem_append_left _ hs) (by t_kernel_rfl) (by t_kernel_rfl)

theorem armExtraExitSccCert_code : armExtraExitSccCert.code = armWeakSccCert.code :=
  armWeakSccCert.weakenExits_code _ _ (by t_kernel_rfl) (by t_kernel_rfl)

theorem weakenSccCheck_rejects_dup_fn_arm :
    checkWeakenSccChunks armLayout ["f1_leaf"] armNoExitSccCert.chunks = false := by
  t_kernel_rfl

end LeanQbeTest.T.LcnfC0ExternF1Arm64Test

private noncomputable def armWeakCert_ax := LeanQbeTest.T.LcnfC0ExternF1Arm64Test.armWeakCert
private noncomputable def armComposedCert_ax :=
  LeanQbeTest.T.LcnfC0ExternF1Arm64Test.armComposedCert
private noncomputable def armWeakSccCert_ax :=
  LeanQbeTest.T.LcnfC0ExternF1Arm64Test.armWeakSccCert
private noncomputable def armComposedSccCert_ax :=
  LeanQbeTest.T.LcnfC0ExternF1Arm64Test.armComposedSccCert
private noncomputable def armExtraExitSccCert_ax :=
  LeanQbeTest.T.LcnfC0ExternF1Arm64Test.armExtraExitSccCert

/--
info: '_private.LeanQbeTest.T.LcnfC0ExternF1Arm64Test.0.armWeakCert_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms armWeakCert_ax

/--
info: '_private.LeanQbeTest.T.LcnfC0ExternF1Arm64Test.0.armComposedCert_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms armComposedCert_ax

/--
info: '_private.LeanQbeTest.T.LcnfC0ExternF1Arm64Test.0.armWeakSccCert_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms armWeakSccCert_ax

/--
info: '_private.LeanQbeTest.T.LcnfC0ExternF1Arm64Test.0.armComposedSccCert_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms armComposedSccCert_ax

/--
info: '_private.LeanQbeTest.T.LcnfC0ExternF1Arm64Test.0.armExtraExitSccCert_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms armExtraExitSccCert_ax
