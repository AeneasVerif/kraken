/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.BenchmarkCertKit
import LeanQbe.T.DualArchCertElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# Leaf Smoke Tests for `DualArchCertKit` & `DualArchCertElab` on Arm64 (`DualArchCertKitArm64Test`)

Exercises named `CertTarget` (`arm64BenchAbi.certTarget`), `DualAbiTargets`, and `DualCertTargets`
projections across `cert_target_fn!`, `cert_target_seg!`, `cert_target_linked_seg!`,
`dual_fn_cert!`, `dual_seg_cert!`, and `dual_linked_seg_cert!` under Rule M2 (`0` `meta import`
of `*.Targ*` / `*.BenchAbi`) and Rule M6 (`0` `public import`, `0` `*Hub` imports, `0` X64/Amd64
imports, `<= std3`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace LeanQbeTest.T.DualArchCertKitArm64Test

def addTagFlat : LeanQbe.T.TFlatFn :=
  { name := "dual_kit_add_tag_arm64", as := [LeanQbe.T.i64], rs := [LeanQbe.T.i64]
    body := .let_ ⟨.add LeanQbe.T.i64, (.var 0, .imm 0x42#64, ())⟩ (.ret (.var 0, ())) }

def addTagMod : LeanQbe.T.Module :=
  { fns := [addTagFlat.toFn], externs := [], exits := [] }

/-- Named `CertTarget` projection from `arm64BenchAbi` (opaque to syntactic tuple unpacking). -/
@[reducible] def namedArm64Target : LeanQbe.T.CertTarget :=
  LeanQbe.T.Arm64.arm64BenchAbi.certTarget

/-- Paired Arm64 `DualAbiTargets` exercising `DualAbiTargets.certTargets`. -/
@[reducible] def namedDualArm64Abis : LeanQbe.T.DualAbiTargets :=
  { fst := LeanQbe.T.Arm64.arm64BenchAbi
    snd := LeanQbe.T.Arm64.arm64BenchAbi
    postPairFst := inferInstance
    postPairSnd := inferInstance }

@[reducible] def namedDualArm64Targets : LeanQbe.T.DualCertTargets :=
  namedDualArm64Abis.certTargets

-- Invoke without `open [scoped] LeanQbe.T` to verify downstream macro visibility.
cert_target_fn! fnCert namedArm64Target addTagFlat (hints := live)

cert_target_seg! segCert LeanQbe.T.Arm64.arm64BenchAbi.certTarget [addTagFlat.toFn] (hints := live)

cert_target_linked_seg! linkedCert namedArm64Target addTagMod (hints := live)

dual_fn_cert! dualFnFst dualFnSnd namedDualArm64Targets.fst namedDualArm64Targets.snd addTagFlat
  (hints := live) (maxBound1 := 1024) (maxBound2 := 2048)

dual_seg_cert! dualSegFst dualSegSnd namedDualArm64Targets.fst namedDualArm64Targets.snd
  [addTagFlat.toFn] (hints := live)

dual_linked_seg_cert! dualLinkedFst dualLinkedSnd namedDualArm64Targets.fst
  namedDualArm64Targets.snd addTagMod (hints := live)

noncomputable def dualLinked : LeanQbe.T.DualLinkedCert namedDualArm64Targets addTagMod :=
  ⟨dualLinkedFst, dualLinkedSnd⟩

theorem dualLinked_checkCompile_ok :
    (fnCert.fns = [addTagFlat.toFn] ∧ segCert.fns = [addTagFlat.toFn] ∧
        LeanQbe.T.checkCompile namedArm64Target.T namedArm64Target.L namedArm64Target.lt
          [] [] 0 addTagMod.fns (LeanQbe.T.chunksHints linkedCert.chunks) 2048 = true ∧
        dualFnFst.fns = dualFnSnd.fns ∧ dualSegFst.fns = dualSegSnd.fns) ∧
      (LeanQbe.T.checkCompile namedDualArm64Targets.fst.T namedDualArm64Targets.fst.L
          namedDualArm64Targets.fst.lt [] [] 0 addTagMod.fns
          (LeanQbe.T.chunksHints dualLinked.fst.chunks) 2048 = true ∧
        LeanQbe.T.checkCompile namedDualArm64Targets.snd.T namedDualArm64Targets.snd.L
          namedDualArm64Targets.snd.lt [] [] 0 addTagMod.fns
          (LeanQbe.T.chunksHints dualLinked.snd.chunks) 2048 = true) :=
  ⟨⟨fnCert.fns_eq, segCert.fns_eq, LeanQbe.T.BenchmarkCertKit.linkedCert_checkCompile linkedCert,
    dualFnFst.fns_eq.trans dualFnSnd.fns_eq.symm,
    dualSegFst.fns_eq.trans dualSegSnd.fns_eq.symm⟩,
   dualLinked.checkCompile_pair⟩

#assert_std3 dualLinked_checkCompile_ok

end LeanQbeTest.T.DualArchCertKitArm64Test
