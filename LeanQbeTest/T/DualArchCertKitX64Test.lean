/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.BenchmarkCertKit
import LeanQbe.T.DualArchCertElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# Leaf Smoke Tests for `DualArchCertKit` & `DualArchCertElab` on x86-64 (`DualArchCertKitX64Test`)

Exercises named `CertTarget` (`x64BenchAbi.certTarget`), `DualAbiTargets`, and `DualCertTargets`
projections across `cert_target_fn!`, `cert_target_seg!`, `cert_target_linked_seg!`,
`dual_fn_cert!`, `dual_seg_cert!`, and `dual_linked_seg_cert!` under Rule M2 (`0` `meta import`
of `*.Targ*` / `*.BenchAbi`) and Rule M6 (`0` `public import`, `0` `*Hub` imports, `0` Arm64
imports, `<= std3`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace LeanQbeTest.T.DualArchCertKitX64Test

def addTagFlat : LeanQbe.T.TFlatFn :=
  { name := "dual_kit_add_tag", as := [LeanQbe.T.i64], rs := [LeanQbe.T.i64]
    body := .let_ ⟨.add LeanQbe.T.i64, (.var 0, .imm 0x42#64, ())⟩ (.ret (.var 0, ())) }

def addTagMod : LeanQbe.T.Module :=
  { fns := [addTagFlat.toFn], externs := [], exits := [] }

/-- Named `CertTarget` projection from `x64BenchAbi` (opaque to syntactic tuple unpacking). -/
@[reducible] def namedX64Target : LeanQbe.T.CertTarget :=
  LeanQbe.T.Amd64.x64BenchAbi.certTarget

/-- Paired x86-64 AVX2 / AVX-512 `DualAbiTargets` exercising `DualAbiTargets.certTargets`. -/
@[reducible] def namedDualX64Abis : LeanQbe.T.DualAbiTargets :=
  { fst := LeanQbe.T.Amd64.x64BenchAbi
    snd := LeanQbe.T.Amd64.x64Avx512BenchAbi
    postPairFst := inferInstance
    postPairSnd := inferInstance }

@[reducible] def namedDualX64Targets : LeanQbe.T.DualCertTargets :=
  namedDualX64Abis.certTargets

-- Invoke without `open [scoped] LeanQbe.T` to verify downstream macro visibility (`P1-23`).
cert_target_fn! fnCert namedX64Target addTagFlat (hints := live)

cert_target_seg! segCert LeanQbe.T.Amd64.x64BenchAbi.certTarget [addTagFlat.toFn] (hints := live)

cert_target_linked_seg! linkedCert namedX64Target addTagMod (hints := live)

dual_fn_cert! dualFnFst dualFnSnd namedDualX64Targets.fst namedDualX64Targets.snd addTagFlat
  (hints := live) (maxBound1 := 1024) (maxBound2 := 2048)

dual_seg_cert! dualSegFst dualSegSnd namedDualX64Targets.fst namedDualX64Targets.snd
  [addTagFlat.toFn] (hints := live)

dual_linked_seg_cert! dualLinkedFst dualLinkedSnd namedDualX64Targets.fst namedDualX64Targets.snd
  addTagMod (hints := live)

noncomputable def dualLinked : LeanQbe.T.DualLinkedCert namedDualX64Targets addTagMod :=
  ⟨dualLinkedFst, dualLinkedSnd⟩

theorem dualLinked_checkCompile_ok :
    (fnCert.fns = [addTagFlat.toFn] ∧ segCert.fns = [addTagFlat.toFn] ∧
        LeanQbe.T.checkCompile namedX64Target.T namedX64Target.L namedX64Target.lt
          [] [] 0 addTagMod.fns (LeanQbe.T.chunksHints linkedCert.chunks) 2048 = true ∧
        dualFnFst.fns = dualFnSnd.fns ∧ dualSegFst.fns = dualSegSnd.fns) ∧
      (LeanQbe.T.checkCompile namedDualX64Targets.fst.T namedDualX64Targets.fst.L
          namedDualX64Targets.fst.lt [] [] 0 addTagMod.fns
          (LeanQbe.T.chunksHints dualLinked.fst.chunks) 2048 = true ∧
        LeanQbe.T.checkCompile namedDualX64Targets.snd.T namedDualX64Targets.snd.L
          namedDualX64Targets.snd.lt [] [] 0 addTagMod.fns
          (LeanQbe.T.chunksHints dualLinked.snd.chunks) 2048 = true) :=
  ⟨⟨fnCert.fns_eq, segCert.fns_eq, LeanQbe.T.BenchmarkCertKit.linkedCert_checkCompile linkedCert,
    dualFnFst.fns_eq.trans dualFnSnd.fns_eq.symm,
    dualSegFst.fns_eq.trans dualSegSnd.fns_eq.symm⟩,
   dualLinked.checkCompile_pair⟩

#assert_std3 dualLinked_checkCompile_ok

end LeanQbeTest.T.DualArchCertKitX64Test
