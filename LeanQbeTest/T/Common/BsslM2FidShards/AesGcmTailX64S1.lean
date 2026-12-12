/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.Native.CtCheck
public import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

/-!
# Parallel `Amd64` `ctOpCleanProg` Shard `AesGcmTailX64S1` (`fns[20..29)`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs
open scoped LeanQbe.T

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "AesGcmTailX64S1 leaked opposite-ISA imports: {bad.toList}"

seg_cert! seg x64Target x64Layout x64LegalTarget x64LabelClean
  ((aesGcmBsslFlatMod.fns.drop 20).take 9)
  (hints := live) (ext := (extOf aesGcmX64Entries 20))
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp :
    CheckedSegGroup x64Target x64LegalTarget [] 0 4096 where
  seg := seg
  extIn := (extOf aesGcmX64Entries 20)
  extOk := by t_kernel_rfl

public theorem ctOpClean : ctOpCleanProg (chunksCode grp.seg.chunks) = true := by
  t_kernel_rfl

#assert_std3 grp
#assert_std3 ctOpClean

end LeanQbeTest.T.Common.BsslM2FidShards.AesGcmTailX64S1
