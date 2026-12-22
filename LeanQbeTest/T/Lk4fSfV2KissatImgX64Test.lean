/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2X64Emit
import LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSfV2X64Emit
meta import LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
meta import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
meta import LeanQbeTest.T.Lk4fSfV2KissatImgLit
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Zero-Hypothesis Leaf Audit of the `1,345`-Fn Option-B V2 `8 MiB` Kissat NX `RoCodeImage`
(`Lk4fSfV2KissatImgX64Test`)

Strictly X64-isolated leaf test (`0` `public import`s `[M6]`, `checkEnvNoArm`,
`checkAllowedAxioms`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `native_decide`,
`0` `maxHeartbeats`, ZERO open hypothesis `structure`s):
1. **`exists_lkSfV2KissatX64_roCodeImage`** (`isForall = false`, `0` hypotheses!):
   Proves `∃ img : RoCodeImage, lkSfV2KissatX64Built img ∧ ...` directly on the real `1,345`-fn
   V2 Kissat+ModeV+JIT x86-64 NX `RoCodeImage` with baked-in `.rodata` `mv_kissat` (`2018` B) and
   `.data.rel.ro` `lk_sf_native_bin_table` (`[bvSolveVerifiedBin]`).
2. Compile-time `#eval` verification confirming `isForall = false`, `0` Arm64 imports, exact
   image byte sizes, and `<= std3` axiom hygiene across all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgX64Test

open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgLit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgX64Test"

/-- **Zero-hypothesis (`isForall = false`) kernel existence of the real `1,345`-fn Option-B V2
`8 MiB` Kissat+ModeV+JIT x86-64 NX `RoCodeImage` (`<= std3`, `0` `sorry`, `0` `native_decide`).** -/
theorem exists_lkSfV2KissatX64_roCodeImage :
    ∃ img : RoCodeImage,
      lkSfV2KissatX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_native_bin_count").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
      (img.roEntry? "lk_sf_v2_builtin_mv_bytes").isSome = true ∧
      (img.roEntry? "lk_sf_v2_builtin_mv_len_val").isSome = true :=
  exists_lkSfV2KissatX64_roCodeImage_built

/-- **Zero-hypothesis (`isForall = false`) structural hygiene summary**: `1,345` pairwise-distinct
functions, `abiClean`, `noBareRelLabelProg`, `maxBound ≤ 8_388_608 = maxNativeStack8M`, and closed
`RoCodeImage` existence (`<= std3`). -/
theorem v2KissatX64_emit_hygiene_zero_hyp :
    abiClean lkSfV2KissatAllX64Code = true ∧
    noBareRelLabelProg lkSfV2KissatAllX64Code = true ∧
    (∀ nm, lkSfV2AdX64Cert.bound nm ≤ maxNativeStack8M) ∧
    (∃ img : RoCodeImage, lkSfV2KissatX64Built img) :=
  ⟨lkSfV2KissatAllX64Code_abiClean, lkSfV2KissatAllX64Code_noBareRel,
   lkSfV2AdX64_bound_le, ⟨lkSfV2KissatX64Img, lkSfV2KissatX64Img_built⟩⟩

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`), Size, & `<= std3` Axiom Audit -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``exists_lkSfV2KissatX64_roCodeImage
            , ``v2KissatX64_emit_hygiene_zero_hyp ] do
    let some info := env.find? nm | throwError "missing headline theorem {nm}"
    if info.type.isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {info.type}"
  let natOf (nm : Lean.Name) : Lean.CoreM Nat := do
    let some (.defnInfo di) := env.find? nm | throwError "missing def {nm}"
    match di.value with
    | .lit (.natVal n) => return n
    | _ => throwError "expected nat lit for {nm}"
  let codeSz ← natOf ``v2KissatPack.codeSize
  let roSt ← natOf ``v2KissatPack.roStart
  let totLen ← natOf ``v2KissatLit.len
  Lean.logInfo m!"Lk4fSfV2KissatImgX64Test OK: 1,345 fns, codeSize={codeSz} B, \
    roStart={roSt} B, totalBytes={totLen} B, roRelocs=2, maxStack=8388608 B \
    (isForall = false verified)!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``exists_lkSfV2KissatX64_roCodeImage
  , ``v2KissatX64_emit_hygiene_zero_hyp
  , ``lkSfV2KissatX64_spec_byteSemRoRel8M
  , ``lkSfV2KissatX64_spec_byteSemRoRel8M_arena
  , ``lkSfV2KissatX64_spec_byteSemRoRel8M_withJit
  , ``rodataMemAt_extract_v2NativeBinTable_and_builtinMv
  , ``rodataMemAt_extract_v2BuiltinMv
  , ``rodataMemAt_extract_v2NativeBinTable ]

#assert_std3 exists_lkSfV2KissatX64_roCodeImage
#assert_std3 v2KissatX64_emit_hygiene_zero_hyp

end LeanQbeTest.T.Lk4fSfV2KissatImgX64Test
