/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ShardCoverNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free `NativeProc` & `QbeCallSpec` Certificates (`Cec.ShardCoverNative.Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, strictly `<= std3`) `NativeProc` definitions
for native `ShardCover` COI-trim and coverage verification:
- `trimWitnessProc`: `check_trim_witness(orig, origLen, sub, subLen, wit, witLen) -> {0, 1}`
  (`0` scratch bytes, `6` register args). Returning `1#64` certifies
  `TrimWitnessOk ins[0] ins[1] ins[2]`.
- `maskCoverProc (covCap)`: `check_mask_cover(buf, bufLen, cov, covLen) -> {0, 1}`
  (`covCap` mutable scratch bytes, `4` register args). Returning `1#64` certifies
  `MaskCoverOk ins[0]`.
- `trimWitnessOk_of_post` & `maskCoverOk_of_post`: plug `LeanQbe.Attest.runExec` / `runExecBatch`
  postconditions into `miterEquiv_of_native_trim_cover` / `traceEquiv_of_native_trim_cover`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCoverNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

public section

/-! ## 1. `trimWitnessProc` (`check_trim_witness`) -/

/-- Byte-buffer C ABI for `check_trim_witness(orig, origLen, sub, subLen, wit, witLen)`
(`0` scratch). -/
@[expose] def trimWitnessAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2] #[]

/-- Decidable input domain for `check_trim_witness` (`3` buffers, total arena `≤ 2^40` B). -/
@[expose] def trimWitnessDom : NativeDom :=
  nativeArenaDom trimWitnessAbi maxNativeArenaBytes

/-- Soundness postcondition for `check_trim_witness`: returns `0`/`1`, and `1` certifies
`TrimWitnessOk ins[0] ins[1] ins[2]`. -/
@[expose] def trimWitnessPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 3 ≤ ins.size) →
    TrimWitnessOk (ins[0]'(by omega)) (ins[1]'(by omega)) (ins[2]'(by omega)))

/-- Arch-free `QbeCallSpec` proof for `check_trim_witness` (`<= std3`). -/
public theorem trimWitness_callSpec :
    QbeCallSpec shardCoverUnit "check_trim_witness"
      trimWitnessAbi trimWitnessDom trimWitnessPost :=
  qbeCallSpec_ro3 (body := checkTrimWitnessBody)
    (by simp [shardCoverUnit, shardCoverMod, shardCoverFns, checkTrimWitnessFn])
    fun ins p0 p1 p2 b0 b1 b2 inRest m Q _ hb0 hb1 hb2 _ hnw0 hnw1 hnw2 hLen0 hLen1 hLen2 hm' hQ =>
      by
        change shardCoverEnv "check_trim_witness" _ _ _ _ _ _
        rw [shardCoverEnv_trim]
        exact ⟨b0, b1, b2, arenaMem inRest, hLen0, hLen1, hLen2,
          by omega, by omega, by omega, hm',
          fun r hr hok => hQ r m ⟨hr, fun hr1 _ => by rw [← hb0, ← hb1, ← hb2]; exact hok hr1⟩⟩

/-- Arch-free `NativeProc` for `check_trim_witness`. -/
@[expose] def trimWitnessProc : NativeProc where
  unit := shardCoverUnit
  fn   := "check_trim_witness"
  abi  := trimWitnessAbi
  dom  := trimWitnessDom
  post := trimWitnessPost
  spec := trimWitness_callSpec

/-- Extract `TrimWitnessOk` directly from a passing `trimWitnessPost` (`obs.rc = 1#64`). -/
public theorem trimWitnessOk_of_post {origBs subBs witBs : List UInt8} {obs : NativeObs}
    (hPost : trimWitnessPost #[origBs, subBs, witBs] obs) (hrc : obs.rc = 1#64) :
    TrimWitnessOk origBs subBs witBs :=
  hPost.2 hrc (by simp)

/-! ## 2. `maskCoverProc` (`check_mask_cover`) -/

/-- Byte-buffer C ABI for `check_mask_cover(buf, bufLen, cov, covLen)` with mutable scratch
buffer `#[covCap]` (`covCap ≥ nOut`). -/
@[expose] def maskCoverAbi (covCap : Nat := cecMaxOut) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[covCap]

/-- Decidable input domain for `check_mask_cover` (`1` input buffer + `covCap` scratch bytes). -/
@[expose] def maskCoverDom (covCap : Nat := cecMaxOut) : NativeDom :=
  nativeArenaDom (maskCoverAbi covCap) maxNativeArenaBytes

/-- Soundness postcondition for `check_mask_cover`: returns `0`/`1`, and `1` certifies
`MaskCoverOk ins[0]`. -/
@[expose] def maskCoverPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) → MaskCoverOk (ins[0]'h))

/-- Arch-free `QbeCallSpec` proof for `check_mask_cover` at any scratch capacity `covCap`. -/
public theorem maskCover_callSpec (covCap : Nat := cecMaxOut) :
    QbeCallSpec shardCoverUnit "check_mask_cover"
      (maskCoverAbi covCap) (maskCoverDom covCap) maskCoverPost :=
  qbeCallSpec_ro1_scr1 (body := checkMaskCoverBody)
    (by simp [shardCoverUnit, shardCoverMod, shardCoverFns, checkMaskCoverFn])
    fun ins p0 p1 b0 b1 inRest m Q _ hb0 hnw0 hnw1 hLen0 hLen1 hm' hQ => by
      change shardCoverEnv "check_mask_cover" _ _ _ _ _ _
      rw [shardCoverEnv_cover]
      exact ⟨b0, arenaMem inRest, hLen0, by omega, by omega, hm',
        fun r m' hr hok _ => hQ r m' ⟨hr, fun hr1 _ => by rw [← hb0]; exact hok hr1⟩⟩

/-- Arch-free `NativeProc` for `check_mask_cover` with scratch capacity `covCap`. -/
@[expose] def maskCoverProc (covCap : Nat := cecMaxOut) : NativeProc where
  unit := shardCoverUnit
  fn   := "check_mask_cover"
  abi  := maskCoverAbi covCap
  dom  := maskCoverDom covCap
  post := maskCoverPost
  spec := maskCover_callSpec covCap

/-- Extract `MaskCoverOk` directly from a passing `maskCoverPost` (`obs.rc = 1#64`). -/
public theorem maskCoverOk_of_post {coverBs : List UInt8} {obs : NativeObs}
    (hPost : maskCoverPost #[coverBs] obs) (hrc : obs.rc = 1#64) :
    MaskCoverOk coverBs :=
  hPost.2 hrc (by simp)

/-! ## 3. Pure-Lean Kernel Self-Checks & Strict `<= std3` Guards -/

example : (rdU32At (encodeCoverHdr 13867 13867) 0).toNat = 13867 := by decide
example : (rdU32At (encodeCoverHdr 13867 13867) 4).toNat = 13867 := by decide
example : parseU32List ([3, 1, 4, 1, 5].flatMap (fun n => u32ToLEBytes (UInt32.ofNat n))) =
    [3, 1, 4, 1, 5] := by decide
example : parseU32List ((encodeCoverHdr 4 4 ++
    [0, 2, 1, 3].flatMap (fun n => u32ToLEBytes (UInt32.ofNat n))).drop 8) =
    [0, 2, 1, 3] := by decide
example : shardCoverMod.checkAcyclic = true := shardCoverMod_acyclic

#assert_std3 shardCoverMod_ok
#assert_std3 shardCoverUnit
#assert_std3 trimWitness_callSpec
#assert_std3 maskCover_callSpec
#assert_std3 trimWitnessProc
#assert_std3 maskCoverProc
#assert_std3 miterEquiv_of_native_trim_cover
#assert_std3 traceEquiv_of_native_trim_cover

end

end LeanQbe.T.Examples.Cec.ShardCoverNative
