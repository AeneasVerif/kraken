/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ShardCoverNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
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
      trimWitnessAbi trimWitnessDom trimWitnessPost := by
  refine ⟨checkTrimWitnessBody, ?_, rfl, fun _ h => h, ?_⟩
  · simp [shardCoverUnit, shardCoverMod, shardCoverFns, nativeSig,
      trimWitnessAbi, NativeAbi.ofArgs, checkTrimWitnessFn]
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  have hdom' : trimWitnessAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + trimWitnessAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : trimWitnessAbi.wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, trimWitnessAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [trimWitnessAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
      have hb0Len : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hb1Len : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hb2Len : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        have h1 : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ (Eq (b2.At p2) ⋆ arenaMem inRest)))) =
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) := by
          simp only [sep_assoc]
        exact sep_cast hm h1
      have hspec := checkTrimWitness_wp shardCoverEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (nativeArgs ((p0, b0) :: (p1, b1) :: (p2, b2) :: inRest) [] trimWitnessAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] trimWitnessAbi.outs outs ∧ trimWitnessPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
        ⟨b0, b1, b2, arenaMem inRest, hb0Len, hb1Len, hb2Len,
          by omega, by omega, by omega, hm',
          fun r hr hok => ⟨#[], ArenaReadsOuts.empty, hr, fun hr1 h3 => by
            have e0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
            have e1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
            have e2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
            rw [← e0, ← e1, ← e2]; exact hok hr1⟩⟩
      exact hspec
    · simp at hscrLen0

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
      (maskCoverAbi covCap) (maskCoverDom covCap) maskCoverPost := by
  refine ⟨checkMaskCoverBody, ?_, rfl, fun _ h => h, ?_⟩
  · simp [shardCoverUnit, shardCoverMod, shardCoverFns, nativeSig,
      maskCoverAbi, NativeAbi.ofArgs, checkMaskCoverFn]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (maskCoverAbi covCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (maskCoverAbi covCap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (maskCoverAbi covCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, maskCoverAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [maskCoverAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnws (p1, b1) (by simp)
        have hb0Len : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hb1Len : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hm' : (Eq (b0.At p0) ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) m :=
            sep_mono_r (fun _ hf => ⟨b1, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) =
              (Eq (b0.At p0) ⋆ region p1 b1.length ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_comm (arenaMem inRest) (region p1 b1.length),
                ← sep_assoc (Eq (b0.At p0))]
          rw [hb1Len]; exact sep_cast hreg hassoc
        have hspec := checkMaskCover_wp shardCoverEnv
          (nativeArgs ((p0, b0) :: inRest) [(p1, b1)] (maskCoverAbi covCap).args.toList)
          m (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' [(p1, b1)] (maskCoverAbi covCap).outs outs ∧
            maskCoverPost ins ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False)
          ⟨b0, arenaMem inRest, hb0Len, by omega, by omega, hm',
            fun r _ hr hok _ => ⟨#[], ArenaReadsOuts.empty, hr, fun hr1 hpos => by
              have e0 : b0 = ins[0]'hpos := hinEq 0 hpos
              rw [← e0]; exact hok hr1⟩⟩
        exact hspec
      · simp at hscrLen1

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
