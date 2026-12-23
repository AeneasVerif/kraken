/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DUnit
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Unit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelTotalSoundness
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DGlueMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free Machine-Code `QbeCallSpec` & `nativeSpec` Bridges for All `6` V-Kernel Binaries
  (`V1 + V2 + V3 + V4a + V4b + G4`, `BRep/Proofs/VKernelCallSpecs.lean`)

Zero ISA imports, `<= std3`, `0 sorry`, `100% #assert_std3` bridges ready for closed host-free
dual-arch (`Amd64` + `Arm64`) `byteSem` / `ByteSteps` machine-code lifting:
1. **Flat-Buffer & Pure-Register `QbeCallSpec`s (`12` specs across all `6` V-Kernel binaries)**
   (for `Real.lift (by decide)` to `CodeImage.Spec byteSem`; note that `QbeCallSpec` quantifies
   over any `ArenaNoWrap` input pointer including `p0 = 0#64`, so NULL-guarded entrypoints prove
   fail-closed soundness on `rc` while non-NULL `ByteSteps` lifts give full `iff` completeness):
   * `V4a` (`VKernelAnalyticBool`): `vkAbCheckSurf_callSpec`, `vkAbEvalSurfSign_callSpec`
   * `V4b` (`StepExportV3`): `vkStepV3CheckAx2_callSpec`
   * `V1` (`VKernelPoly`): `vkPolyGcdU64_callSpec`, `vkPolyOrient2d_callSpec`
   * `G4` (`VKernelCad3D`): `vkCad3dCheckSurf_callSpec`, `vkCad3dEvalSurfSignQ_callSpec`,
     `vkCad3dCmpMul128_callSpec`
   * `V2` (`VKernelAlg`): `vkAlgBiGcdU64_callSpec`, `vkAlgBiCmpMag_callSpec`
   * `V3` (`VKernelCurvedSsi`): `vkSsiCheckSurf_callSpec`, `vkSsiAngleLt_callSpec`
2. **Full Arbitrary Pointer-Graph `nativeSpec` Bridges (`9` bridges for closed `ByteSteps`)**:
   * `V4b`: `vkStepV3Export_nativeSpec` (`brep_stepv3_export` -> exact `stepV3ExportBytes sc`)
   * `V4a`: `vkAbClassifyCsg_nativeSpec`, `vkAbPackStepV3Desc_nativeSpec` (composing directly
     with `vkStepV3Export_nativeSpec`)
   * `V1`: `vkPolyCheckShellWf_nativeSpec`, `vkPolyShellSignedVol6_nativeSpec`
   * `G4`: `vkCad3dCheckConvexContainment_nativeSpec`, `vkCad3dCheck2dLoopSimple_nativeSpec`,
     `vkCad3dPromotePolyToPbt_nativeSpec`, and non-CPS `vkCad3dBuildAndRegularize_nativeSpec`
     (discharging Stage 2–4 CPS and exposing concrete `VkCad3dRegOutHdrAt`,
     `VkCad3dBndFaceArrayAt`, and `VkCad3dPinchTwinArrayAt` output buffers alongside `R`)
3. **Concrete Non-Vacuity `rc = 1#64` Execution Witnesses (`3` payloads)**:
   `witVkAbPayload` (`brepVkAbImg`), `witStepV3Ax2Payload` (`brepStepV3Img`), and
   `witCad3dSphContPayload` (`brepVkCad3dImg`, concentric 3D spheres `R = 10` containing `R = 3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure Little-Endian Struct Decoders & Encoders -/

@[expose] public section

def vkDecW32 (bs : List UInt8) : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes bs)
def vkDecW64 (bs : List UInt8) : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs)
def vkDecU32At (bs : List UInt8) (off : Nat) : Nat := (vkDecW32 ((bs.drop off).take 4)).toNat
def vkDecU64At (bs : List UInt8) (off : Nat) : BitVec 64 := vkDecW64 ((bs.drop off).take 8)

def vkEncU32 (v : BitVec 32) : List UInt8 := Int.toBytes 4 v.toInt
def vkEncU64 (v : BitVec 64) : List UInt8 := Int.toBytes 8 v.toInt

/-- Decode a 128-byte `BrepVkabSurf` buffer. -/
def decodeVkabSurf? (bs : List UInt8) : Option VkabSurfModel :=
  if bs.length == 128 then
    some
      { surfId := vkDecU32At bs 0, kind := vkDecU32At bs 4
      , frameScale := (vkDecU64At bs 8).toNat
      , cx := (vkDecU64At bs 16).toInt, cy := (vkDecU64At bs 24).toInt
      , cz := (vkDecU64At bs 32).toInt
      , ux := (vkDecU64At bs 40).toInt, uy := (vkDecU64At bs 48).toInt
      , uz := (vkDecU64At bs 56).toInt
      , vx := (vkDecU64At bs 64).toInt, vy := (vkDecU64At bs 72).toInt
      , vz := (vkDecU64At bs 80).toInt
      , wx := (vkDecU64At bs 88).toInt, wy := (vkDecU64At bs 96).toInt
      , wz := (vkDecU64At bs 104).toInt
      , r1 := (vkDecU64At bs 112).toInt, r2 := (vkDecU64At bs 120).toInt }
  else none

/-- Decode a 72-byte `BrepStepV3Frame` buffer (`9 × i64`). -/
def decodeStepV3Frame? (bs : List UInt8) : Option StepV3FrameModel :=
  if bs.length == 72 then
    some
      { orig := ⟨(vkDecU64At bs 0).toInt, (vkDecU64At bs 8).toInt, (vkDecU64At bs 16).toInt⟩
      , ax := ⟨(vkDecU64At bs 24).toInt, (vkDecU64At bs 32).toInt, (vkDecU64At bs 40).toInt⟩
      , ref := ⟨(vkDecU64At bs 48).toInt, (vkDecU64At bs 56).toInt, (vkDecU64At bs 64).toInt⟩ }
  else none

/-- Decode a 128-byte `BrepVkSsiSurf` buffer. -/
def decodeVkSsiSurf? (bs : List UInt8) : Option VkSsiSurfModel :=
  if bs.length == 128 then
    some
      { surfId := vkDecU32At bs 0, kind := vkDecU32At bs 4
      , frameScale := (vkDecU64At bs 8).toNat
      , cx := (vkDecU64At bs 16).toInt, cy := (vkDecU64At bs 24).toInt
      , cz := (vkDecU64At bs 32).toInt
      , ux := (vkDecU64At bs 40).toInt, uy := (vkDecU64At bs 48).toInt
      , uz := (vkDecU64At bs 56).toInt
      , vx := (vkDecU64At bs 64).toInt, vy := (vkDecU64At bs 72).toInt
      , vz := (vkDecU64At bs 80).toInt
      , wx := (vkDecU64At bs 88).toInt, wy := (vkDecU64At bs 96).toInt
      , wz := (vkDecU64At bs 104).toInt
      , r1 := (vkDecU64At bs 112).toInt, r2 := (vkDecU64At bs 120).toInt }
  else none

/-- Decode a flat 8-byte-aligned `u64` limb buffer into `List Nat`. -/
def decodeU64List? (bs : List UInt8) : Option (List Nat) :=
  if bs.length % 8 == 0 then
    some ((List.range (bs.length / 8)).map fun k => (vkDecU64At bs (8 * k)).toNat)
  else none

/-- Computable Boolean check for nonnegative `VkAlgNumWf` on `(off, len)`. -/
def vkAlgNumWfB (limbs : List Nat) (off len : Nat) : Bool :=
  decide (off ≤ limbs.length ∧ len ≤ limbs.length - off) &&
  ((List.range len).all fun k => decide (limbs.getD (off + k) 0 < vkAlgLimbBase)) &&
  (decide (len = 0) || decide (0 < limbs.getD (off + len - 1) 0))

end

/-! ## 2. Byte-Slice to Read-Only Struct Heap Bridges -/

private theorem vk_toBytes_ofInt32_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := by decide
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 32 x).msb <;> simp

private theorem vk_toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 64 x).msb <;> simp

private theorem vk_eq_At_4_eq_cell32 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 4) :
    Eq (bs.At p) = cell (t := i32) p (vkDecW32 bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 4 ((vkDecW32 bs).setWidth 32).toInt).At p)
  simp only [BitVec.setWidth_eq]; unfold vkDecW32
  rw [vk_toBytes_ofInt32_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem vk_eq_At_8_eq_cell64 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 8) :
    Eq (bs.At p) = cell64 p (vkDecW64 bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 8 (vkDecW64 bs).toInt).At p)
  unfold vkDecW64; rw [vk_toBytes_ofInt64_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem vk_at_load64 {bs : List UInt8} {p : BitVec 64} {k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : bs.length ≤ 2 ^ 64) (hk : 8 * k + 8 ≤ bs.length)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * k)) = some (vkDecU64At bs (8 * k)) := by
  let off := 8 * k
  let b1 := bs.take off; let b2 := (bs.drop off).take 8; let b3 := bs.drop (off + 8)
  have hoffLe : off ≤ bs.length := by omega
  have hl1 : b1.length = off := by rw [List.length_take]; exact Nat.min_eq_left hoffLe
  have hl2 : b2.length = 8 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hl3 : b3.length = bs.length - (off + 8) := List.length_drop
  have h23 : b2.length + b3.length = bs.length - off := by omega
  have h123 : b1.length + (b2 ++ b3).length = bs.length := by rw [List.length_append]; omega
  have hdrop : bs.drop off = b2 ++ b3 := by
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using (List.take_append_drop 8 (bs.drop off)).symm
  have hcat : bs = b1 ++ (b2 ++ b3) := by rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (h123.symm ▸ hl)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off)
    (h23.symm ▸ Nat.le_trans (Nat.sub_le _ _) hl)
  rw [← hcat, hl1, hsep2, vk_eq_At_8_eq_cell64 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  exact loadVal_cell64 (fperm% hm : (cell64 (p + BitVec.ofNat 64 off) (vkDecW64 b2) ⋆ _) m)

private theorem vk_at_load32 {bs : List UInt8} {p : BitVec 64} {k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : bs.length ≤ 2 ^ 64) (hk : 4 * k + 4 ≤ bs.length)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i32 (p + BitVec.ofNat 64 (4 * k)) =
      some (BitVec.ofNat 32 (vkDecU32At bs (4 * k))) := by
  let off := 4 * k
  let b1 := bs.take off; let b2 := (bs.drop off).take 4; let b3 := bs.drop (off + 4)
  have hoffLe : off ≤ bs.length := by omega
  have hl1 : b1.length = off := by rw [List.length_take]; exact Nat.min_eq_left hoffLe
  have hl2 : b2.length = 4 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hl3 : b3.length = bs.length - (off + 4) := List.length_drop
  have h23 : b2.length + b3.length = bs.length - off := by omega
  have h123 : b1.length + (b2 ++ b3).length = bs.length := by rw [List.length_append]; omega
  have hdrop : bs.drop off = b2 ++ b3 := by
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using (List.take_append_drop 4 (bs.drop off)).symm
  have hcat : bs = b1 ++ (b2 ++ b3) := by rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (h123.symm ▸ hl)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off)
    (h23.symm ▸ Nat.le_trans (Nat.sub_le _ _) hl)
  rw [← hcat, hl1, hsep2, vk_eq_At_4_eq_cell32 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  have hOf : BitVec.ofNat 32 (vkDecU32At bs off) = vkDecW32 b2 := by
    unfold vkDecU32At; apply BitVec.eq_of_toNat_eq; simp [b2]
  rw [hOf]
  exact loadVal_cell (t := i32) (by decide)
    (fperm% hm : (cell (t := i32) (p + BitVec.ofNat 64 off) (vkDecW32 b2) ⋆ _) m)

private theorem vk_bv64_toInt_inI64 (x : BitVec 64) : vkabInI64 x.toInt := by
  unfold vkabInI64; exact ⟨x.le_toInt, x.toInt_lt⟩

private theorem vk_bv64_ofInt_toInt (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

private theorem vk_bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem vk_decodeVkabSurf_roAt {bs : List UInt8} {s : VkabSurfModel} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hDec : decodeVkabSurf? bs = some s)
    (hm : (Eq (bs.At p) ⋆ R) m) : VkabSurfRoAt p s m := by
  unfold decodeVkabSurf? at hDec
  split at hDec
  · rename_i hLenB
    have hLen : bs.length = 128 := beq_iff_eq.mp hLenB
    injection hDec with hs; subst hs
    have h64 := fun (k : Nat) (hk : 8 * k + 8 ≤ 128) =>
      vk_at_load64 (k := k) (by omega) (by omega) hm
    have h32 := fun (k : Nat) (hk : 4 * k + 4 ≤ 128) =>
      vk_at_load32 (k := k) (by omega) (by omega) hm
    refine ⟨⟨(vkDecW32 _).isLt, (vkDecW32 _).isLt, (vkDecU64At bs 8).isLt,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _⟩,
      by simpa using h32 0 (by decide), by simpa using h32 1 (by decide),
      by simpa [vk_bv64_ofNat_toNat] using h64 1 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 2 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 3 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 4 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 5 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 6 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 7 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 8 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 9 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 10 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 11 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 12 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 13 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 14 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 15 (by decide)⟩
  · cases hDec

private theorem vk_decodeStepV3Frame_at {bs : List UInt8} {fr : StepV3FrameModel} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hDec : decodeStepV3Frame? bs = some fr)
    (hm : (Eq (bs.At p) ⋆ R) m) : StepV3FrameAt p fr m := by
  unfold decodeStepV3Frame? at hDec
  split at hDec
  · rename_i hLenB
    have hLen : bs.length = 72 := beq_iff_eq.mp hLenB
    injection hDec with hf; subst hf
    have h64 := fun (k : Nat) (hk : 8 * k + 8 ≤ 72) =>
      vk_at_load64 (k := k) (by omega) (by omega) hm
    have hAdd := fun (a b : Nat) => show p + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      p + BitVec.ofNat 64 (a + b) by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm
    refine ⟨⟨vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
        by simpa [vk_bv64_ofInt_toInt] using h64 0 (by decide),
        by simpa [vk_bv64_ofInt_toInt] using h64 1 (by decide),
        by simpa [vk_bv64_ofInt_toInt] using h64 2 (by decide)⟩,
      ⟨vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
        by simpa [vk_bv64_ofInt_toInt] using h64 3 (by decide),
        by simpa [hAdd, vk_bv64_ofInt_toInt] using h64 4 (by decide),
        by simpa [hAdd, vk_bv64_ofInt_toInt] using h64 5 (by decide)⟩,
      ⟨vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
        by simpa [vk_bv64_ofInt_toInt] using h64 6 (by decide),
        by simpa [hAdd, vk_bv64_ofInt_toInt] using h64 7 (by decide),
        by simpa [hAdd, vk_bv64_ofInt_toInt] using h64 8 (by decide)⟩⟩
  · cases hDec

private theorem vk_decodeVkCad3dSurf_roAt {bs : List UInt8} {s : VkabSurfModel} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hDec : decodeVkabSurf? bs = some s)
    (hm : (Eq (bs.At p) ⋆ R) m) : VkCad3dSurfRoAt p s m := by
  exact vk_decodeVkabSurf_roAt hDec hm

private theorem vk_decodeVkSsiSurf_roAt {bs : List UInt8} {s : VkSsiSurfModel} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hDec : decodeVkSsiSurf? bs = some s)
    (hm : (Eq (bs.At p) ⋆ R) m) : VkSsiSurfRoAt p s m := by
  unfold decodeVkSsiSurf? at hDec
  split at hDec
  · rename_i hLenB
    have hLen : bs.length = 128 := beq_iff_eq.mp hLenB
    injection hDec with hs; subst hs
    have h64 := fun (k : Nat) (hk : 8 * k + 8 ≤ 128) =>
      vk_at_load64 (k := k) (by omega) (by omega) hm
    have h32 := fun (k : Nat) (hk : 4 * k + 4 ≤ 128) =>
      vk_at_load32 (k := k) (by omega) (by omega) hm
    refine ⟨(vkDecW32 _).isLt, (vkDecW32 _).isLt, (vkDecU64At bs 8).isLt,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      vk_bv64_toInt_inI64 _, vk_bv64_toInt_inI64 _,
      by simpa using h32 0 (by decide), by simpa using h32 1 (by decide),
      by simpa [vk_bv64_ofNat_toNat] using h64 1 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 2 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 3 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 4 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 5 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 6 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 7 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 8 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 9 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 10 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 11 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 12 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 13 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 14 (by decide),
      by simpa [vk_bv64_ofInt_toInt] using h64 15 (by decide)⟩
  · cases hDec

private theorem vk_decodeU64List_roArrayAt {bs : List UInt8} {limbs : List Nat} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hLt : limbs.length < 2 ^ 60)
    (hDec : decodeU64List? bs = some limbs) (hm : (Eq (bs.At p) ⋆ R) m) :
    VkAlgU64RoArrayAt p limbs m := by
  unfold decodeU64List? at hDec
  split at hDec
  · rename_i hModB
    have hMod : bs.length % 8 = 0 := beq_iff_eq.mp hModB
    injection hDec with hl; subst hl
    have hDivLt : bs.length / 8 < 2 ^ 60 := by simpa using hLt
    have hBound : bs.length ≤ 2 ^ 64 := by omega
    refine ⟨hLt, fun i hi => ?_⟩
    have hi' : i < bs.length / 8 := by simpa using hi
    have hLd := vk_at_load64 (k := i) hBound (by omega) hm
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨(vkDecU64At bs (8 * i)).isLt, by simpa [vk_bv64_ofNat_toNat] using hLd⟩
  · cases hDec

private theorem vk_algNumWf_of_bool {limbs : List Nat} {off len : Nat}
    (hb : vkAlgNumWfB limbs off len = true) :
    VkAlgNumWf limbs ⟨off, len, 0, 0⟩ := by
  unfold vkAlgNumWfB at hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hb
  refine ⟨hb.1.1.1, hb.1.1.2, Nat.zero_le _, fun _ => rfl, fun k hk => hb.1.2 k hk, fun hpos => ?_⟩
  dsimp only at hpos
  rcases hb.2 with h0 | hgt
  · omega
  · exact hgt

/-! ## 3. Unit Environment Lookup & `QbeCallSpec` Contracts (For Dual-Arch `Real.lift`) -/

private theorem vkAb_specs_nodup : (vkabSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkabSpecs.map SpecEntry.name = brepVKernelAnalyticBoolMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelAnalyticBoolSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelAnalyticBoolMod_ok.nodup).1

private theorem vkAb_env_has {e : SpecEntry} (hmem : e ∈ vkabSpecs) (hnoex : e.noExit = false) :
    brepVKernelAnalyticBoolEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkAb_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkAb_fn_wp {f : Fn} (hf : f ∈ brepVKernelAnalyticBoolMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelAnalyticBoolEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelAnalyticBoolEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelAnalyticBoolMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkStepV3_specs_nodup : (brepStepExportV3Specs.map SpecEntry.name).Nodup := by
  have h1 : brepStepExportV3Specs.map SpecEntry.name = brepStepExportV3Mod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepStepExportV3Specs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepStepExportV3Mod_ok.nodup).1

private theorem vkStepV3_env_has {e : SpecEntry} (hmem : e ∈ brepStepExportV3Specs)
    (hnoex : e.noExit = false) : brepStepExportV3Env.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkStepV3_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkStepV3_fn_wp {f : Fn} (hf : f ∈ brepStepExportV3Mod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepStepExportV3Env f.name f.as f.rs xs m Q X) :
    Func.wp brepStepExportV3Env f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepStepExportV3Mod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkPoly_specs_nodup : (brepVKernelPolySpecs.map SpecEntry.name).Nodup := by
  have h1 : brepVKernelPolySpecs.map SpecEntry.name = brepVKernelPolyMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelPolySpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelPolyMod_ok.nodup).1

private theorem vkPoly_env_has {e : SpecEntry} (hmem : e ∈ brepVKernelPolySpecs)
    (hnoex : e.noExit = false) : brepVKernelPolyEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkPoly_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkPoly_fn_wp {f : Fn} (hf : f ∈ brepVKernelPolyMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelPolyEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelPolyEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelPolyMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkCad3d_specs_nodup : (vkCad3dSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkCad3dSpecs.map SpecEntry.name = brepVKernelCad3DMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelCad3DSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelCad3DMod_ok.nodup).1

private theorem vkCad3d_env_has {e : SpecEntry} (hmem : e ∈ vkCad3dSpecs)
    (hnoex : e.noExit = false) : brepVKernelCad3DEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkCad3d_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkCad3d_fn_wp {f : Fn} (hf : f ∈ brepVKernelCad3DMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelCad3DEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelCad3DEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelCad3DMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkAlg_specs_nodup : (brepVKernelAlgSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepVKernelAlgSpecs.map SpecEntry.name = brepVKernelAlgMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelAlgSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelAlgMod_ok.nodup).1

private theorem vkAlg_env_has {e : SpecEntry} (hmem : e ∈ brepVKernelAlgSpecs)
    (hnoex : e.noExit = false) : brepVKernelAlgEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkAlg_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkSsi_specs_nodup : (brepVKernelCurvedSsiSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepVKernelCurvedSsiSpecs.map SpecEntry.name =
      brepVKernelCurvedSsiMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelCurvedSsiSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelCurvedSsiMod_ok.nodup).1

private theorem vkSsi_env_has {e : SpecEntry} (hmem : e ∈ brepVKernelCurvedSsiSpecs)
    (hnoex : e.noExit = false) : brepVKernelCurvedSsiEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkSsi_specs_nodup).has_of_noExit_false hmem hnoex

@[expose] public section

def vkOneRoPtrAbi : NativeAbi := NativeAbi.ofBufArgs #[.roPtr]
abbrev vkAbCheckSurfAbi : NativeAbi := vkOneRoPtrAbi
def vkAbCheckSurfDom : NativeDom :=
  vkAbCheckSurfAbi.guardDom fun ins =>
    nativeArenaDom vkAbCheckSurfAbi maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeVkabSurf?).isSome
def vkAbCheckSurfPost : NativePost := fun ins obs =>
  ∃ s : VkabSurfModel, ins[0]?.bind decodeVkabSurf? = some s ∧
    (obs.rc = 1#64 ∨ obs.rc = 3#64) ∧ (obs.rc = 1#64 → VkabSurfValid s)

def vkAbEvalSurfSignAbi (px py pz inw : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val px, .val py, .val pz, .val inw]
def vkAbEvalSurfSignDom (px py pz inw : UInt64) : NativeDom :=
  (vkAbEvalSurfSignAbi px py pz inw).guardDom fun ins =>
    nativeArenaDom (vkAbEvalSurfSignAbi px py pz inw) maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeVkabSurf?).isSome
def vkAbEvalSurfSignPost (px py pz inw : UInt64) : NativePost := fun ins obs =>
  ∃ s : VkabSurfModel, ins[0]?.bind decodeVkabSurf? = some s ∧
    let ok := inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
      vkabInCoord px.toBitVec.toInt ∧ vkabInCoord py.toBitVec.toInt ∧
      vkabInCoord pz.toBitVec.toInt
    (obs.rc ≠ BitVec.ofInt 64 vkabEvalErr →
      ok ∧
      let sg := vkabSurfEvalSign s px.toBitVec.toInt py.toBitVec.toInt
        pz.toBitVec.toInt inw.toNat
      let p : Pt3 := (CReal.ofRat (px.toBitVec.toInt : Rat),
        CReal.ofRat (py.toBitVec.toInt : Rat), CReal.ofRat (pz.toBitVec.toInt : Rat))
      obs.rc = BitVec.ofInt 64 sg ∧
      (sg = -1 → vkabSurfHalfSet3 s inw.toNat p ∧ vkabSurfEvalReal s p ≠ 0) ∧
      (sg = 0 → vkabSurfEvalReal s p = 0) ∧
      (sg = 1 → ¬ vkabSurfHalfSet3 s inw.toNat p)) ∧
    (¬ ok → obs.rc = BitVec.ofInt 64 vkabEvalErr)

abbrev vkStepV3CheckAx2Abi : NativeAbi := vkOneRoPtrAbi
def vkStepV3CheckAx2Dom : NativeDom :=
  vkStepV3CheckAx2Abi.guardDom fun ins =>
    nativeArenaDom vkStepV3CheckAx2Abi maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeStepV3Frame?).isSome
def vkStepV3CheckAx2Post : NativePost := fun ins obs =>
  ∃ fr : StepV3FrameModel, ins[0]?.bind decodeStepV3Frame? = some fr ∧
    (obs.rc = 1#64 ∨ obs.rc = 0#64) ∧ (obs.rc = 1#64 ↔ StepV3FrameValid fr)

def vkPolyGcdU64Abi (a b : UInt64) : NativeAbi := NativeAbi.imms #[a, b]
def vkPolyGcdU64Dom (a b : UInt64) : NativeDom :=
  nativeArenaDom (vkPolyGcdU64Abi a b) maxNativeArenaBytes
def vkPolyGcdU64Post (a b : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat)

def vkPolyOrient2dAbi (au av bu bv cu cv : UInt64) : NativeAbi :=
  NativeAbi.imms #[au, av, bu, bv, cu, cv]
def vkPolyOrient2dDom (au av bu bv cu cv : UInt64) : NativeDom :=
  nativeArenaDom (vkPolyOrient2dAbi au av bu bv cu cv) maxNativeArenaBytes
def vkPolyOrient2dPost (au av bu bv cu cv : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofInt 64 (vkPolyOrient2d
    ⟨au.toBitVec.toInt, av.toBitVec.toInt⟩
    ⟨bu.toBitVec.toInt, bv.toBitVec.toInt⟩
    ⟨cu.toBitVec.toInt, cv.toBitVec.toInt⟩)

def vkCad3dEvalSurfSignQAbi (px py pz q inw : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val px, .val py, .val pz, .val q, .val inw]
def vkCad3dEvalSurfSignQDom (px py pz q inw : UInt64) : NativeDom :=
  (vkCad3dEvalSurfSignQAbi px py pz q inw).guardDom fun ins =>
    nativeArenaDom (vkCad3dEvalSurfSignQAbi px py pz q inw) maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeVkabSurf?).isSome
def vkCad3dEvalSurfSignQPost (px py pz q inw : UInt64) : NativePost := fun ins obs =>
  ∃ s : VkabSurfModel, ins[0]?.bind decodeVkabSurf? = some s ∧
    let ok := 1 ≤ q.toNat ∧ q.toNat ≤ vkCad3dMaxQ ∧ inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
      vkCad3dInScaledQ q.toNat px.toBitVec.toInt ∧
      vkCad3dInScaledQ q.toNat py.toBitVec.toInt ∧
      vkCad3dInScaledQ q.toNat pz.toBitVec.toInt
    (obs.rc ≠ BitVec.ofInt 64 vkCad3dEvalErr →
      ok ∧
      let sg := vkCad3dSurfEvalSignQ s px.toBitVec.toInt py.toBitVec.toInt
        pz.toBitVec.toInt q.toNat inw.toNat
      let pt : VkCad3dRatPt3Model :=
        ⟨px.toBitVec.toInt, py.toBitVec.toInt, pz.toBitVec.toInt, q.toNat⟩
      let vR := vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt)
      let vI := vkCad3dSurfEvalRawQ s px.toBitVec.toInt py.toBitVec.toInt pz.toBitVec.toInt q.toNat
      obs.rc = BitVec.ofInt 64 sg ∧
      (vI < 0 ↔ vR < (0 : CReal)) ∧ (vI = 0 ↔ vR = (0 : CReal)) ∧ (0 < vI ↔ (0 : CReal) < vR)) ∧
    (¬ ok → obs.rc = BitVec.ofInt 64 vkCad3dEvalErr)

def vkCad3dCmpMul128Abi (a b c d : UInt64) : NativeAbi := NativeAbi.imms #[a, b, c, d]
def vkCad3dCmpMul128Dom (a b c d : UInt64) : NativeDom :=
  nativeArenaDom (vkCad3dCmpMul128Abi a b c d) maxNativeArenaBytes
def vkCad3dCmpMul128Post (a b c d : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofInt 64 (vkCad3dCmpMul128
    a.toBitVec.toInt b.toBitVec.toInt c.toBitVec.toInt d.toBitVec.toInt)

abbrev vkAlgBiGcdU64Abi (a b : UInt64) : NativeAbi := vkPolyGcdU64Abi a b
def vkAlgBiGcdU64Dom (a b : UInt64) : NativeDom :=
  nativeArenaDom (vkAlgBiGcdU64Abi a b) maxNativeArenaBytes
def vkAlgBiGcdU64Post (a b : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

abbrev vkAlgBiCmpMagAbi (offA lenA offB lenB : UInt64) : NativeAbi :=
  vkAbEvalSurfSignAbi offA lenA offB lenB
def vkAlgBiCmpMagDom (offA lenA offB lenB : UInt64) : NativeDom :=
  (vkAlgBiCmpMagAbi offA lenA offB lenB).guardDom fun ins =>
    nativeArenaDom (vkAlgBiCmpMagAbi offA lenA offB lenB) maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeU64List?).any fun limbs =>
      decide (limbs.length < 2 ^ 60) &&
      vkAlgNumWfB limbs offA.toNat lenA.toNat && vkAlgNumWfB limbs offB.toNat lenB.toNat
def vkAlgBiCmpMagPost (offA lenA offB lenB : UInt64) : NativePost := fun ins obs =>
  ∃ limbs : List Nat, ins[0]?.bind decodeU64List? = some limbs ∧
    let va := vkAlgLimbsVal (vkAlgNumSlice limbs ⟨offA.toNat, lenA.toNat, 0, 0⟩)
    let vb := vkAlgLimbsVal (vkAlgNumSlice limbs ⟨offB.toNat, lenB.toNat, 0, 0⟩)
    obs.rc = BitVec.ofInt 64 (vkAlgIntSign ((va : Int) - (vb : Int)))

abbrev vkSsiCheckSurfAbi : NativeAbi := vkOneRoPtrAbi
def vkSsiCheckSurfDom : NativeDom :=
  vkSsiCheckSurfAbi.guardDom fun ins =>
    nativeArenaDom vkSsiCheckSurfAbi maxNativeArenaBytes ins &&
    (ins[0]?.bind decodeVkSsiSurf?).isSome
def vkSsiCheckSurfPost : NativePost := fun ins obs =>
  ∃ s : VkSsiSurfModel, ins[0]?.bind decodeVkSsiSurf? = some s ∧
    (obs.rc = 1#64 ∨ obs.rc = 3#64) ∧ (obs.rc = 1#64 → VkSsiSurfValid s)

abbrev vkSsiAngleLtAbi (tx1 ty1 k1 tx2 ty2 k2 : UInt64) : NativeAbi :=
  vkPolyOrient2dAbi tx1 ty1 k1 tx2 ty2 k2
def vkSsiAngleLtDom (tx1 ty1 k1 tx2 ty2 k2 : UInt64) : NativeDom :=
  nativeArenaDom (vkSsiAngleLtAbi tx1 ty1 k1 tx2 ty2 k2) maxNativeArenaBytes
def vkSsiAngleLtPost (tx1 ty1 k1 tx2 ty2 k2 : UInt64) : NativePost := fun _ obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (vkSsiTanOk tx1.toBitVec.toInt ∧ vkSsiTanOk ty1.toBitVec.toInt ∧
   vkSsiTanOk k1.toBitVec.toInt ∧ vkSsiTanOk tx2.toBitVec.toInt ∧
   vkSsiTanOk ty2.toBitVec.toInt ∧ vkSsiTanOk k2.toBitVec.toInt →
   (obs.rc = 1#64 ↔
     vkSsiAngleLt tx1.toBitVec.toInt ty1.toBitVec.toInt k1.toBitVec.toInt
       tx2.toBitVec.toInt ty2.toBitVec.toInt k2.toBitVec.toInt) ∧
   (obs.rc = 1#64 ↔
     dcel2dAngleLt
       ⟨0, 0, 0, 0, tx1.toBitVec.toInt, ty1.toBitVec.toInt, k1.toBitVec.toInt, 0⟩
       ⟨0, 0, 0, 0, tx2.toBitVec.toInt, ty2.toBitVec.toInt, k2.toBitVec.toInt, 0⟩))

end

private theorem vk_arena_one_ro {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (hLen : 0 < ins.size) (hin : ArenaMatchesInputs inBufs ins)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 rest, inBufs = (p0, ins[0]) :: rest ∧
      (Eq (ins[0].At p0) ⋆ (arenaMem rest ⋆ arenaMem scrBufs)) m := by
  rcases hin with ⟨hIL, hIE⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, rest⟩
  · simp at hIL; omega
  · have hb0 : b0 = ins[0] := hIE 0 hLen
    subst hb0
    dsimp only [arenaMem] at hm
    exact ⟨p0, rest, rfl, by fperm hm⟩

public section

/-- 1. Arch-free `QbeCallSpec` for `brep_vkab_check_surf` (`NativeBRepVKernelAnalyticBool`). -/
theorem vkAbCheckSurf_callSpec :
    QbeCallSpec brepVKernelAnalyticBoolUnit "brep_vkab_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfDom vkAbCheckSurfPost := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkab_check_surf, by
        simp [brepVKernelAnalyticBoolUnit, brepVKernelAnalyticBoolMod,
          brepVKernelAnalyticBool_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkabSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vk_decodeVkabSurf_roAt hDec0 hAt
  have hHas : brepVKernelAnalyticBoolEnv.Has "brep_vkab_check_surf" vkabCheckSurfSpec :=
    vkAb_env_has (e := ⟨"brep_vkab_check_surf", [i64], [i64], vkabCheckSurfSpec, false⟩)
      (by simp [vkabSpecs]) rfl
  simp only [nativeArgs, vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hp0 : p0 = 0#64
  · exact hHas (p0, ()) m _ _ (Or.inl ⟨hp0, ⟨#[], ArenaReadsOuts.empty, s, hs, Or.inr rfl,
      fun h => by cases h⟩⟩)
  · exact hHas (p0, ()) m _ _ (Or.inr ⟨hp0, s, hRo, fun rc hRng hIff =>
      ⟨#[], ArenaReadsOuts.empty, s, hs, hRng, hIff.mp⟩⟩)

/-- 2. Arch-free `QbeCallSpec` for `brep_vkab_eval_surf_sign`. -/
theorem vkAbEvalSurfSign_callSpec (px py pz inw : UInt64) :
    QbeCallSpec brepVKernelAnalyticBoolUnit "brep_vkab_eval_surf_sign"
      (vkAbEvalSurfSignAbi px py pz inw) (vkAbEvalSurfSignDom px py pz inw)
      (vkAbEvalSurfSignPost px py pz inw) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkab_eval_surf_sign, by
        simp [brepVKernelAnalyticBoolUnit, brepVKernelAnalyticBoolMod,
          brepVKernelAnalyticBool_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkAbEvalSurfSignAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkabSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vk_decodeVkabSurf_roAt hDec0 hAt
  have hHas : brepVKernelAnalyticBoolEnv.Has "brep_vkab_eval_surf_sign" vkabEvalSurfSignSpec :=
    vkAb_env_has (e := ⟨"brep_vkab_eval_surf_sign", [i64, i64, i64, i64, i64], [i64],
      vkabEvalSurfSignSpec, false⟩) (by simp [vkabSpecs]) rfl
  simp only [nativeArgs, vkAbEvalSurfSignAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hp0 : p0 = 0#64
  · exact hHas (p0, px.toBitVec, py.toBitVec, pz.toBitVec, inw.toBitVec, ()) m _ _
      (Or.inl ⟨hp0, ⟨#[], ArenaReadsOuts.empty, s, hs, fun h => absurd rfl h, fun _ => rfl⟩⟩)
  · exact hHas (p0, px.toBitVec, py.toBitVec, pz.toBitVec, inw.toBitVec, ()) m _ _
      (Or.inr ⟨hp0, s, hRo, fun r hOk hNo =>
        ⟨#[], ArenaReadsOuts.empty, s, hs, fun hNe => by
          by_cases hC : inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
              vkabInCoord px.toBitVec.toInt ∧ vkabInCoord py.toBitVec.toInt ∧
              vkabInCoord pz.toBitVec.toInt
          · have hSet := vkab_surf_eval_sign_exact_set3 s px.toBitVec.toInt py.toBitVec.toInt
              pz.toBitVec.toInt inw.toNat hC.1
            exact ⟨hC, hOk hC, hSet.1, hSet.2.1, hSet.2.2⟩
          · exact absurd (hNo hC) hNe, hNo⟩⟩)

/-- 3. Arch-free `QbeCallSpec` for `brep_stepv3_check_ax2` (`NativeBRepStepExportV3`). -/
theorem vkStepV3CheckAx2_callSpec :
    QbeCallSpec brepStepExportV3Unit "brep_stepv3_check_ax2"
      vkStepV3CheckAx2Abi vkStepV3CheckAx2Dom vkStepV3CheckAx2Post := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_stepv3_check_ax2, by
        simp [brepStepExportV3Unit, brepStepExportV3Mod, brepStepExportV3_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkStepV3CheckAx2Abi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeStepV3Frame? ins[0] = some fr := by
    simpa [Array.getElem?_eq_getElem h0lt] using hfr
  have hFr := vk_decodeStepV3Frame_at hDec0 hAt
  have hHas : brepStepExportV3Env.Has "brep_stepv3_check_ax2" brepStepV3CheckAx2Spec :=
    vkStepV3_env_has (e := ⟨"brep_stepv3_check_ax2", [i64], [i64], brepStepV3CheckAx2Spec, false⟩)
      (by simp [brepStepExportV3Specs]) rfl
  simp only [nativeArgs, vkStepV3CheckAx2Abi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  exact hHas (p0, ()) m _ _ ⟨fr, hFr, fun rc hRng h1 h0 =>
    ⟨#[], ArenaReadsOuts.empty, fr, hfr, hRng, ⟨h1, fun hv => by
      rcases hRng with rfl | rfl
      · rfl
      · exact absurd hv (h0 rfl)⟩⟩⟩

/-- 4. Arch-free `QbeCallSpec` for `brep_vk_gcd_u64` (`NativeBRepVKernelPoly`). -/
theorem vkPolyGcdU64_callSpec (a b : UInt64) :
    QbeCallSpec brepVKernelPolyUnit "brep_vk_gcd_u64"
      (vkPolyGcdU64Abi a b) (vkPolyGcdU64Dom a b) (vkPolyGcdU64Post a b) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vk_gcd_u64, by
        simp [brepVKernelPolyUnit, brepVKernelPolyMod, brepVKernelPoly_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelPolyEnv.Has "brep_vk_gcd_u64" brepVkGcdU64Spec :=
    vkPoly_env_has (e := ⟨"brep_vk_gcd_u64", [i64, i64], [i64], brepVkGcdU64Spec, false⟩)
      (by simp [brepVKernelPolySpecs]) rfl
  exact hHas (a.toBitVec, b.toBitVec, ()) m _ _ ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- 5. Arch-free `QbeCallSpec` for `brep_vk_orient2d` (`NativeBRepVKernelPoly`). -/
theorem vkPolyOrient2d_callSpec (au av bu bv cu cv : UInt64) :
    QbeCallSpec brepVKernelPolyUnit "brep_vk_orient2d"
      (vkPolyOrient2dAbi au av bu bv cu cv) (vkPolyOrient2dDom au av bu bv cu cv)
      (vkPolyOrient2dPost au av bu bv cu cv) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vk_orient2d, by
        simp [brepVKernelPolyUnit, brepVKernelPolyMod, brepVKernelPoly_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelPolyEnv.Has "brep_vk_orient2d" brepVkOrient2dSpec :=
    vkPoly_env_has (e := ⟨"brep_vk_orient2d", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkOrient2dSpec, false⟩) (by simp [brepVKernelPolySpecs]) rfl
  exact hHas (au.toBitVec, av.toBitVec, bu.toBitVec, bv.toBitVec, cu.toBitVec, cv.toBitVec, ())
    m _ _ ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- 6. Arch-free `QbeCallSpec` for `brep_vkcad3d_check_surf` (`NativeBRepVKernelCad3D`). -/
theorem vkCad3dCheckSurf_callSpec :
    QbeCallSpec brepVKernelCad3DUnit "brep_vkcad3d_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfDom vkAbCheckSurfPost := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcad3d_check_surf, by
        simp [brepVKernelCad3DUnit, brepVKernelCad3DMod, brepVKernelCad3D_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkabSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vk_decodeVkCad3dSurf_roAt hDec0 hAt
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_check_surf" vkCad3dCheckSurfSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_check_surf", [i64], [i64], vkCad3dCheckSurfSpec, false⟩)
      (by simp [vkCad3dSpecs]) rfl
  simp only [nativeArgs, vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hp0 : p0 = 0#64
  · exact hHas (p0, ()) m _ _ (Or.inl ⟨hp0, ⟨#[], ArenaReadsOuts.empty, s, hs, Or.inr rfl,
      fun h => by cases h⟩⟩)
  · exact hHas (p0, ()) m _ _ (Or.inr ⟨hp0, s, hRo, fun rc hRng hIff =>
      ⟨#[], ArenaReadsOuts.empty, s, hs, hRng, hIff.mp⟩⟩)

/-- 7. Arch-free `QbeCallSpec` for `brep_vkcad3d_eval_surf_sign_q` (`NativeBRepVKernelCad3D`). -/
theorem vkCad3dEvalSurfSignQ_callSpec (px py pz q inw : UInt64) :
    QbeCallSpec brepVKernelCad3DUnit "brep_vkcad3d_eval_surf_sign_q"
      (vkCad3dEvalSurfSignQAbi px py pz q inw) (vkCad3dEvalSurfSignQDom px py pz q inw)
      (vkCad3dEvalSurfSignQPost px py pz q inw) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcad3d_eval_surf_sign_q, by
        simp [brepVKernelCad3DUnit, brepVKernelCad3DMod, brepVKernelCad3D_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkCad3dEvalSurfSignQAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkabSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vk_decodeVkCad3dSurf_roAt hDec0 hAt
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_eval_surf_sign_q" vkCad3dEvalSurfSignQSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_eval_surf_sign_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dEvalSurfSignQSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  simp only [nativeArgs, vkCad3dEvalSurfSignQAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hBad : p0 = 0#64 ∨ q.toBitVec = 0#64 ∨ q.toBitVec.toNat > vkCad3dMaxQ ∨
      inw.toBitVec.toNat > 1
  · exact hHas (p0, px.toBitVec, py.toBitVec, pz.toBitVec, q.toBitVec, inw.toBitVec, ()) m _ _
      (Or.inl ⟨hBad, ⟨#[], ArenaReadsOuts.empty, s, hs, fun h => absurd rfl h, fun _ => rfl⟩⟩)
  · have hp0 : p0 ≠ 0#64 := fun h => hBad (Or.inl h)
    have hq0 : q.toBitVec ≠ 0#64 := fun h => hBad (Or.inr (Or.inl h))
    have hq1 : 1 ≤ q.toBitVec.toNat := by
      have hne : q.toBitVec.toNat ≠ 0 := fun h0 => hq0 (BitVec.eq_of_toNat_eq h0)
      omega
    have hqMax : q.toBitVec.toNat ≤ vkCad3dMaxQ := by
      have : ¬ q.toBitVec.toNat > vkCad3dMaxQ := fun h => hBad (Or.inr (Or.inr (Or.inl h)))
      omega
    have hinw1 : inw.toBitVec.toNat ≤ 1 := by
      have : ¬ inw.toBitVec.toNat > 1 := fun h => hBad (Or.inr (Or.inr (Or.inr h)))
      omega
    exact hHas (p0, px.toBitVec, py.toBitVec, pz.toBitVec, q.toBitVec, inw.toBitVec, ()) m _ _
      (Or.inr ⟨hp0, hq1, hqMax, hinw1, s, hRo, fun r hOk hNo =>
        ⟨#[], ArenaReadsOuts.empty, s, hs, fun hNe => by
          by_cases hC : VkabSurfValid s ∧
              vkCad3dInScaledQ q.toBitVec.toNat px.toBitVec.toInt ∧
              vkCad3dInScaledQ q.toBitVec.toNat py.toBitVec.toInt ∧
              vkCad3dInScaledQ q.toBitVec.toNat pz.toBitVec.toInt
          · have hEx := vkCad3d_surf_eval_sign_q_exact_set3 (s := s)
              (pt := ⟨px.toBitVec.toInt, py.toBitVec.toInt, pz.toBitVec.toInt, q.toNat⟩) hq1
            exact ⟨⟨hq1, hqMax, hinw1, hC⟩, hOk hC, hEx.1, hEx.2.1, hEx.2.2⟩
          · exact absurd (hNo hC) hNe,
          fun hNok => hNo fun hC => hNok ⟨hq1, hqMax, hinw1, hC⟩⟩⟩)

/-- 8. Arch-free `QbeCallSpec` for `brep_vkcad3d_cmp_mul128` (`NativeBRepVKernelCad3D`). -/
theorem vkCad3dCmpMul128_callSpec (a b c d : UInt64) :
    QbeCallSpec brepVKernelCad3DUnit "brep_vkcad3d_cmp_mul128"
      (vkCad3dCmpMul128Abi a b c d) (vkCad3dCmpMul128Dom a b c d)
      (vkCad3dCmpMul128Post a b c d) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcad3d_cmp_mul128, by
        simp [brepVKernelCad3DUnit, brepVKernelCad3DMod, brepVKernelCad3D_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_cmp_mul128" vkCad3dCmpMul128Spec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_cmp_mul128", [i64, i64, i64, i64], [i64],
      vkCad3dCmpMul128Spec, false⟩) (by simp [vkCad3dSpecs]) rfl
  exact hHas (a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec, ()) m _ _
    ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- 9. Arch-free `QbeCallSpec` for `brep_vkalg_bi_gcd_u64` (`NativeBRepVKernelAlg`). -/
theorem vkAlgBiGcdU64_callSpec (a b : UInt64) :
    QbeCallSpec brepVKernelAlgUnit "brep_vkalg_bi_gcd_u64"
      (vkAlgBiGcdU64Abi a b) (vkAlgBiGcdU64Dom a b) (vkAlgBiGcdU64Post a b) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkalg_bi_gcd_u64, by
        simp [brepVKernelAlgUnit, brepVKernelAlgMod, brepVKernelAlg_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelAlgEnv.Has "brep_vkalg_bi_gcd_u64" brepVkAlgBiGcdU64Spec :=
    vkAlg_env_has (e := ⟨"brep_vkalg_bi_gcd_u64", [i64, i64], [i64],
      brepVkAlgBiGcdU64Spec, false⟩) (by simp [brepVKernelAlgSpecs]) rfl
  exact hHas (a.toBitVec, b.toBitVec, ()) m _ _ ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- 10. Arch-free `QbeCallSpec` for `brep_vkalg_bi_cmp_mag` (`NativeBRepVKernelAlg`). -/
theorem vkAlgBiCmpMag_callSpec (offA lenA offB lenB : UInt64) :
    QbeCallSpec brepVKernelAlgUnit "brep_vkalg_bi_cmp_mag"
      (vkAlgBiCmpMagAbi offA lenA offB lenB) (vkAlgBiCmpMagDom offA lenA offB lenB)
      (vkAlgBiCmpMagPost offA lenA offB lenB) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkalg_bi_cmp_mag, by
        simp [brepVKernelAlgUnit, brepVKernelAlgMod, brepVKernelAlg_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkAlgBiCmpMagAbi, vkAbEvalSurfSignAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  have hAny := hex.2
  cases hDec : ins[0]?.bind decodeU64List? with
  | none => rw [hDec] at hAny; simp at hAny
  | some limbs =>
    rw [hDec] at hAny; simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hAny
    obtain ⟨⟨hLt60, hWfA⟩, hWfB⟩ := hAny
    have hDec0 : decodeU64List? ins[0] = some limbs := by
      simpa [Array.getElem?_eq_getElem h0lt] using hDec
    have hRo := vk_decodeU64List_roArrayAt hLt60 hDec0 hAt
    have hHas : brepVKernelAlgEnv.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec :=
      vkAlg_env_has (e := ⟨"brep_vkalg_bi_cmp_mag", [i64, i64, i64, i64, i64], [i64],
        brepVkAlgBiCmpMagSpec, false⟩) (by simp [brepVKernelAlgSpecs]) rfl
    simp only [nativeArgs, vkAlgBiCmpMagAbi, vkAbEvalSurfSignAbi, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    exact hHas (p0, offA.toBitVec, lenA.toBitVec, offB.toBitVec, lenB.toBitVec, ()) m _ _
      ⟨limbs, hRo, vk_algNumWf_of_bool hWfA, vk_algNumWf_of_bool hWfB,
        #[], ArenaReadsOuts.empty, limbs, hDec, rfl⟩

/-- 11. Arch-free `QbeCallSpec` for `brep_vkssi_check_surf` (`NativeBRepVKernelCurvedSsi`). -/
theorem vkSsiCheckSurf_callSpec :
    QbeCallSpec brepVKernelCurvedSsiUnit "brep_vkssi_check_surf"
      vkSsiCheckSurfAbi vkSsiCheckSurfDom vkSsiCheckSurfPost := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkssi_check_surf, by
        simp [brepVKernelCurvedSsiUnit, brepVKernelCurvedSsiMod, brepVKernelCurvedSsi_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkSsiCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vk_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkSsiSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vk_decodeVkSsiSurf_roAt hDec0 hAt
  have hHas : brepVKernelCurvedSsiEnv.Has "brep_vkssi_check_surf" brepVkSsiCheckSurfSpec :=
    vkSsi_env_has (e := ⟨"brep_vkssi_check_surf", [i64], [i64], brepVkSsiCheckSurfSpec, false⟩)
      (by simp [brepVKernelCurvedSsiSpecs]) rfl
  simp only [nativeArgs, vkSsiCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hp0 : p0 = 0#64
  · exact hHas (p0, ()) m _ _ (Or.inl ⟨hp0, ⟨#[], ArenaReadsOuts.empty, s, hs, Or.inr rfl,
      fun h => by cases h⟩⟩)
  · exact hHas (p0, ()) m _ _ (Or.inr ⟨hp0, s, hRo, fun rc hDisj =>
      ⟨#[], ArenaReadsOuts.empty, s, hs,
        hDisj.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
        fun h1 => hDisj.elim (fun h => h.2) (fun h => absurd (h1.symm.trans h.1) (by decide))⟩⟩)

/-- 12. Arch-free `QbeCallSpec` for `brep_vkssi_angle_lt` (`NativeBRepVKernelCurvedSsi`). -/
theorem vkSsiAngleLt_callSpec (tx1 ty1 k1 tx2 ty2 k2 : UInt64) :
    QbeCallSpec brepVKernelCurvedSsiUnit "brep_vkssi_angle_lt"
      (vkSsiAngleLtAbi tx1 ty1 k1 tx2 ty2 k2) (vkSsiAngleLtDom tx1 ty1 k1 tx2 ty2 k2)
      (vkSsiAngleLtPost tx1 ty1 k1 tx2 ty2 k2) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkssi_angle_lt, by
        simp [brepVKernelCurvedSsiUnit, brepVKernelCurvedSsiMod, brepVKernelCurvedSsi_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepVKernelCurvedSsiEnv.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec :=
    vkSsi_env_has (e := ⟨"brep_vkssi_angle_lt", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiAngleLtSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) rfl
  exact hHas (tx1.toBitVec, ty1.toBitVec, k1.toBitVec, tx2.toBitVec, ty2.toBitVec, k2.toBitVec, ())
    m _ _ fun ret hRng hOk => by
      refine ⟨#[], ArenaReadsOuts.empty, hRng, fun hTan => ?_⟩
      have hIff : ret = 1#64 ↔ vkSsiAngleLt tx1.toBitVec.toInt ty1.toBitVec.toInt
          k1.toBitVec.toInt tx2.toBitVec.toInt ty2.toBitVec.toInt k2.toBitVec.toInt := by
        rcases hOk hTan with ⟨h1, hLt⟩ | ⟨h0, hNLt⟩
        · exact ⟨fun _ => hLt, fun _ => h1⟩
        · exact ⟨fun h1 => absurd (h1.symm.trans h0) (by decide), fun hLt => absurd hLt hNLt⟩
      exact ⟨hIff, hIff.trans (vkSsiAngleLt_iff_dcel2dAngleLt
        ⟨0, 0, 0, 0, tx1.toBitVec.toInt, ty1.toBitVec.toInt, k1.toBitVec.toInt, 0⟩
        ⟨0, 0, 0, 0, tx2.toBitVec.toInt, ty2.toBitVec.toInt, k2.toBitVec.toInt, 0⟩)⟩

end

/-! ## 4. Full Arbitrary Pointer-Graph `nativeSpec` Bridges (For Dual-Arch `ByteSteps`) -/

@[expose] public section

def vkStepV3ExportNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .imm 0, .ptr 2]
def vkAbClassifyCsgNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .imm 0, .ptr 3]
def vkAbPackStepV3DescNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .imm 0, .ptr 3]
def vkPolyCheckShellWfNativeArgs : List NativeArg := [.ptr 0, .ptr 1]
def vkPolyShellSignedVol6NativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]
def vkCad3dCheckConvexContainmentNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .imm 0]
def vkCad3dCheck2dLoopSimpleNativeArgs : List NativeArg := [.ptr 0, .imm 0, .ptr 1, .imm 1, .imm 2]
def vkCad3dPromotePolyToPbtNativeArgs : List NativeArg := [.ptr 0, .ptr 1]
def vkCad3dBuildAndRegularizeNativeArgs : List NativeArg := [.ptr 0]

/-- Pointer and capacity layout for the non-CPS `brep_vkcad3d_build_and_regularize` bridge. -/
structure VkCad3dPipeLayout where
  ctxPtr  : BitVec 64
  fPtr    : BitVec 64
  lPtr    : BitVec 64
  asPtr   : BitVec 64
  riPtr   : BitVec 64
  roPtr   : BitVec 64
  smPtr   : BitVec 64
  exPtr   : BitVec 64
  aPtr    : BitVec 64
  bPtr    : BitVec 64
  basePtr : BitVec 64
  zPtr    : BitVec 64
  c3Ptr   : BitVec 64
  scrPtr  : BitVec 64
  ptPtr   : BitVec 64
  sgnPtr  : BitVec 64
  adPtr   : BitVec 64
  shPtr   : BitVec 64
  eaPtr   : BitVec 64
  esPtr   : BitVec 64
  brPtr   : BitVec 64
  scPtr   : BitVec 64
  vtPtr   : BitVec 64
  inPtr   : BitVec 64
  bfPtr   : BitVec 64
  twPtr   : BitVec 64
  bCap    : Nat
  cCap    : Nat
  sCap    : Nat
  aCap    : Nat
  shCap   : Nat
  bCapOut : Nat
  tCapOut : Nat
  deriving DecidableEq

/-- Non-NULL pointer & capacity range preconditions for `brep_vkcad3d_build_and_regularize`. -/
def VkCad3dPipePtrsOk (L : VkCad3dPipeLayout)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel)
    (exAdjs : List AtotalCadAdjModel) (exSheets : List AtotalSheetModel)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
    (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel) : Prop :=
  L.ctxPtr ≠ 0#64 ∧ L.ctxPtr + 64#64 ≠ 0#64 ∧ L.fPtr ≠ 0#64 ∧ L.lPtr ≠ 0#64 ∧
  L.asPtr ≠ 0#64 ∧ L.riPtr ≠ 0#64 ∧ L.roPtr ≠ 0#64 ∧ L.smPtr ≠ 0#64 ∧ L.aPtr ≠ 0#64 ∧
  L.bPtr ≠ 0#64 ∧ L.basePtr ≠ 0#64 ∧ L.zPtr ≠ 0#64 ∧ L.c3Ptr ≠ 0#64 ∧ L.scrPtr ≠ 0#64 ∧
  L.ptPtr ≠ 0#64 ∧ L.sgnPtr ≠ 0#64 ∧ L.sgnPtr + 8#64 ≠ 0#64 ∧
  (L.aCap > 0 → L.adPtr ≠ 0#64) ∧ (L.shCap > 0 → L.shPtr ≠ 0#64) ∧
  (exAdjs.length > 0 → L.eaPtr ≠ 0#64) ∧ (exSheets.length > 0 → L.esPtr ≠ 0#64) ∧
  (branches.length > 0 → L.brPtr ≠ 0#64) ∧ (sectors.length > 0 → L.scPtr ≠ 0#64) ∧
  (verts.length > 0 → L.vtPtr ≠ 0#64) ∧ (incids.length > 0 → L.inPtr ≠ 0#64) ∧
  (L.bCapOut > 0 → L.bfPtr ≠ 0#64) ∧ (L.tCapOut > 0 → L.twPtr ≠ 0#64) ∧
  zStacks.length = (vkCad3dBuildBase2D fibers).1.length ∧
  fibers.length < 2 ^ 64 ∧ L.bCap < 2 ^ 58 ∧ L.cCap < 2 ^ 57 ∧ L.sCap < 2 ^ 64 ∧
  L.aCap < 2 ^ 58 ∧ L.shCap < 2 ^ 58 ∧ L.bCapOut < 2 ^ 58 ∧ L.tCapOut < 2 ^ 58 ∧
  exAdjs.length < 2 ^ 58 ∧ exSheets.length < 2 ^ 58 ∧ branches.length < 2 ^ 58 ∧
  sectors.length < 2 ^ 56 ∧ verts.length < 2 ^ 58 ∧ incids.length < 2 ^ 58

/-- Read-only input tables (solids, fibers, z-stacks, extras, branches/sectors/stars) for CAD3D. -/
def VkCad3dPipeRoAt (L : VkCad3dPipeLayout)
    (solA solB : VkabSolidDescModel) (fibers : List VkCad3dFiber2DInModel)
    (zStacks : List VkCad3dZStackInModel) (exAdjs : List AtotalCadAdjModel)
    (exSheets : List AtotalSheetModel) (branches : List AtotalBranchModel)
    (sectors : List AtotalJetSectorModel) (verts : List AtotalVertStarModel)
    (incids : List AtotalVertIncidModel) (m : Mem 64) : Prop :=
  VkCad3dSolidDescRoAt L.aPtr solA m ∧ VkCad3dSolidDescRoAt L.bPtr solB m ∧
  (∀ (f : Nat) (hf : f < fibers.length),
    VkCad3dFiber2DRoAt (L.fPtr + BitVec.ofNat 64 (32 * f)) (fibers[f]'hf) m) ∧
  (∀ (i : Nat) (hi : i < zStacks.length),
    VkCad3dZStackRoAt (L.zPtr + BitVec.ofNat 64 (16 * i)) (zStacks[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < exAdjs.length),
    VkCad3dAdjRoAt (L.eaPtr + BitVec.ofNat 64 (32 * i)) (exAdjs[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < exSheets.length),
    VkCad3dSheetRoAt (L.esPtr + BitVec.ofNat 64 (32 * i)) (exSheets[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < branches.length),
    VkCad3dBranchRoAt (L.brPtr + BitVec.ofNat 64 (32 * i)) (branches[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sectors.length),
    VkCad3dJetSectorRoAt (L.scPtr + BitVec.ofNat 64 (128 * i)) (sectors[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < verts.length),
    VkCad3dVertStarRoAt (L.vtPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < incids.length),
    VkCad3dVertIncidRoAt (L.inPtr + BitVec.ofNat 64 (32 * i)) (incids[i]'hi) m)

/-- Owned mutable pipeline headers and scratch/output buffers for `ev_buf = NULL` Stage 2→4. -/
def VkCad3dPipeMutPre (L : VkCad3dPipeLayout)
    (nF nEa nEs nBr nSc nVt nIn op : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (oldSm : BitVec 64)
      (nb0 nc0 padP nbL llL padL na0 ns0 p0A p1A nbO ntO nkO padR : Nat),
      (VkCad3dPipelineCtxHdrAt L.ctxPtr L.fPtr L.lPtr L.asPtr L.riPtr L.roPtr L.smPtr 0#64
         L.exPtr nF L.bCap nb0 nc0 op 0 vkCad3dCtxActive padP ⋆
       VkCad3dLiftCtxHdrAt L.lPtr L.aPtr L.bPtr L.basePtr oldSm L.zPtr L.c3Ptr L.scrPtr
         L.ptPtr L.sgnPtr nbL L.cCap L.sCap llL padL ⋆
       VkCad3dBaseCell2DSlots L.basePtr L.bCap ⋆
       VkCad3dBaseSample2DSlots L.smPtr L.bCap ⋆
       VkCad3dCell3Slots L.c3Ptr L.cCap ⋆
       VkCad3dWord64Slots L.scrPtr L.sCap ⋆
       VkCad3dRatPt3Slot L.ptPtr ⋆
       VkCad3dWord64Slots L.sgnPtr 2 ⋆
       VkCad3dAdjSheetOutHdrAt L.asPtr L.adPtr L.shPtr L.eaPtr L.esPtr
         L.aCap na0 L.shCap ns0 nEa nEs p0A p1A ⋆
       VkCad3dAdjSlots L.adPtr L.aCap ⋆
       VkCad3dU32x8Slots L.shPtr L.shCap ⋆
       VkCad3dWord64Slots L.riPtr 4 ⋆
       cell64 (L.riPtr + 32#64) L.brPtr ⋆
       cell64 (L.riPtr + 40#64) (BitVec.ofNat 64 nBr) ⋆
       cell64 (L.riPtr + 48#64) L.scPtr ⋆
       cell64 (L.riPtr + 56#64) (BitVec.ofNat 64 nSc) ⋆
       cell64 (L.riPtr + 64#64) L.vtPtr ⋆
       cell64 (L.riPtr + 72#64) (BitVec.ofNat 64 nVt) ⋆
       cell64 (L.riPtr + 80#64) L.inPtr ⋆
       cell64 (L.riPtr + 88#64) (BitVec.ofNat 64 nIn) ⋆
       VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆
       VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
       VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆
       VkCad3dU32x8Slots L.twPtr L.tCapOut) m

end

public section

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_stepv3_export` (`brepStepExportV3Unit`). -/
theorem vkStepV3Export_nativeSpec
    {descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sc : StepV3SceneModel} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hOutNe : outLenPtr ≠ 0#64) (hDescNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hm : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
      StepV3SceneAt descPtr sc ⋆ R) m) :
    brepStepExportV3Unit.nativeSpec "brep_stepv3_export" vkStepV3ExportNativeArgs
      (descPtr, bufPtr, capBv, outLenPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 5#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 →
          StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
          (stepV3ExportBytes sc).length ≤ capBv.toNat ∧
          (bytes bufPtr (stepV3ExportBytes sc) ⋆
            region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
              (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R) m') ∧
        (rets.1 = 5#64 →
          (stepV3MaxCap < capBv.toNat ∨
            (StepV3SceneValid sc ∧ capBv.toNat < (stepV3ExportBytes sc).length)) ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepV3SceneAt descPtr sc ⋆ R) m') ∧
        (rets.1 = 6#64 →
          capBv.toNat ≤ stepV3MaxCap ∧
          (¬ StepV3SceneValid sc ∨
            ¬ (StepV3SceneLiveAt descPtr sc ⋆
                (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m') ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepV3SceneAt descPtr sc ⋆ R) m')) X := by
  have hHas : brepStepExportV3Env.Has "brep_stepv3_export" brepStepV3ExportSpec :=
    vkStepV3_env_has (e := ⟨"brep_stepv3_export", [i64, i64, i64, i64], [i64],
      brepStepV3ExportSpec, false⟩) (by simp [brepStepExportV3Specs]) rfl
  have hMem : brep_stepv3_export ∈ brepStepExportV3Mod.fns := by
    simp [brepStepExportV3Mod, brepStepExportV3_fns]
  refine ⟨brep_stepv3_export.body, hMem, ?_⟩
  exact vkStepV3_fn_wp hMem (hHas (descPtr, bufPtr, capBv, outLenPtr, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr (Or.inr ⟨hOutNe, hDescNe, hBufNe, sc, oldLen, R, hm,
      fun _ _ hR h1 h5 h6 => ⟨hR, h1, h5, h6⟩⟩)))

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vkab_classify_point_csg`. -/
theorem vkAbClassifyCsg_nativeSpec
    {solPtr ptPtr scrPtr scrCap outPtr : BitVec 64}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64)
    (hOutNe : outPtr ≠ 0#64)
    (hSolRo : VkabSolidDescRoAt solPtr sol m) (hPtRo : VkabPt3RoAt ptPtr pt m)
    (hRRo : ∀ mR, R mR → VkabSolidDescRoAt solPtr sol mR ∧ VkabPt3RoAt ptPtr pt mR)
    (hSlots : sol.nodes.length ≤ scrCap.toNat →
      (VkabWord64Slots scrPtr sol.nodes.length ⋆ VkabWord64Slots outPtr 1 ⋆ R) m) :
    brepVKernelAnalyticBoolUnit.nativeSpec "brep_vkab_classify_point_csg"
      vkAbClassifyCsgNativeArgs (solPtr, ptPtr, scrPtr, scrCap, outPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 3#64 ∨ rets.1 = 5#64) ∧
        (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
          sol.nodes.length ≤ scrCap.toNat →
          rets.1 = 1#64 ∧
          (VkabWord64Slots scrPtr sol.nodes.length ⋆
           cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') ∧
        (rets.1 = 1#64 →
          VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
          sol.nodes.length ≤ scrCap.toNat ∧
          (VkabWord64Slots scrPtr sol.nodes.length ⋆
           cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m')) X := by
  have hHas : brepVKernelAnalyticBoolEnv.Has "brep_vkab_classify_point_csg"
      vkabClassifyPointCsgSpec :=
    vkAb_env_has (e := ⟨"brep_vkab_classify_point_csg", [i64, i64, i64, i64, i64], [i64],
      vkabClassifyPointCsgSpec, false⟩) (by simp [vkabSpecs]) rfl
  have hMem : brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns := by
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  refine ⟨brep_vkab_classify_point_csg.body, hMem, ?_⟩
  exact vkAb_fn_wp hMem (hHas (solPtr, ptPtr, scrPtr, scrCap, outPtr, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hSolNe, hPtNe, hScrNe, hOutNe, sol, pt, R, hSolRo, hPtRo, hRRo, hSlots,
      fun _ _ hRng hOk _ hSound => ⟨hRng, hOk, hSound⟩⟩))

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vkab_pack_step_v3_desc`. -/
theorem vkAbPackStepV3Desc_nativeSpec
    {hdrPtr bufsPtr sbPtr stepFlags descPtr : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps} {R : Mem 64 → Prop}
    {m : Mem 64} {X : XPost}
    (hhNe : hdrPtr ≠ 0#64) (hbNe : bufsPtr ≠ 0#64) (hsbNe : sbPtr ≠ 0#64) (hdNe : descPtr ≠ 0#64)
    (hHdr : VkabShellHdrRoAt hdrPtr sh.hdr m) (hBufs : VkabShellBufsRoAt bufsPtr sh srcCaps m)
    (hRRo : ∀ mR, R mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hTgt : VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps R m) :
    brepVKernelAnalyticBoolUnit.nativeSpec "brep_vkab_pack_step_v3_desc"
      vkAbPackStepV3DescNativeArgs (hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 5#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 ↔
          stepFlags.toNat ≤ vkabStepMaxFlags ∧ VkabShellWatertight sh ∧
          VkabShellCapsFit sh.hdr srcCaps ∧ VkabStepV3BufCapsFit sh.hdr dstCaps ∧
          VkabShellConesOk sh stepFlags.toNat) ∧
        (rets.1 = 1#64 → (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) m')) X := by
  have hHas : brepVKernelAnalyticBoolEnv.Has "brep_vkab_pack_step_v3_desc"
      vkabPackStepV3DescSpec :=
    vkAb_env_has (e := ⟨"brep_vkab_pack_step_v3_desc", [i64, i64, i64, i64, i64], [i64],
      vkabPackStepV3DescSpec, false⟩) (by simp [vkabSpecs]) rfl
  have hMem : brep_vkab_pack_step_v3_desc ∈ brepVKernelAnalyticBoolMod.fns := by
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  refine ⟨brep_vkab_pack_step_v3_desc.body, hMem, ?_⟩
  exact vkAb_fn_wp hMem (hHas (hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hhNe, hbNe, hsbNe, hdNe, sh, srcCaps, dstCaps, R, hHdr, hBufs, hRRo, hTgt,
      fun _ _ hRng hIff hScene => ⟨hRng, hIff, hScene⟩⟩))

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vk_check_shell_wf`. -/
theorem vkPolyCheckShellWf_nativeSpec
    {hdrPtr bufsPtr : BitVec 64} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {m : Mem 64} {X : XPost} (hRo : VkPolyShellRoAt hdrPtr bufsPtr sh caps m) :
    brepVKernelPolyUnit.nativeSpec "brep_vk_check_shell_wf" vkPolyCheckShellWfNativeArgs
      (hdrPtr, bufsPtr, ()) m
      (fun rets m' =>
        m' = m ∧ (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 ↔
          VkPolyShellWf sh ∧ sh.hdr.nVerts ≤ caps.vCap ∧ sh.hdr.nSurfs ≤ caps.sCap ∧
          sh.hdr.nFaces ≤ caps.fCap ∧ sh.hdr.nLoops ≤ caps.lCap ∧ sh.hdr.nHes ≤ caps.heCap)) X := by
  have hHas : brepVKernelPolyEnv.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec :=
    vkPoly_env_has (e := ⟨"brep_vk_check_shell_wf", [i64, i64], [i64],
      brepVkCheckShellWfSpec, false⟩) (by simp [brepVKernelPolySpecs]) rfl
  have hMem : brep_vk_check_shell_wf ∈ brepVKernelPolyMod.fns := by
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  refine ⟨brep_vk_check_shell_wf.body, hMem, ?_⟩
  exact vkPoly_fn_wp hMem (hHas (hdrPtr, bufsPtr, ()) m _ (fun _ _ _ _ => False)
    ⟨sh, caps, hRo, fun _ hRng hIff => ⟨rfl, hRng, hIff⟩⟩)

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vk_shell_signed_vol6`. -/
theorem vkPolyShellSignedVol6_nativeSpec
    {hdrPtr bufsPtr outPtr : BitVec 64} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hWf : VkPolyPlanarGridShellWf sh) (hm : (VkPolyWordsBuf outPtr 2 ⋆ R) m)
    (hRRo : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    brepVKernelPolyUnit.nativeSpec "brep_vk_shell_signed_vol6" vkPolyShellSignedVol6NativeArgs
      (hdrPtr, bufsPtr, outPtr, ()) m
      (fun rets m' =>
        rets.1 = 1#64 ∧ ∃ v6 : VkPolyI128Model,
          (VkPolyI128At outPtr v6 ⋆ R) m' ∧ v6.val = vkPolyShellSignedVol6 sh) X := by
  have hHas : brepVKernelPolyEnv.Has "brep_vk_shell_signed_vol6" brepVkShellSignedVol6Spec :=
    vkPoly_env_has (e := ⟨"brep_vk_shell_signed_vol6", [i64, i64, i64], [i64],
      brepVkShellSignedVol6Spec, false⟩) (by simp [brepVKernelPolySpecs]) rfl
  have hMem : brep_vk_shell_signed_vol6 ∈ brepVKernelPolyMod.fns := by
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  refine ⟨brep_vk_shell_signed_vol6.body, hMem, ?_⟩
  exact vkPoly_fn_wp hMem (hHas (hdrPtr, bufsPtr, outPtr, ()) m _ (fun _ _ _ _ => False)
    ⟨sh, caps, R, hWf, hm, hRRo, fun v6 _ hm' hv => ⟨rfl, v6, hm', hv⟩⟩)

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vkcad3d_check_convex_containment`. -/
theorem vkCad3dCheckConvexContainment_nativeSpec
    {aPtr bPtr epsBv : BitVec 64} {a b : VkCad3dPrimDescModel} {m : Mem 64} {X : XPost}
    (haNe : aPtr ≠ 0#64) (hbNe : bPtr ≠ 0#64)
    (haRo : VkCad3dPrimDescRoAt aPtr a m) (hbRo : VkCad3dPrimDescRoAt bPtr b m) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_check_convex_containment"
      vkCad3dCheckConvexContainmentNativeArgs (aPtr, bPtr, epsBv, ()) m
      (fun rets m' =>
        m' = m ∧ (rets.1 = 1#64 ∨ rets.1 = 3#64) ∧
        (rets.1 = 1#64 ↔ VkCad3dConvexContained a b epsBv.toInt)) X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_check_convex_containment"
      vkCad3dCheckConvexContainmentSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_check_convex_containment", [i64, i64, i64], [i64],
      vkCad3dCheckConvexContainmentSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_check_convex_containment ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_check_convex_containment.body, hMem, ?_⟩
  exact vkCad3d_fn_wp hMem (hHas (aPtr, bPtr, epsBv, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨haNe, hbNe, a, b, haRo, hbRo, fun _ hRng hIff => ⟨rfl, hRng, hIff⟩⟩))

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vkcad3d_check_2d_loop_simple`. -/
theorem vkCad3dCheck2dLoopSimple_nativeSpec
    {lpPtr nLpBv sgPtr nSgBv reqPosBv : BitVec 64}
    {loops : List VkCad3dLoop2DModel} {segs : List VkCad3dSeg2DModel} {m : Mem 64} {X : XPost}
    (hlNe : lpPtr ≠ 0#64) (hsNe : sgPtr ≠ 0#64)
    (hNLp : nLpBv.toNat = loops.length) (hNSg : nSgBv.toNat = segs.length)
    (hLLt : loops.length < 2 ^ 58) (hSLt : segs.length < 2 ^ 56)
    (hLps : ∀ (l : Nat) (hl : l < loops.length),
      VkCad3dLoop2DRoAt (lpPtr + BitVec.ofNat 64 (32 * l)) (loops[l]'hl) m)
    (hSgs : ∀ (i : Nat) (hi : i < segs.length),
      sgPtr + BitVec.ofNat 64 (80 * i) ≠ 0#64 ∧
      VkCad3dSeg2DRoAt (sgPtr + BitVec.ofNat 64 (80 * i)) (segs[i]'hi) m) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_check_2d_loop_simple"
      vkCad3dCheck2dLoopSimpleNativeArgs (lpPtr, nLpBv, sgPtr, nSgBv, reqPosBv, ()) m
      (fun rets m' =>
        m' = m ∧ (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 ↔ VkCad3dLoops2DSimple loops segs reqPosBv.toNat)) X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_check_2d_loop_simple"
      vkCad3dCheck2dLoopSimpleSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_check_2d_loop_simple", [i64, i64, i64, i64, i64], [i64],
      vkCad3dCheck2dLoopSimpleSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_check_2d_loop_simple ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_check_2d_loop_simple.body, hMem, ?_⟩
  exact vkCad3d_fn_wp hMem (hHas (lpPtr, nLpBv, sgPtr, nSgBv, reqPosBv, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hlNe, hsNe, loops, segs, hNLp, hNSg, hLLt, hSLt, hLps, hSgs,
      fun _ hRng hIff => ⟨rfl, hRng, hIff⟩⟩))

/-- Full arbitrary pointer-graph `nativeSpec` for `brep_vkcad3d_promote_poly_to_pbt`. -/
theorem vkCad3dPromotePolyToPbt_nativeSpec
    {inpPtr outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr :
      BitVec 64}
    {hdr : VkCad3dPolyHdrModel} {verts : List VkCad3dPolyVertModel}
    {surfs : List VkCad3dPolySurfModel} {faces : List VkCad3dPolyFaceModel}
    {loops : List VkCad3dPolyLoopModel} {hes : List VkCad3dPolyHeModel}
    {bspNodes : List VkCad3dBspNodeModel} {vCap sCap fCap lCap hCap solidId : Nat}
    {initLimbs : List Nat} {limCap : Nat} {initVerts : List VkCad3dPbtHomPtModel}
    {pvCap eCap : Nat} {initPlanes : List VkCad3dPbtPlaneModel}
    {plCap pnCap ppCap initNp padC padO : Nat} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hiNe : inpPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64)
    (hOut : (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
        plPtr pndPtr ppPtr initLimbs limCap initVerts pvCap eCap initPlanes plCap [] pnCap
        [] ppCap initNp padC padO ⋆ R) m)
    (hIn : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dPromoteInRoAt inpPtr hdr verts surfs faces loops hes bspNodes
        vCap sCap fCap lCap hCap solidId m1) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_promote_poly_to_pbt"
      vkCad3dPromotePolyToPbtNativeArgs (inpPtr, outPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = 3#64 ∨ rets.1 = 5#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 →
          1 ≤ bspNodes.length ∧
          ∃ res : VkCad3dPromoteRes,
            vkCad3dPromotePolyToPbt verts surfs faces loops hes bspNodes solidId
              initLimbs initVerts initPlanes = some res ∧
            (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
               plPtr pndPtr ppPtr res.limbs limCap res.verts pvCap eCap res.planes plCap
               res.pbtNodes pnCap res.pbtPolys ppCap res.pbtPolys.length padC padO ⋆ R) m')) X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_promote_poly_to_pbt"
      vkCad3dPromotePolyToPbtSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_promote_poly_to_pbt", [i64, i64], [i64],
      vkCad3dPromotePolyToPbtSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_promote_poly_to_pbt ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_promote_poly_to_pbt.body, hMem, ?_⟩
  exact vkCad3d_fn_wp hMem (hHas (inpPtr, outPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hiNe, hoNe, hdr, verts, surfs, faces, loops, hes, bspNodes, vCap, sCap, fCap, lCap,
      hCap, solidId, ctxPtr, arPtr, limbsPtr, tmpPtr, vPtr, evalPtr, ptmpPtr, plPtr, pndPtr,
      ppPtr, initLimbs, limCap, initVerts, pvCap, eCap, initPlanes, plCap, pnCap, ppCap, initNp,
      padC, padO, R, hOut, hIn, fun _ _ hRng hIff hOk _ =>
        ⟨hRng, fun h1 => let ⟨res, hM, hSt⟩ := hOk h1; ⟨(hIff.mp h1).1.1, res, hM, hSt⟩⟩⟩))

end

private theorem vk_array32_load_i {ptr : BitVec 64} {ws : List (BitVec 32)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) ptr ws ⋆ R) m) :
    loadVal m i32 (ptr + BitVec.ofNat 64 (4 * i)) = some (ws[i]'hi) := by
  induction ws generalizing ptr i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell (t := i32) (by decide) (fperm% hm : (cell (t := i32) ptr w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : ptr + 4#64 + BitVec.ofNat 64 (4 * j) = ptr + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (array (t := i32) (ptr + 4#64) rest ⋆ _) m)

private theorem vk_list_elem_ro {α : Type} (stride : Nat)
    (P Q : BitVec 64 → α → Mem 64 → Prop) (Arr : BitVec 64 → List α → Mem 64 → Prop)
    (hCons : ∀ p x rs, Arr p (x :: rs) = (P p x ⋆ Arr (p + BitVec.ofNat 64 stride) rs))
    (hOne : ∀ p x R m, (P p x ⋆ R) m → Q p x m) (p : BitVec 64) (xs : List α)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Arr p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length), Q (p + BitVec.ofNat 64 (stride * i)) (xs[i]'hi) m := by
  induction xs generalizing p R m with
  | nil => intro _ hi; simp at hi
  | cons x rs ih =>
    intro i hi; rw [hCons] at hm
    cases i with
    | zero => simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
              exact hOne p x _ m (fperm% hm)
    | succ j =>
      have hj : j < rs.length := by simp at hi; omega
      have hA : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * j) =
          p + BitVec.ofNat 64 (stride * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
      simpa [hA] using ih (p + BitVec.ofNat 64 stride) (fperm% hm) j hj

private theorem vk_cad3d_cell3Arr_append (p : BitVec 64) (xs ys : List AtotalCadCell3Model) :
    VkCad3dCell3ArrayAt p (xs ++ ys) =
      (VkCad3dCell3ArrayAt p xs ⋆
       VkCad3dCell3ArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkCad3dCell3ArrayAt]
    exact (emp_sep _).symm
  | cons x rs ih =>
    simp only [List.cons_append, VkCad3dCell3ArrayAt, ih (p + 64#64), List.length_cons,
      sep_assoc]
    have hA : p + 64#64 + BitVec.ofNat 64 (64 * rs.length) =
        p + BitVec.ofNat 64 (64 * (rs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hA]

private theorem vk_cad3d_word1_of_cell {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkCad3dWord64Slots p 1 ⋆ R) m := by
  simp only [VkCad3dWord64Slots]
  exact fperm% (sep_mono (fun _ h => ⟨v, h⟩) hm : ((fun m => ∃ w, cell64 p w m) ⋆ R) m)

private theorem vk_cad3d_word2_of_cells {p v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ R) m) : (VkCad3dWord64Slots p 2 ⋆ R) m := by
  simp only [VkCad3dWord64Slots]
  have h1 : ((fun m => ∃ w, cell64 p w m) ⋆ (cell64 (p + 8#64) v1 ⋆ R)) m :=
    sep_mono (fun _ h => ⟨v0, h⟩) (fperm% hm : (cell64 p v0 ⋆ (cell64 (p + 8#64) v1 ⋆ R)) m)
  have h2 : ((fun m => ∃ w, cell64 (p + 8#64) w m) ⋆
      ((fun m => ∃ w, cell64 p w m) ⋆ R)) m :=
    sep_mono (fun _ h => ⟨v1, h⟩)
      (fperm% h1 : (cell64 (p + 8#64) v1 ⋆ ((fun m => ∃ w, cell64 p w m) ⋆ R)) m)
  fperm h2

private theorem vk_cad3d_sampArr_ro {p : BitVec 64} {xs : List VkCad3dBaseSample2DModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dBaseSample2DArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dBaseSample2DRoAt (p + BitVec.ofNat 64 (48 * i)) (xs[i]'hi) m :=
  vk_list_elem_ro 48 VkCad3dBaseSample2DAt VkCad3dBaseSample2DRoAt VkCad3dBaseSample2DArrayAt
    (fun _ _ _ => rfl) (fun q s Rx mx hmx => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, x6, hc⟩, hb⟩ := sep_iff.mp hmx
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, hc, hb⟩
      exact ⟨x1, x2, x3, x4, x5, x6, loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem vk_cad3d_baseArr_ro {p : BitVec 64} {xs : List AtotalBaseCell2DModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dBaseCell2DArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dBaseCell2DRoAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m :=
  vk_list_elem_ro 32 VkCad3dBaseCell2DAt VkCad3dBaseCell2DRoAt VkCad3dBaseCell2DArrayAt
    (fun _ _ _ => rfl) (fun q b Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, x6, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      exact ⟨x1, x2, x3, x4, x5, x6,
        by simpa using vk_array32_load_i (i := 0) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 1) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 2) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 3) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 4) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 5) (by simp) hA1,
        loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem vk_cad3d_cell3Arr_ro {p : BitVec 64} {cs : List AtotalCadCell3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dCell3ArrayAt p cs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < cs.length),
      VkCad3dCell3RoAt (p + BitVec.ofNat 64 (64 * i)) (cs[i]'hi) m :=
  vk_list_elem_ro 64 VkCad3dCell3At VkCad3dCell3RoAt VkCad3dCell3ArrayAt
    (fun _ _ _ => rfl) (fun q c Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨hr, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      have hA2 : (array (t := i32) (q + 48#64) _ ⋆ _) m1 := fperm% hA
      have hAdd := fun (a b : Nat) => show q + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
        q + BitVec.ofNat 64 (a + b) by
          rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm
      exact ⟨hr,
        by simpa using vk_array32_load_i (i := 0) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 1) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 2) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 3) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 4) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 5) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 6) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 7) (by simp) hA1,
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA),
        by simpa using vk_array32_load_i (i := 0) (by simp) hA2,
        by simpa [hAdd] using vk_array32_load_i (i := 1) (by simp) hA2,
        by simpa [hAdd] using vk_array32_load_i (i := 2) (by simp) hA2,
        by simpa [hAdd] using vk_array32_load_i (i := 3) (by simp) hA2⟩) p cs hm

private theorem vk_cad3d_adjArr_ro {p : BitVec 64} {xs : List AtotalCadAdjModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dAdjArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dAdjRoAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m :=
  vk_list_elem_ro 32 VkCad3dAdjAt VkCad3dAdjRoAt VkCad3dAdjArrayAt
    (fun _ _ _ => rfl) (fun q a Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      have hA1 : (array (t := i32) q _ ⋆ _) m1 := fperm% hA
      exact ⟨x1, x2, x3, x4, x5,
        by simpa using vk_array32_load_i (i := 0) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 1) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 2) (by simp) hA1,
        by simpa using vk_array32_load_i (i := 3) (by simp) hA1,
        loadVal_cell64 (fperm% hA), loadVal_cell64 (fperm% hA)⟩) p xs hm

private theorem vk_cad3d_sheetArr_ro {p : BitVec 64} {xs : List AtotalSheetModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dSheetArrayAt p xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      VkCad3dSheetRoAt (p + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m :=
  vk_list_elem_ro 32 VkCad3dSheetAt VkCad3dSheetRoAt VkCad3dSheetArrayAt
    (fun _ _ _ => rfl) (fun q s Rx m1 hm1 => by
      obtain ⟨ma, mb, ua, da, ⟨x1, x2, x3, x4, x5, x6, x7, ha⟩, hb⟩ := sep_iff.mp hm1
      have hA := sep_iff.mpr ⟨ma, mb, ua, da, ha, hb⟩
      exact ⟨x1, x2, x3, x4, x5, x6, x7,
        by simpa using vk_array32_load_i (i := 0) (by simp) hA,
        by simpa using vk_array32_load_i (i := 1) (by simp) hA,
        by simpa using vk_array32_load_i (i := 2) (by simp) hA,
        by simpa using vk_array32_load_i (i := 3) (by simp) hA,
        by simpa using vk_array32_load_i (i := 4) (by simp) hA,
        by simpa using vk_array32_load_i (i := 5) (by simp) hA,
        by simpa using vk_array32_load_i (i := 6) (by simp) hA,
        by simpa using vk_array32_load_i (i := 7) (by simp) hA⟩) p xs hm

private theorem vk_cad3d_liftHdr_loads {p a b base sm z c3 scr pt sgn : BitVec 64}
    {nb cCap sCap ll pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dLiftCtxHdrAt p a b base sm z c3 scr pt sgn nb cCap sCap ll pad ⋆ R) m) :
    loadVal m i64 (p + 16#64) = some base ∧ loadVal m i64 (p + 48#64) = some c3 ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 ll) := by
  obtain ⟨m1, m2, u1, d1, ⟨_, _, _, _, _, hC⟩, h2⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, u1, d1, hC, h2⟩
  exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩

private theorem vk_cad3d_asHdr_loads {p ad sh ea es : BitVec 64}
    {aCap nA shCap nS nEa nEs p0 p1 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAdjSheetOutHdrAt p ad sh ea es aCap nA shCap nS nEa nEs p0 p1 ⋆ R) m) :
    loadVal m i64 p = some ad ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nA) ∧
    loadVal m i64 (p + 24#64) = some sh ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nS) := by
  obtain ⟨m1, m2, u1, d1, ⟨_, _, _, _, _, _, _, _, hC⟩, h2⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, u1, d1, hC, h2⟩
  exact ⟨loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF),
    loadVal_cell64 (fperm% hF), loadVal_cell64 (fperm% hF)⟩

public section

/-- Non-CPS pointer-graph `nativeSpec` for `brep_vkcad3d_build_and_regularize` (`ev_buf = NULL`):
discharges the entire Stage 2 → Stage 3 loop → Stage 3b → Stage 4a → Stage 4b CPS chain once and
for all, proving that on `rc = 1#64` the runtime machine execution establishes EVERY combinatorial
precondition of `vkCad3d_constructive_cad3d_totality_set3` while framing `R` untouched! -/
theorem vkCad3dBuildAndRegularize_nativeSpec
    {L : VkCad3dPipeLayout} {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {exAdjs : List AtotalCadAdjModel} {exSheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {op : Nat} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hop : op ≤ 2)
    (hPtrs : VkCad3dPipePtrsOk L fibers zStacks exAdjs exSheets branches sectors verts incids)
    (hMut : (VkCad3dPipeMutPre L fibers.length exAdjs.length exSheets.length
        branches.length sectors.length verts.length incids.length op ⋆ R) m)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dPipeRoAt L solA solB fibers zStacks exAdjs exSheets
        branches sectors verts incids m1) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_build_and_regularize"
      vkCad3dBuildAndRegularizeNativeArgs (L.ctxPtr, ()) m
      (fun rets m' =>
        rets.1 = 1#64 →
          ∃ cx : VkCad3dComplexModel,
            VkCad3dFibersValid fibers ∧
            (∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb)) ∧
            vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx ∧
            cx.cells3.length ≤ atotalMaxCells ∧ cx.adjs.length ≤ atotalMaxAdjs ∧
            cx.sheets.length ≤ atotalMaxSheets ∧
            VkCad3dExtraAdjsValid cx.base cx.cells3 exAdjs ∧
            VkCad3dExtraSheetsValid cx.cells3.length exSheets ∧
            AtotalBranchesWf branches sectors.length verts.length ∧
            VkCad3dAllBranchRingsWf (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op)
              branches sectors ∧
            AtotalVertStarsOk (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op)
              cx.sheets branches.length verts incids ∧
            let cells' := atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op
            let bnd := atotalExtractRegBoundary cells' cx.sheets
            let twins := atotalDecomposeAllPinches cells' branches sectors
            ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
              (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut bnd.length L.tCapOut
                 twins.length (vkCad3dCountKilledLow cx.base cells') padOut ⋆
               VkCad3dBndFaceArrayAt L.bfPtr bnd ⋆
               VkCad3dPinchTwinArrayAt L.twPtr twins ⋆ MutRest ⋆ R) m') X := by
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_build_and_regularize"
      vkCad3dBuildAndRegularizeSpec :=
    vkCad3d_env_has (e := ⟨"brep_vkcad3d_build_and_regularize", [i64], [i64],
      vkCad3dBuildAndRegularizeSpec, false⟩) (by simp [vkCad3dSpecs]) rfl
  have hMem : brep_vkcad3d_build_and_regularize ∈ brepVKernelCad3DMod.fns := by
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  refine ⟨brep_vkcad3d_build_and_regularize.body, hMem, ?_⟩
  apply vkCad3d_fn_wp hMem
  apply hHas (L.ctxPtr, ()) m _ (fun _ _ _ _ => False)
  obtain ⟨mMut, mR, huM, hdjM, ⟨oldSm, nb0, nc0, padP, nbL, llL, padL, na0, ns0, p0A, p1A,
    nbO, ntO, nkO, padR, hAll⟩, hmR⟩ := sep_iff.mp hMut
  have hM : (_ ⋆ R) m := sep_iff.mpr ⟨mMut, mR, huM, hdjM, hAll, hmR⟩
  obtain ⟨hCtxNe, hCtx64Ne, hFNe, hLNe, hAsNe, hRiNe, hRoNe, hSmNe, hANe, hBNe, hBaseNe, hZNe,
    hC3Ne, hScrNe, hPtNe, hSgnNe, hSgn8Ne, hAdNe, hShNe, hEaNe, hEsNe, hBrNe, hScNe, hVtNe,
    hInNe, hBfNe, hTwNe, hZLen, hFLt, hBCapLt, hCCapLt, hSCapLt, hACapLt, hShCapLt, hBOutLt,
    hTOutLt, hEaLt, hEsLt, hBrLt, hScLt, hVtLt, hInLt⟩ := hPtrs
  have hLBase : loadVal m i64 (L.lPtr + 16#64) = some L.basePtr :=
    (vk_cad3d_liftHdr_loads (fperm% hM)).1
  have hPHdr : (VkCad3dPipelineCtxHdrAt L.ctxPtr L.fPtr L.lPtr L.asPtr L.riPtr L.roPtr L.smPtr
      0#64 L.exPtr fibers.length L.bCap nb0 nc0 op 0 vkCad3dCtxActive padP ⋆ _) m := fperm% hM
  obtain ⟨mP, mPR, uP, dP, ⟨hnFP, hbCP, hnb0P, hnc0P, hopP, hnExP, hflP, hpadP, hPCells⟩,
    hPR⟩ := sep_iff.mp hPHdr
  have hPM := sep_iff.mpr ⟨mP, mPR, uP, dP, hPCells, hPR⟩
  have hBCapEq : (BitVec.ofNat 64 L.bCap).toNat = L.bCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Or.inr ⟨hCtxNe, hCtx64Ne, L.fPtr, L.lPtr, L.asPtr, L.riPtr, L.roPtr, L.smPtr, 0#64,
    L.exPtr, fibers.length, L.bCap, nb0, nc0, op, 0, vkCad3dCtxActive, padP, _, hPHdr,
    Or.inr ⟨rfl, hop, Or.inr ⟨hLNe, hAsNe, hRiNe, hRoNe, hSmNe, L.basePtr, hLBase,
      Or.inr ⟨hBaseNe, ?_⟩⟩⟩⟩
  simp only [↓reduceIte]
  refine ⟨loadVal_cell64 (fperm% hPM), loadVal_cell64 (fperm% hPM), hLBase,
    loadVal_cell64 (fperm% hPM), loadVal_cell64 (fperm% hPM), ?_⟩
  have hSt2Mem0 := vk_cad3d_word1_of_cell (fperm% hPM : (cell64 (L.ctxPtr + 64#64) _ ⋆ _) m)
  obtain ⟨ma2, mb2, ua2, da2, hca2, hcb2⟩ := sep_iff.mp (fperm% hSt2Mem0 :
    ((VkCad3dBaseCell2DSlots L.basePtr L.bCap ⋆ VkCad3dBaseSample2DSlots L.smPtr L.bCap ⋆
      VkCad3dWord64Slots (L.ctxPtr + 64#64) 1) ⋆ _) m)
  rw [← hBCapEq] at hca2
  have hSt2Mem := sep_iff.mpr ⟨ma2, mb2, ua2, da2, hca2, hcb2⟩
  refine Or.inr ⟨hFNe, hBaseNe, hSmNe, hCtx64Ne, fibers, _,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFLt], by rw [hBCapEq]; exact hBCapLt,
    hSt2Mem, fun m1 P h1 => (hRo m1 _ (fperm% h1)).2.2.1,
    fun rc2 m2 hRng2 hIff2 hOk2 _ => ?_⟩
  by_cases hrc2 : rc2 = 1#64
  · simp only [hrc2, ↓reduceIte]
    have hRes2 := hOk2 hrc2
    obtain ⟨hFibV, _, hBaseLe⟩ := hIff2.mp hrc2
    let base0 := (vkCad3dBuildBase2D fibers).1
    let samps := (vkCad3dBuildBase2D fibers).2
    have hLenBS : samps.length = base0.length := (vkCad3d_buildBase2D_len fibers 0 0).symm
    have hNbLt : base0.length < 2 ^ 64 := by dsimp only [base0]; rw [hBCapEq] at hBaseLe; omega
    obtain ⟨mL, mLR, uL, dL, ⟨hnbLL, hcCL, hsCL, hllL, hpadLL, hLCells⟩, hLR⟩ :=
      sep_iff.mp (fperm% hRes2 : (VkCad3dLiftCtxHdrAt L.lPtr L.aPtr L.bPtr L.basePtr oldSm L.zPtr
        L.c3Ptr L.scrPtr L.ptPtr L.sgnPtr nbL L.cCap L.sCap llL padL ⋆ _) m2)
    have hLM := sep_iff.mpr ⟨mL, mLR, uL, dL, hLCells, hLR⟩
    obtain ⟨m2a, m2b, u2a, d2a, hc2a, hc2b⟩ := sep_iff.mp
      (fperm% hLM : ((cell64 (L.lPtr + 24#64) oldSm ⋆
        cell64 (L.lPtr + 32#64) (BitVec.ofNat 64 nbL)) ⋆ _) m2)
    rw [show L.lPtr + 32#64 = L.lPtr + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl] at hc2a
    have hL2Slots := vk_cad3d_word2_of_cells (sep_iff.mpr ⟨m2a, m2b, u2a, d2a, hc2a, hc2b⟩)
    refine ⟨base0.length, _, hNbLt, loadVal_cell64 (fperm% hRes2), loadVal_cell64 (fperm% hRes2),
      hL2Slots, fun m3 hm3 => ?_⟩
    let HasR : Mem 64 → Prop := fun mx => ∃ Rest, (Rest ⋆ R) mx
    have hRoOfHasR : ∀ (mx : Mem 64) (P : Mem 64 → Prop), (HasR ⋆ P) mx →
        VkCad3dPipeRoAt L solA solB fibers zStacks exAdjs exSheets
          branches sectors verts incids mx := by
      intro mx P h
      obtain ⟨ma, mb, ua, da, ⟨Rest, hRR⟩, hb⟩ := sep_iff.mp h
      exact hRo mx _ (fperm% (sep_iff.mpr ⟨ma, mb, ua, da, hRR, rfl⟩ :
        ((Rest ⋆ R) ⋆ Eq mb) mx) : (_ ⋆ R) mx)
    let inv : Nat → Nat → Mem 64 → Prop := fun b cur mS =>
      b ≤ base0.length ∧ cur ≤ L.cCap ∧
      ∃ (bsDone : List AtotalBaseCell2DModel) (csDone : List AtotalCadCell3Model) (ll : Nat),
        bsDone.length = b ∧ csDone.length = cur ∧
        (∀ j, j < b → VkCad3dZStackValid (zStacks.getD j default)) ∧
        vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 b = some (bsDone, csDone) ∧
        (VkCad3dLiftCtxHdrAt L.lPtr L.aPtr L.bPtr L.basePtr L.smPtr L.zPtr L.c3Ptr L.scrPtr
           L.ptPtr L.sgnPtr base0.length L.cCap L.sCap ll padL ⋆
         VkCad3dBaseCell2DArrayAt L.basePtr (bsDone ++ base0.drop b) ⋆
         VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆
         VkCad3dCell3Slots (L.c3Ptr + BitVec.ofNat 64 (64 * cur)) (L.cCap - cur) ⋆
         VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
         VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
         cell64 (L.ctxPtr + 24#64) L.asPtr ⋆ cell64 (L.ctxPtr + 32#64) L.riPtr ⋆
         cell64 (L.ctxPtr + 40#64) L.roPtr ⋆ cell64 (L.ctxPtr + 72#64) (BitVec.ofNat 64 nc0) ⋆
         cell64 (L.ctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
         VkCad3dAdjSheetOutHdrAt L.asPtr L.adPtr L.shPtr L.eaPtr L.esPtr
           L.aCap na0 L.shCap ns0 exAdjs.length exSheets.length p0A p1A ⋆
         VkCad3dAdjSlots L.adPtr L.aCap ⋆ VkCad3dU32x8Slots L.shPtr L.shCap ⋆
         VkCad3dWord64Slots L.riPtr 4 ⋆
         cell64 (L.riPtr + 32#64) L.brPtr ⋆
         cell64 (L.riPtr + 40#64) (BitVec.ofNat 64 branches.length) ⋆
         cell64 (L.riPtr + 48#64) L.scPtr ⋆
         cell64 (L.riPtr + 56#64) (BitVec.ofNat 64 sectors.length) ⋆
         cell64 (L.riPtr + 64#64) L.vtPtr ⋆
         cell64 (L.riPtr + 72#64) (BitVec.ofNat 64 verts.length) ⋆
         cell64 (L.riPtr + 80#64) L.inPtr ⋆
         cell64 (L.riPtr + 88#64) (BitVec.ofNat 64 incids.length) ⋆
         VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆
         VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
         VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆ VkCad3dU32x8Slots L.twPtr L.tCapOut ⋆
         HasR) mS
    refine ⟨inv, ?_, fun b cur mS hInv => ⟨fun hbLt => ?_, fun hbEq => ?_⟩⟩
    · refine ⟨Nat.zero_le _, Nat.zero_le _, [], [], llL, rfl, rfl, fun _ hj => by omega, rfl, ?_⟩
      obtain ⟨ma, mb, ua, da, hca, hcb⟩ := sep_iff.mp (fperm% hm3 :
        ((cell64 L.lPtr L.aPtr ⋆ cell64 (L.lPtr + 8#64) L.bPtr ⋆
          cell64 (L.lPtr + 16#64) L.basePtr ⋆ cell64 (L.lPtr + 24#64) L.smPtr ⋆
          cell64 (L.lPtr + 32#64) (BitVec.ofNat 64 base0.length) ⋆
          cell64 (L.lPtr + 40#64) L.zPtr ⋆ cell64 (L.lPtr + 48#64) L.c3Ptr ⋆
          cell64 (L.lPtr + 56#64) (BitVec.ofNat 64 L.cCap) ⋆
          cell64 (L.lPtr + 64#64) L.scrPtr ⋆ cell64 (L.lPtr + 72#64) (BitVec.ofNat 64 L.sCap) ⋆
          cell64 (L.lPtr + 80#64) L.ptPtr ⋆ cell64 (L.lPtr + 88#64) L.sgnPtr ⋆
          cell64 (L.lPtr + 96#64) (BitVec.ofNat 64 llL) ⋆
          cell64 (L.lPtr + 104#64) (BitVec.ofNat 64 padL)) ⋆ _) m3)
      have hLH : (VkCad3dLiftCtxHdrAt L.lPtr L.aPtr L.bPtr L.basePtr L.smPtr L.zPtr L.c3Ptr
          L.scrPtr L.ptPtr L.sgnPtr base0.length L.cCap L.sCap llL padL ⋆ _) m3 :=
        sep_iff.mpr ⟨ma, mb, ua, da, ⟨hNbLt, hcCL, hsCL, hllL, hpadLL, hca⟩, hcb⟩
      simp only [List.nil_append, List.drop_zero, VkCad3dCell3ArrayAt, Nat.mul_zero,
        BitVec.add_zero, Nat.sub_zero]
      obtain ⟨ma', mb', ua', da', hca', hcb'⟩ := sep_iff.mp (fperm% hLH :
        ((VkCad3dLiftCtxHdrAt L.lPtr L.aPtr L.bPtr L.basePtr L.smPtr L.zPtr L.c3Ptr L.scrPtr
            L.ptPtr L.sgnPtr base0.length L.cCap L.sCap llL padL ⋆
          VkCad3dBaseCell2DArrayAt L.basePtr base0 ⋆ emp ⋆
          VkCad3dCell3Slots L.c3Ptr L.cCap ⋆
          VkCad3dWord64Slots L.scrPtr L.sCap ⋆ VkCad3dRatPt3Slot L.ptPtr ⋆
          VkCad3dWord64Slots L.sgnPtr 2 ⋆ VkCad3dBaseSample2DArrayAt L.smPtr samps ⋆
          cell64 (L.ctxPtr + 24#64) L.asPtr ⋆ cell64 (L.ctxPtr + 32#64) L.riPtr ⋆
          cell64 (L.ctxPtr + 40#64) L.roPtr ⋆ cell64 (L.ctxPtr + 72#64) (BitVec.ofNat 64 nc0) ⋆
          cell64 (L.ctxPtr + 80#64) (BitVec.ofNat 64 op) ⋆
          VkCad3dAdjSheetOutHdrAt L.asPtr L.adPtr L.shPtr L.eaPtr L.esPtr
            L.aCap na0 L.shCap ns0 exAdjs.length exSheets.length p0A p1A ⋆
          VkCad3dAdjSlots L.adPtr L.aCap ⋆ VkCad3dU32x8Slots L.shPtr L.shCap ⋆
          VkCad3dWord64Slots L.riPtr 4 ⋆
          cell64 (L.riPtr + 32#64) L.brPtr ⋆
          cell64 (L.riPtr + 40#64) (BitVec.ofNat 64 branches.length) ⋆
          cell64 (L.riPtr + 48#64) L.scPtr ⋆
          cell64 (L.riPtr + 56#64) (BitVec.ofNat 64 sectors.length) ⋆
          cell64 (L.riPtr + 64#64) L.vtPtr ⋆
          cell64 (L.riPtr + 72#64) (BitVec.ofNat 64 verts.length) ⋆
          cell64 (L.riPtr + 80#64) L.inPtr ⋆
          cell64 (L.riPtr + 88#64) (BitVec.ofNat 64 incids.length) ⋆
          VkCad3dWord64Slots (L.riPtr + 96#64) 1 ⋆
          VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
          VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆ VkCad3dU32x8Slots L.twPtr L.tCapOut) ⋆
          (_ ⋆ R)) m3)
      exact sep_iff.mpr ⟨ma', mb', ua', da', hca', ⟨_, hcb'⟩⟩
    · obtain ⟨hbLe, hCurLe, bsDone, csDone, ll, hBsLen, hCsLen, hZPrev, hLiftPrev, hMemS⟩ := hInv
      have hCurBv : (BitVec.ofNat 64 cur).toNat = cur := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hBBv : (BitVec.ofNat 64 b).toNat = b := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hCurLen : (bsDone ++ base0.drop b).length = base0.length := by simp [hBsLen]; omega
      refine Or.inr ⟨hLNe, L.aPtr, L.bPtr, L.basePtr, L.smPtr, L.zPtr, L.c3Ptr, L.scrPtr, L.ptPtr,
        L.sgnPtr, solA, solB, bsDone ++ base0.drop b, samps, zStacks, L.cCap, L.sCap, ll, padL, _,
        hANe, hBNe, hBaseNe, hSmNe, hZNe, hC3Ne, hScrNe, hPtNe, hSgnNe, hSgn8Ne,
        by rw [hCurLen, hLenBS], by rw [hCurLen, hZLen], hCCapLt, by rw [hCurBv]; exact hCurLe,
        by rw [hCurLen, hCurBv]; fperm hMemS,
        fun m1 P h1 => by
          have hRo1 := hRoOfHasR m1 _ (fperm% h1)
          exact ⟨hRo1.1, hRo1.2.1, vk_cad3d_sampArr_ro (fperm% h1), hRo1.2.2.2.1⟩,
        fun rc3 mS' hRng3 hIff3 hOk3 _ => ?_⟩
      by_cases hrc3 : rc3 = 1#64
      · simp only [hrc3, ↓reduceIte]
        obtain ⟨hPre3, _⟩ := hIff3.mp hrc3
        obtain ⟨cs, hLift1, hCsEq, hMemS'⟩ := hOk3 hrc3
        rw [hBBv] at hCsEq
        rw [hBBv, hCurBv] at hPre3 hLift1 hMemS'
        have hSlLe : cur + cs.length ≤ L.cCap := by
          have := hPre3.2.2.2.2.2.2.2.2.2.2.1; omega
        have hZVb : VkCad3dZStackValid (zStacks.getD b default) := hPre3.2.2.2.2.2.2.2.2.2.1
        have hBaseGet : (bsDone ++ base0.drop b).getD b default = base0.getD b default := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hBsLen, Nat.sub_self, List.getElem?_drop,
            Nat.add_zero]
        have hBaseSet : (bsDone ++ base0.drop b).set b
            { (bsDone ++ base0.drop b).getD b default with
              stackFirst := cur, stackLen := cs.length } =
            (bsDone ++ [{ base0.getD b default with
                          stackFirst := cur, stackLen := cs.length }]) ++ base0.drop (b + 1) := by
          rw [hBaseGet]
          have hDrop : base0.drop b = base0[b]'hbLt :: base0.drop (b + 1) :=
            List.drop_eq_getElem_cons hbLt
          have hSetMid : ∀ (pre suf : List AtotalBaseCell2DModel) (x y : AtotalBaseCell2DModel),
              (pre ++ x :: suf).set pre.length y = (pre ++ [y]) ++ suf := fun pre suf x y => by
            induction pre with | nil => rfl | cons a t ih => simp [ih]
          rw [hDrop]
          have hS := hSetMid bsDone (base0.drop (b + 1)) (base0[b]'hbLt)
            { base0.getD b default with stackFirst := cur, stackLen := cs.length }
          rwa [hBsLen] at hS
        have hLiftNext : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks 0 0 (b + 1) =
            some (bsDone ++ [{ base0.getD b default with
                               stackFirst := cur, stackLen := cs.length }], csDone ++ cs) := by
          have := vkCad3d_liftAllStacksAux_snoc solA solB base0 samps zStacks b 0 0 bsDone csDone
            cs hLiftPrev (by simpa [hCsLen] using hLift1)
          simpa [hCsLen] using this
        dsimp only at hMemS'; rw [← hCsEq, hBaseSet, hCurLen] at hMemS'
        have hLSl : loadVal mS' i64 (L.lPtr + 96#64) = some (BitVec.ofNat 64 cs.length) :=
          (vk_cad3d_liftHdr_loads (fperm% hMemS')).2.2
        refine ⟨cs.length, by omega, by omega, hLSl, by omega, hSlLe,
          bsDone ++ [{ base0.getD b default with stackFirst := cur, stackLen := cs.length }],
          csDone ++ cs, cs.length, by simp [hBsLen], by simp [hCsLen], fun j hj => ?_, hLiftNext,
          ?_⟩
        · by_cases hjb : j < b
          · exact hZPrev j hjb
          · have : j = b := by omega
            subst this; exact hZVb
        · rw [vk_cad3d_cell3Arr_append, hCsLen]; fperm hMemS'
      · simp only [hrc3, ↓reduceIte]; exact fun h => h.elim
    · obtain ⟨_, hCurLe, bsDone, csDone, ll, hBsLen, hCsLen, hZAll, hLiftAll, hMemS⟩ := hInv
      subst hbEq
      have hLiftDone : vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (bsDone, csDone) :=
        hLiftAll
      rw [List.drop_length, List.append_nil] at hMemS
      have hNcSlot : (VkCad3dWord64Slots (L.ctxPtr + 72#64) 1 ⋆ _) mS :=
        vk_cad3d_word1_of_cell (fperm% hMemS : (cell64 (L.ctxPtr + 72#64) _ ⋆ _) mS)
      refine ⟨L.c3Ptr, L.basePtr, _, hNcSlot, fun m4 hm4 => ?_⟩
      have hLM4 := vk_cad3d_liftHdr_loads (fperm% hm4)
      refine ⟨hLM4.1, hLM4.2.1, loadVal_cell64 (fperm% hm4), ?_⟩
      have hCur64 : cur < 2 ^ 64 := by omega
      refine Or.inr ⟨hBaseNe, hC3Ne, hAsNe, bsDone, csDone, exAdjs, exSheets, L.adPtr, L.shPtr,
        L.eaPtr, L.esPtr, L.aCap, na0, L.shCap, ns0, p0A, p1A, _,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNbLt, hBsLen],
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hCsLen],
        hACapLt, hShCapLt, hEaNe, hEsNe, hAdNe, hShNe, by fperm hm4,
        fun m1 P h1 => by
          have hRo1 := hRoOfHasR m1 _ (fperm% h1)
          exact ⟨vk_cad3d_baseArr_ro (fperm% h1), vk_cad3d_cell3Arr_ro (fperm% h1),
            hRo1.2.2.2.2.1, hRo1.2.2.2.2.2.1⟩,
        fun rc4 m5 hRng4 hIff4 hOk4 _ => ?_⟩
      by_cases hrc4 : rc4 = 1#64
      · simp only [hrc4, ↓reduceIte]
        obtain ⟨hPart, hExA, _, hExS, hACapM, hShCapM, hALe, hSLe⟩ := hIff4.mp hrc4
        have hMem5 := hOk4 hrc4
        let adjs := (vkCad3dBuildAdjsAndSheets bsDone csDone exAdjs exSheets).1
        let sheets := (vkCad3dBuildAdjsAndSheets bsDone csDone exAdjs exSheets).2
        have hALt : adjs.length < 2 ^ 64 := by
          dsimp only [adjs]; unfold vkCad3dMaxAdjs at hACapM; omega
        have hSLt : sheets.length < 2 ^ 64 := by
          dsimp only [sheets]; unfold vkCad3dMaxSheets at hShCapM; omega
        refine ⟨L.adPtr, L.shPtr, adjs.length, sheets.length, _, hALt, hSLt, by fperm hMem5,
          fun mx P hP => by
            have hA := vk_cad3d_asHdr_loads (fperm% hP)
            exact ⟨loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
              loadVal_cell64 (fperm% hP), hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩,
          fun m6 hm6 => ?_⟩
        have hLM6 := vk_cad3d_liftHdr_loads (fperm% hm6)
        have hRegInRo : ∀ (mx : Mem 64) (P : Mem 64 → Prop),
            (P ⋆ cell64 L.riPtr L.adPtr ⋆
              cell64 (L.riPtr + 8#64) (BitVec.ofNat 64 adjs.length) ⋆
              cell64 (L.riPtr + 16#64) L.shPtr ⋆
              cell64 (L.riPtr + 24#64) (BitVec.ofNat 64 sheets.length) ⋆
              cell64 (L.riPtr + 32#64) L.brPtr ⋆
              cell64 (L.riPtr + 40#64) (BitVec.ofNat 64 branches.length) ⋆
              cell64 (L.riPtr + 48#64) L.scPtr ⋆
              cell64 (L.riPtr + 56#64) (BitVec.ofNat 64 sectors.length) ⋆
              cell64 (L.riPtr + 64#64) L.vtPtr ⋆
              cell64 (L.riPtr + 72#64) (BitVec.ofNat 64 verts.length) ⋆
              cell64 (L.riPtr + 80#64) L.inPtr ⋆
              cell64 (L.riPtr + 88#64) (BitVec.ofNat 64 incids.length) ⋆
              cell64 (L.riPtr + 96#64) (BitVec.ofNat 64 op) ⋆
              VkCad3dAdjArrayAt L.adPtr adjs ⋆ VkCad3dSheetArrayAt L.shPtr sheets ⋆
              HasR) mx →
            VkCad3dRegInRoAt L.riPtr adjs sheets branches sectors verts incids op mx := by
          intro mx P hP
          have hRo1 := hRoOfHasR mx _ (fperm% hP)
          exact ⟨L.adPtr, L.shPtr, L.brPtr, L.scPtr, L.vtPtr, L.inPtr,
            fun h => hAdNe (by dsimp only [adjs] at h; omega),
            fun h => hShNe (by dsimp only [sheets] at h; omega), hBrNe, hScNe, hVtNe, hInNe,
            by dsimp only [adjs]; unfold vkCad3dMaxAdjs at hACapM; omega,
            by dsimp only [sheets]; unfold vkCad3dMaxSheets at hShCapM; omega,
            hBrLt, hScLt, hVtLt, hInLt, by omega,
            loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
            loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
            loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
            loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP), loadVal_cell64 (fperm% hP),
            loadVal_cell64 (fperm% hP), vk_cad3d_adjArr_ro (fperm% hP),
            vk_cad3d_sheetArr_ro (fperm% hP),
            hRo1.2.2.2.2.2.2.1, hRo1.2.2.2.2.2.2.2.1, hRo1.2.2.2.2.2.2.2.2.1,
            hRo1.2.2.2.2.2.2.2.2.2⟩
        have hSt4aMem := (fperm% hm6 : (VkCad3dCell3ArrayAt L.c3Ptr csDone ⋆
          VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut nbO L.tCapOut ntO nkO padR ⋆
          VkCad3dU32x8Slots L.bfPtr L.bCapOut ⋆ _) m6)
        refine ⟨hLM6.1, hLM6.2.1, loadVal_cell64 (fperm% hm6), loadVal_cell64 (fperm% hm6),
          Or.inr ⟨hBaseNe, hC3Ne, hRiNe, hRoNe, bsDone, csDone, adjs, sheets, branches, sectors,
            verts, incids, L.bfPtr, L.twPtr, op, L.bCapOut, nbO, L.tCapOut, ntO, nkO, padR, _,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNbLt, hBsLen],
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hCsLen],
            hBOutLt, hBfNe, hSt4aMem,
            fun m1 P h1 => ⟨vk_cad3d_baseArr_ro (fperm% h1), hRegInRo m1 _ (fperm% h1)⟩,
            fun rc5 m7 hRng5 hIff5 hOk5 _ => ?_⟩⟩
        by_cases hrc5 : rc5 = 1#64
        · simp only [hrc5, ↓reduceIte]
          have hMem7 := hOk5 hrc5
          let cells' := atotalRegularizeBool3D bsDone csDone adjs op
          have hC3LenEq : cells'.length = csDone.length := by
            have hP : ∀ (cs : List AtotalCadCell3Model) (ads : List AtotalCadAdjModel),
                (atotalPropagateClosure cs ads).length = cs.length := by
              intro cs ads; induction ads generalizing cs with
              | nil => rfl
              | cons ad rest ih =>
                unfold atotalPropagateClosure at ih ⊢; simp only [List.foldl_cons]; rw [ih]
                unfold atotalPropAdjStep; split <;> simp
            unfold cells' atotalRegularizeBool3D atotalClassifyOpenCells
            rw [hP, List.length_map]
          have hLM7 := vk_cad3d_liftHdr_loads (fperm% hMem7)
          have hSt4bMem := (fperm% hMem7 :
            (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut
               (atotalExtractRegBoundary cells' sheets).length L.tCapOut ntO
               (vkCad3dCountKilledLow bsDone cells') padR ⋆
             VkCad3dU32x8Slots L.twPtr L.tCapOut ⋆ _) m7)
          refine ⟨hLM7.2.1, loadVal_cell64 (fperm% hMem7), loadVal_cell64 (fperm% hMem7),
            Or.inr ⟨hC3Ne, hRiNe, hRoNe, cells', adjs, sheets, branches, sectors, verts, incids,
              L.bfPtr, L.twPtr, op, L.bCapOut, (atotalExtractRegBoundary cells' sheets).length,
              L.tCapOut, ntO, vkCad3dCountKilledLow bsDone cells', padR, _,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCur64, hC3LenEq, hCsLen],
              hTOutLt, hTwNe, hSt4bMem,
              fun m1 P h1 => ⟨vk_cad3d_cell3Arr_ro (fperm% h1), hRegInRo m1 _ (fperm% h1)⟩,
              fun rc6 m8 _ hIff6 hOk6 _ h1 => ?_⟩⟩
          obtain ⟨_, _, hBrWf, hRings, hStars, _, _⟩ := hIff6.mp h1
          have hMem8 := hOk6 h1
          let bnd := atotalExtractRegBoundary cells' sheets
          let twins := atotalDecomposeAllPinches cells' branches sectors
          obtain ⟨ma, mb, ua, da, hOutBufs, hRest8⟩ := sep_iff.mp (fperm% hMem8 :
            ((VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut bnd.length L.tCapOut
                twins.length (vkCad3dCountKilledLow bsDone cells') padR ⋆
              VkCad3dBndFaceArrayAt L.bfPtr bnd ⋆
              VkCad3dPinchTwinArrayAt L.twPtr twins) ⋆ (HasR ⋆ _)) m8)
          obtain ⟨mc, md, uc, dc, ⟨Rest, hRR⟩, _⟩ := sep_iff.mp hRest8
          have hKeepR : ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
              (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut bnd.length L.tCapOut
                 twins.length (vkCad3dCountKilledLow bsDone cells') padOut ⋆
               VkCad3dBndFaceArrayAt L.bfPtr bnd ⋆
               VkCad3dPinchTwinArrayAt L.twPtr twins ⋆ MutRest ⋆ R) m8 :=
            ⟨padR, Eq md ⋆ Rest, by
              have h1' : ((VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut bnd.length
                    L.tCapOut twins.length (vkCad3dCountKilledLow bsDone cells') padR ⋆
                  VkCad3dBndFaceArrayAt L.bfPtr bnd ⋆
                  VkCad3dPinchTwinArrayAt L.twPtr twins) ⋆
                ((Rest ⋆ R) ⋆ Eq md)) m8 :=
                sep_iff.mpr ⟨ma, mb, ua, da, hOutBufs, sep_iff.mpr ⟨mc, md, uc, dc, hRR, rfl⟩⟩
              fperm h1'⟩
          have hCx : vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets =
              some { base := bsDone, samples := samps, cells3 := csDone,
                     adjs := adjs, sheets := sheets } := by
            unfold vkCad3dBuildComplex; dsimp only; rw [hLiftDone]
          exact ⟨{ base := bsDone, samples := samps, cells3 := csDone,
                   adjs := adjs, sheets := sheets },
            hFibV, fun b hb => by
              have hb0 : b < base0.length := by dsimp only [base0]; omega
              have hG : zStacks.getD b default = zStacks[b]'hb := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
              rw [← hG]; exact hZAll b hb0,
            hCx, hPart.2.2.2.1, Nat.le_trans hALe hACapM, Nat.le_trans hSLe hShCapM,
            hExA, hExS, hBrWf, hRings, hStars, hKeepR⟩
        · simp only [hrc5, ↓reduceIte]; exact fun h => h.elim
      · simp only [hrc4, ↓reduceIte]; exact fun h => h.elim
  · simp only [hrc2, ↓reduceIte]; exact fun h => h.elim

end

/-! ## 5. Concrete Non-Vacuity `rc = 1#64` Machine-Code Execution Witnesses -/

@[expose] public section

/-- Concrete unit sphere surface (`r = 100`, `frameScale = 1`) for non-vacuity witness. -/
def witVkAbSphere : VkabSurfModel :=
  { surfId := 0, kind := vkabSurfSphere, frameScale := 1
  , cx := 0, cy := 0, cz := 0, ux := 1, uy := 0, uz := 0
  , vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1, r1 := 100, r2 := 0 }

/-- Concrete 1-leaf sphere CSG solid descriptor (`VkabSolidDescValid`). -/
def witVkAbSol : VkabSolidDescModel :=
  { surfs := [witVkAbSphere], nodes := [⟨vkabCsgLeaf, 0, 0, 0, 0, 0⟩] }

/-- Concrete origin query point `(0, 0, 0)` strictly inside `witVkAbSol`. -/
def witVkAbPt : VkabPt3Model := ⟨0, 0, 0⟩

/-- Self-contained 272-byte pointer-linked payload for `brep_vkab_classify_point_csg` at `base`:
* `[0..32)`: `BrepVkabSolidDesc` (`sPtr = base + 32`, `nPtr = base + 160`, counts `1, 1`)
* `[32..160)`: `BrepVkabSurf` (`witVkAbSphere`)
* `[160..224)`: `BrepVkabCsgNode` (leaf `surfIdx = 0`, `inward = 0`, `hasSlab = 0`)
* `[224..256)`: `BrepVkabPt3` (`(0, 0, 0)`)
* `[256..264)`: 8-byte scratch word (`scrPtr = base + 256`)
* `[264..272)`: 8-byte output class word (`outPtr = base + 264`). -/
def witVkAbPayload (base : BitVec 64) : List UInt8 :=
  let roHdr :=
    vkEncU64 (base + 32#64) ++ vkEncU64 1#64 ++ vkEncU64 (base + 160#64) ++ vkEncU64 1#64
  let roSurf :=
    vkEncU32 0#32 ++ vkEncU32 3#32 ++ vkEncU64 1#64 ++
    vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++
    vkEncU64 1#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++
    vkEncU64 0#64 ++ vkEncU64 1#64 ++ vkEncU64 0#64 ++
    vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 1#64 ++
    vkEncU64 100#64 ++ vkEncU64 0#64
  let roNode := List.replicate 64 0
  let roPt := List.replicate 32 0
  let mutSlots := List.replicate 16 0
  roHdr ++ roSurf ++ roNode ++ roPt ++ mutSlots

/-- Canonical orthonormal `BrepStepV3Frame` (`orig = 0, ax = (0,0,10^6), ref = (10^6,0,0)`). -/
def witStepV3Frame : StepV3FrameModel :=
  ⟨⟨0, 0, 0⟩, ⟨0, 0, 1000000⟩, ⟨1000000, 0, 0⟩⟩

/-- 72-byte encoded `witStepV3Frame` payload for `brep_stepv3_check_ax2`. -/
def witStepV3Ax2Payload : List UInt8 :=
  vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++
  vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 (BitVec.ofNat 64 1000000) ++
  vkEncU64 (BitVec.ofNat 64 1000000) ++ vkEncU64 0#64 ++ vkEncU64 0#64

/-- Concrete outer sphere (`R = 10`, origin `(0, 0, 0)`, identity frame) for `brepVkCad3dImg`
non-vacuity `ByteSteps` execution witness. -/
def witCad3dOuterSph : VkCad3dPrimDescModel :=
  { kind := vkCad3dPrimSphere, frameScale := 1, cx := 0, cy := 0, cz := 0
  , ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
  , r1 := 10, r2 := 0, z0 := 0, z1 := 0
  , bminX := -10, bminY := -10, bminZ := -10, bmaxX := 10, bmaxY := 10, bmaxZ := 10 }

/-- Concrete inner sphere (`R = 3`, origin `(0, 0, 0)`, identity frame) strictly inside
`witCad3dOuterSph` with clearance `eps = 1`. -/
def witCad3dInnerSph : VkCad3dPrimDescModel :=
  { kind := vkCad3dPrimSphere, frameScale := 1, cx := 0, cy := 0, cz := 0
  , ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
  , r1 := 3, r2 := 0, z0 := 0, z1 := 0
  , bminX := -3, bminY := -3, bminZ := -3, bmaxX := 3, bmaxY := 3, bmaxZ := 3 }

/-- 24-word (`i64`) representation of a `BrepVkcad3dPrimDesc`. -/
def vkCad3dPrimWords (p : VkCad3dPrimDescModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 p.kind, BitVec.ofNat 64 p.frameScale,
    BitVec.ofInt 64 p.cx, BitVec.ofInt 64 p.cy, BitVec.ofInt 64 p.cz,
    BitVec.ofInt 64 p.ux, BitVec.ofInt 64 p.uy, BitVec.ofInt 64 p.uz,
    BitVec.ofInt 64 p.vx, BitVec.ofInt 64 p.vy, BitVec.ofInt 64 p.vz,
    BitVec.ofInt 64 p.wx, BitVec.ofInt 64 p.wy, BitVec.ofInt 64 p.wz,
    BitVec.ofInt 64 p.r1, BitVec.ofInt 64 p.r2,
    BitVec.ofInt 64 p.z0, BitVec.ofInt 64 p.z1,
    BitVec.ofInt 64 p.bminX, BitVec.ofInt 64 p.bminY, BitVec.ofInt 64 p.bminZ,
    BitVec.ofInt 64 p.bmaxX, BitVec.ofInt 64 p.bmaxY, BitVec.ofInt 64 p.bmaxZ ]

/-- Encode one 192-byte `BrepVkcad3dPrimDesc` (`24 × i64`). -/
def vkEncCad3dPrim (p : VkCad3dPrimDescModel) : List UInt8 :=
  (vkCad3dPrimWords p).flatMap vkEncU64

/-- Position-independent 384-byte payload (`witCad3dOuterSph` at `[0..192)` and `witCad3dInnerSph`
at `[192..384)`) for `brep_vkcad3d_check_convex_containment` on `brepVkCad3dImg`. -/
def witCad3dSphContPayload : List UInt8 :=
  vkEncCad3dPrim witCad3dOuterSph ++ vkEncCad3dPrim witCad3dInnerSph

end

private theorem vk_encU64_len (v : BitVec 64) : (vkEncU64 v).length = 8 := by
  simp [vkEncU64, Int.toBytes_length]

private theorem vk_encU32_len (v : BitVec 32) : (vkEncU32 v).length = 4 := by
  simp [vkEncU32, Int.toBytes_length]

private theorem vk_encU64_cell (p v : BitVec 64) : Eq ((vkEncU64 v).At p) = cell64 p v := rfl

private theorem vk_flatMap_encU64_len (ws : List (BitVec 64)) :
    (ws.flatMap vkEncU64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.flatMap_cons, List.length_append, vk_encU64_len, ih,
      List.length_cons]; omega

private theorem vk_encCad3dPrim_len (p : VkCad3dPrimDescModel) :
    (vkEncCad3dPrim p).length = 192 := by
  rw [vkEncCad3dPrim, vk_flatMap_encU64_len]; rfl

private theorem vk_encU64_list_at (ptr : BitVec 64) (ws : List (BitVec 64))
    (hLen : 8 * ws.length ≤ 2 ^ 64) :
    Eq ((ws.flatMap vkEncU64).At ptr) = array64 ptr ws := by
  induction ws generalizing ptr with
  | nil =>
    funext m; apply propext
    rw [array64_nil, emp_iff, List.flatMap_nil, list_At_nil_eq_empty]; exact eq_comm
  | cons w rest ih =>
    simp only [List.flatMap_cons, array64]
    have hL : (vkEncU64 w).length + (rest.flatMap vkEncU64).length ≤ 2 ^ 64 := by
      rw [vk_encU64_len, vk_flatMap_encU64_len]; simp at hLen; omega
    rw [Mem.At_append_sep (vkEncU64 w) (rest.flatMap vkEncU64) ptr hL, vk_encU64_len,
      vk_encU64_cell, show ptr + BitVec.ofNat 64 8 = ptr + 8#64 from rfl,
      ih (ptr + 8#64) (by simp at hLen; omega)]
    rfl

private theorem vk_array64_load_i {ptr : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    loadVal m i64 (ptr + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  induction ws generalizing ptr i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array64] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell64 (fperm% hm : (cell64 ptr w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : ptr + 8#64 + BitVec.ofNat 64 (8 * j) = ptr + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (array64 (ptr + 8#64) rest ⋆ _) m)

private theorem vk_encCad3dPrim_roAt {p : VkCad3dPrimDescModel} {ptr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : p.kind < 2 ^ 64) (hs : p.frameScale < 2 ^ 64)
    (hcx : vkCad3dInI64 p.cx) (hcy : vkCad3dInI64 p.cy) (hcz : vkCad3dInI64 p.cz)
    (hux : vkCad3dInI64 p.ux) (huy : vkCad3dInI64 p.uy) (huz : vkCad3dInI64 p.uz)
    (hvx : vkCad3dInI64 p.vx) (hvy : vkCad3dInI64 p.vy) (hvz : vkCad3dInI64 p.vz)
    (hwx : vkCad3dInI64 p.wx) (hwy : vkCad3dInI64 p.wy) (hwz : vkCad3dInI64 p.wz)
    (hr1 : vkCad3dInI64 p.r1) (hr2 : vkCad3dInI64 p.r2)
    (hz0 : vkCad3dInI64 p.z0) (hz1 : vkCad3dInI64 p.z1)
    (hmnx : vkCad3dInI64 p.bminX) (hmny : vkCad3dInI64 p.bminY) (hmnz : vkCad3dInI64 p.bminZ)
    (hmxx : vkCad3dInI64 p.bmaxX) (hmxy : vkCad3dInI64 p.bmaxY) (hmxz : vkCad3dInI64 p.bmaxZ)
    (hm : (Eq ((vkEncCad3dPrim p).At ptr) ⋆ R) m) :
    VkCad3dPrimDescRoAt ptr p m := by
  have hLenW : (vkCad3dPrimWords p).length = 24 := rfl
  rw [vkEncCad3dPrim, vk_encU64_list_at ptr (vkCad3dPrimWords p) (by rw [hLenW]; decide)] at hm
  have ld := fun (i : Nat) (hi : i < (vkCad3dPrimWords p).length) => vk_array64_load_i hi hm
  exact ⟨hk, hs, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz,
    hr1, hr2, hz0, hz1, hmnx, hmny, hmnz, hmxx, hmxy, hmxz,
    by simpa [vkCad3dPrimWords] using ld 0 (by rw [hLenW]; decide),
    ld 1 (by rw [hLenW]; decide), ld 2 (by rw [hLenW]; decide),
    ld 3 (by rw [hLenW]; decide), ld 4 (by rw [hLenW]; decide),
    ld 5 (by rw [hLenW]; decide), ld 6 (by rw [hLenW]; decide),
    ld 7 (by rw [hLenW]; decide), ld 8 (by rw [hLenW]; decide),
    ld 9 (by rw [hLenW]; decide), ld 10 (by rw [hLenW]; decide),
    ld 11 (by rw [hLenW]; decide), ld 12 (by rw [hLenW]; decide),
    ld 13 (by rw [hLenW]; decide), ld 14 (by rw [hLenW]; decide),
    ld 15 (by rw [hLenW]; decide), ld 16 (by rw [hLenW]; decide),
    ld 17 (by rw [hLenW]; decide), ld 18 (by rw [hLenW]; decide),
    ld 19 (by rw [hLenW]; decide), ld 20 (by rw [hLenW]; decide),
    ld 21 (by rw [hLenW]; decide), ld 22 (by rw [hLenW]; decide),
    ld 23 (by rw [hLenW]; decide)⟩

private theorem vk_payload_split (base : BitVec 64) :
    let roBytes := (witVkAbPayload base).take 256
    (VkabWord64Slots (base + 256#64) 1 ⋆ VkabWord64Slots (base + 264#64) 1 ⋆
      Eq (roBytes.At base)) ((witVkAbPayload base).At base) := by
  have hLen : (witVkAbPayload base).length = 272 := by
    simp [witVkAbPayload, vk_encU64_len, vk_encU32_len]
  have hRoLen : ((witVkAbPayload base).take 256).length = 256 := List.length_take_of_le (by omega)
  have hDrop : (witVkAbPayload base).drop 256 = List.replicate 16 0 := by
    unfold witVkAbPayload
    have hPreLen : (vkEncU64 (base + 32#64) ++ vkEncU64 1#64 ++ vkEncU64 (base + 160#64) ++
        vkEncU64 1#64 ++ (vkEncU32 0#32 ++ vkEncU32 3#32 ++ vkEncU64 1#64 ++ vkEncU64 0#64 ++
        vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 1#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++
        vkEncU64 0#64 ++ vkEncU64 1#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++ vkEncU64 0#64 ++
        vkEncU64 1#64 ++ vkEncU64 100#64 ++ vkEncU64 0#64) ++
        List.replicate 64 0 ++ List.replicate 32 0).length = 256 := by
      simp [vk_encU64_len, vk_encU32_len]
    rw [← hPreLen, List.drop_left]
  have hCat : witVkAbPayload base = (witVkAbPayload base).take 256 ++ List.replicate 16 0 := by
    rw [← hDrop]; exact (List.take_append_drop 256 _).symm
  have hRep16 : List.replicate 16 (0 : UInt8) = vkEncU64 0#64 ++ vkEncU64 0#64 := by decide
  have hSep1 := Mem.At_append_sep ((witVkAbPayload base).take 256) (List.replicate 16 0) base
    (by rw [hRoLen]; decide)
  rw [← hCat, hRoLen, hRep16] at hSep1
  have hSep2 := Mem.At_append_sep (vkEncU64 0#64) (vkEncU64 0#64) (base + 256#64)
    (by simp [vk_encU64_len])
  rw [vk_encU64_len, vk_encU64_cell, vk_encU64_cell,
      show base + 256#64 + 8#64 = base + 264#64 by rw [BitVec.add_assoc]; rfl] at hSep2
  rw [hSep2] at hSep1
  have hm : (Eq (((witVkAbPayload base).take 256).At base) ⋆
      (cell64 (base + 256#64) 0#64 ⋆ cell64 (base + 264#64) 0#64))
      ((witVkAbPayload base).At base) := by
    have h0 : Eq ((witVkAbPayload base).At base) ((witVkAbPayload base).At base) := rfl
    rwa [hSep1] at h0
  have hSlot1 : ∀ {p : BitVec 64} {R : Mem 64 → Prop} {mx : Mem 64},
      (cell64 p 0#64 ⋆ R) mx → (VkabWord64Slots p 1 ⋆ R) mx := by
    intro p R mx hm'
    simp only [VkabWord64Slots]
    have h1 : ((fun m => ∃ w, cell64 p w m) ⋆ R) mx := sep_mono (fun _ h => ⟨0#64, h⟩) hm'
    fperm h1
  have hB := hSlot1 (fperm% hm : (cell64 (base + 256#64) 0#64 ⋆ _) _)
  have hC := hSlot1 (fperm% hB : (cell64 (base + 264#64) 0#64 ⋆ _) _)
  dsimp only; fperm hC

public section

theorem witVkAbSol_valid : VkabSolidDescValid witVkAbSol := by
  refine ⟨by decide, by decide, by decide, by decide, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp [witVkAbSol] at hi; omega
  subst hi0
  simp [witVkAbSol, witVkAbSphere, VkabCsgNodeValid, VkabSurfValid, vkabInCoord, vkabInFrame,
    vkabCoordBound, vkabFrameScaleMaxI, vkabFrameScaleMax, vkabSurfTorus, vkabSurfCylinder,
    vkabSurfSphere, vkabSurfCone, vkabCsgLeaf]

theorem witVkAbClassify_eq_inside :
    vkabClassifyPointCsg witVkAbSol witVkAbPt = vkabClassInside := by
  decide

theorem witVkAbPayload_length (base : BitVec 64) : (witVkAbPayload base).length = 272 := by
  simp [witVkAbPayload, vk_encU64_len, vk_encU32_len]

theorem witStepV3Frame_valid : StepV3FrameValid witStepV3Frame := by
  simp [witStepV3Frame, StepV3FrameValid, stepV3DirMax]

theorem witStepV3Ax2Payload_length : witStepV3Ax2Payload.length = 72 := by
  simp [witStepV3Ax2Payload, vk_encU64_len]

theorem witStepV3Ax2Payload_decode :
    decodeStepV3Frame? witStepV3Ax2Payload = some witStepV3Frame := by
  decide

theorem witCad3dSphCont_valid :
    VkCad3dConvexContained witCad3dOuterSph witCad3dInnerSph 1 := by
  simp [witCad3dOuterSph, witCad3dInnerSph, VkCad3dConvexContained, vkCad3dPrimValidA,
    vkCad3dPrimCoordsBounded, vkCad3dInCoord, vkCad3dCoordBound, vkabFrameScaleMax,
    vkCad3dPrimBox, vkCad3dPrimSphere, vkCad3dPrimTorus, vkCad3dPtInConvexPrimBool]

theorem witCad3dSphContPayload_length : witCad3dSphContPayload.length = 384 := by
  simp [witCad3dSphContPayload, vk_encCad3dPrim_len]

/-- Concrete position-independent 384-byte payload `witCad3dSphContPayload` satisfies
`brepVKernelCad3DUnit.nativeSpec` for `brep_vkcad3d_check_convex_containment`, returning
`rc = 1#64` (`BREP_OK`) and certifying exact `CReal³` interior sphere containment! -/
theorem witCad3dCheckConvexContainment_nativeSpec_ok (base : BitVec 64)
    (hNe : base ≠ 0#64 ∧ base + 192#64 ≠ 0#64) :
    brepVKernelCad3DUnit.nativeSpec "brep_vkcad3d_check_convex_containment"
      vkCad3dCheckConvexContainmentNativeArgs
      (base, base + 192#64, 1#64, ())
      (witCad3dSphContPayload.At base)
      (fun rets _ =>
        rets.1 = 1#64 ∧
        ∀ p : Pt3, vkabSolidSet3 (vkCad3dPrimToSolidDesc witCad3dInnerSph) p →
          Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc witCad3dOuterSph)) p)
      (fun _ _ _ _ => False) := by
  have hSep : (Eq ((vkEncCad3dPrim witCad3dOuterSph).At base) ⋆
      Eq ((vkEncCad3dPrim witCad3dInnerSph).At (base + 192#64)))
      (witCad3dSphContPayload.At base) := by
    have h0 : Eq (witCad3dSphContPayload.At base) (witCad3dSphContPayload.At base) := rfl
    have hS := Mem.At_append_sep (vkEncCad3dPrim witCad3dOuterSph)
      (vkEncCad3dPrim witCad3dInnerSph) base
      (by rw [vk_encCad3dPrim_len, vk_encCad3dPrim_len]; decide)
    rw [vk_encCad3dPrim_len] at hS
    exact hS ▸ h0
  have hI : ∀ {z : Int}, -100 ≤ z → z ≤ 100 → vkCad3dInI64 z := fun h1 h2 => by
    unfold vkCad3dInI64; omega
  have hRoA : VkCad3dPrimDescRoAt base witCad3dOuterSph (witCad3dSphContPayload.At base) :=
    vk_encCad3dPrim_roAt (by decide) (by decide)
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) hSep
  have hRoB : VkCad3dPrimDescRoAt (base + 192#64) witCad3dInnerSph
      (witCad3dSphContPayload.At base) :=
    vk_encCad3dPrim_roAt (by decide) (by decide)
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (hI (by decide) (by decide)) (hI (by decide) (by decide))
      (hI (by decide) (by decide)) (fperm% hSep)
  have hOrthoA : witCad3dOuterSph.kind = vkCad3dPrimSphere →
      vkCad3dPrimFrameOrtho witCad3dOuterSph := fun _ => by
    simp [witCad3dOuterSph, vkCad3dPrimFrameOrtho, vkabInFrame, vkabFrameScaleMaxI]
  have hOrthoB : witCad3dInnerSph.kind ≠ vkCad3dPrimBox →
      vkCad3dPrimFrameOrtho witCad3dInnerSph := fun _ => by
    simp [witCad3dInnerSph, vkCad3dPrimFrameOrtho, vkabInFrame, vkabFrameScaleMaxI]
  obtain ⟨body, hMem, hWp⟩ := vkCad3dCheckConvexContainment_nativeSpec
    (epsBv := 1#64) (X := fun _ _ _ _ => False) hNe.1 hNe.2 hRoA hRoB
  refine ⟨body, hMem, wp_mono (fun rets _ h => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  have hCont : VkCad3dConvexContained witCad3dOuterSph witCad3dInnerSph (1#64 : BitVec 64).toInt :=
    witCad3dSphCont_valid
  exact ⟨h.2.2.mpr hCont, vkCad3d_check_convex_containment_sound witCad3dSphCont_valid
    hOrthoA hOrthoB⟩

/-- Concrete `witVkAbPayload base` (`base ∈ {0x20010, 0x20000}`) satisfies
`brepVKernelAnalyticBoolUnit.nativeSpec` for `brep_vkab_classify_point_csg`, returning
`rc = 1#64` (`BREP_OK`) and writing `1#64` (`INSIDE`) to `base + 264#64`! -/
theorem witVkAbClassifyCsg_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepVKernelAnalyticBoolUnit.nativeSpec "brep_vkab_classify_point_csg"
      vkAbClassifyCsgNativeArgs
      (base, base + 224#64, base + 256#64, 1#64, base + 264#64, ())
      ((witVkAbPayload base).At base)
      (fun rets m' =>
        rets.1 = 1#64 ∧
        loadVal m' i64 (base + 264#64) = some 1#64 ∧
        vkabSolidSet3 witVkAbSol
          (CReal.ofRat (witVkAbPt.x : Rat), CReal.ofRat (witVkAbPt.y : Rat),
           CReal.ofRat (witVkAbPt.z : Rat)))
      (fun _ _ _ _ => False) := by
  have hNe : base ≠ 0#64 ∧ base + 32#64 ≠ 0#64 ∧ base + 160#64 ≠ 0#64 ∧
      base + 224#64 ≠ 0#64 ∧ base + 256#64 ≠ 0#64 ∧ base + 264#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  let roBytes := (witVkAbPayload base).take 256
  have hRoLen : roBytes.length = 256 := by
    have := witVkAbPayload_length base; exact List.length_take_of_le (by omega)
  have hRoAt : VkabSolidDescRoAt base witVkAbSol (roBytes.At base) ∧
      VkabPt3RoAt (base + 224#64) witVkAbPt (roBytes.At base) := by
    have hSelf : (Eq (roBytes.At base) ⋆ emp) (roBytes.At base) := by simp [sep_emp]
    have hAdd := fun (a b : Nat) => show base + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      base + BitVec.ofNat 64 (a + b) by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm
    have h64 := fun (k : Nat) (hk : 8 * k + 8 ≤ 256) (v : BitVec 64)
        (hv : vkDecU64At roBytes (8 * k) = v) => by
      have h1 := vk_at_load64 (k := k) (by omega) (by omega) hSelf; rwa [hv] at h1
    have h32 := fun (k : Nat) (hk : 4 * k + 4 ≤ 256) (v : Nat)
        (hv : vkDecU32At roBytes (4 * k) = v) => by
      have h1 := vk_at_load32 (k := k) (by omega) (by omega) hSelf; rwa [hv] at h1
    have hA64 : ∀ (a b k : Nat) (hk : 8 * k + 8 ≤ 256) (v : BitVec 64),
        a + b = 8 * k → vkDecU64At roBytes (8 * k) = v →
        loadVal (roBytes.At base) i64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) = some v :=
      fun a b k hk v hab hv => by rw [hAdd, hab]; exact h64 k hk v hv
    have hA32 : ∀ (a b k : Nat) (hk : 4 * k + 4 ≤ 256) (v : Nat),
        a + b = 4 * k → vkDecU32At roBytes (4 * k) = v →
        loadVal (roBytes.At base) i32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) =
          some (BitVec.ofNat 32 v) :=
      fun a b k hk v hab hv => by rw [hAdd, hab]; exact h32 k hk v hv
    constructor
    · refine ⟨base + 32#64, base + 160#64, hNe.2.1, hNe.2.2.1, by decide, by decide,
        by simpa using h64 0 (by decide) (base + 32#64) (by rcases hBase with rfl | rfl <;> decide),
        h64 1 (by decide) 1#64 (by rcases hBase with rfl | rfl <;> decide),
        h64 2 (by decide) (base + 160#64) (by rcases hBase with rfl | rfl <;> decide),
        h64 3 (by decide) 1#64 (by rcases hBase with rfl | rfl <;> decide),
        ⟨by decide, fun i hi => ?_⟩, fun i hi => ?_⟩
      · have hi0 : i = 0 := by simp [witVkAbSol] at hi; omega
        subst hi0; simp only [Nat.mul_zero, BitVec.add_zero]
        refine ⟨hNe.2.1,
          by simp only [witVkAbSol, witVkAbSphere, VkabSurfInRange, vkabInI64,
              List.getElem_cons_zero]; decide,
          h32 8 (by decide) 0 (by rcases hBase with rfl | rfl <;> decide),
          hA32 32 4 9 (by decide) 3 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 8 5 (by decide) 1#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 16 6 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 24 7 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 32 8 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 40 9 (by decide) 1#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 48 10 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 56 11 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 64 12 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 72 13 (by decide) 1#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 80 14 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 88 15 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 96 16 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 104 17 (by decide) 1#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 112 18 (by decide) 100#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 32 120 19 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide)⟩
      · have hi0 : i = 0 := by simp [witVkAbSol] at hi; omega
        subst hi0; simp only [Nat.mul_zero, BitVec.add_zero]
        refine ⟨by simp [witVkAbSol], by simp [witVkAbSol], by simp [witVkAbSol],
          by simp [witVkAbSol], by simp [witVkAbSol, vkabInI64], by simp [witVkAbSol, vkabInI64],
          h64 20 (by decide) 0#64 (by rcases hBase with rfl | rfl <;> decide),
          hA64 160 8 21 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 160 16 22 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 160 24 23 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 160 32 24 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
          hA64 160 40 25 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide)⟩
    · refine ⟨by simp [witVkAbPt, vkabInI64], by simp [witVkAbPt, vkabInI64],
        by simp [witVkAbPt, vkabInI64],
        h64 28 (by decide) 0#64 (by rcases hBase with rfl | rfl <;> decide),
        hA64 224 8 29 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide),
        hA64 224 16 30 (by decide) 0#64 rfl (by rcases hBase with rfl | rfl <;> decide)⟩
  have hSlots : (VkabWord64Slots (base + 256#64) 1 ⋆ VkabWord64Slots (base + 264#64) 1 ⋆
      Eq (roBytes.At base)) ((witVkAbPayload base).At base) := vk_payload_split base
  have hMemRo : VkabSolidDescRoAt base witVkAbSol ((witVkAbPayload base).At base) ∧
      VkabPt3RoAt (base + 224#64) witVkAbPt ((witVkAbPayload base).At base) := by
    have hFr : (Eq (roBytes.At base) ⋆ _) ((witVkAbPayload base).At base) := fperm% hSlots
    rcases hRoAt with ⟨⟨sP, nP, h1, h2, h3, h4, l0, l1, l2, l3, ⟨hs56, hSA⟩, hNA⟩,
      ⟨p1, p2, p3, lp0, lp1, lp2⟩⟩
    refine ⟨⟨sP, nP, h1, h2, h3, h4, loadVal_frame hFr l0, loadVal_frame hFr l1,
        loadVal_frame hFr l2, loadVal_frame hFr l3, ⟨hs56, fun i hi => ?_⟩, fun i hi => ?_⟩,
      ⟨p1, p2, p3, loadVal_frame hFr lp0, loadVal_frame hFr lp1, loadVal_frame hFr lp2⟩⟩
    · rcases hSA i hi with ⟨hne, hr, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11,
        k12, k13, k14, k15, k16⟩
      exact ⟨hne, hr, loadVal_frame hFr k0, loadVal_frame hFr k1, loadVal_frame hFr k2,
        loadVal_frame hFr k3, loadVal_frame hFr k4, loadVal_frame hFr k5, loadVal_frame hFr k6,
        loadVal_frame hFr k7, loadVal_frame hFr k8, loadVal_frame hFr k9, loadVal_frame hFr k10,
        loadVal_frame hFr k11, loadVal_frame hFr k12, loadVal_frame hFr k13,
        loadVal_frame hFr k14, loadVal_frame hFr k15, loadVal_frame hFr k16⟩
    · rcases hNA i hi with ⟨a1, a2, a3, a4, a5, a6, k0, k1, k2, k3, k4, k5⟩
      exact ⟨a1, a2, a3, a4, a5, a6, loadVal_frame hFr k0, loadVal_frame hFr k1,
        loadVal_frame hFr k2, loadVal_frame hFr k3, loadVal_frame hFr k4, loadVal_frame hFr k5⟩
  have hHas : brepVKernelAnalyticBoolEnv.Has "brep_vkab_classify_point_csg"
      vkabClassifyPointCsgSpec :=
    vkAb_env_has (e := ⟨"brep_vkab_classify_point_csg", [i64, i64, i64, i64, i64], [i64],
      vkabClassifyPointCsgSpec, false⟩) (by simp [vkabSpecs]) rfl
  have hMemFn : brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns := by
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  refine ⟨brep_vkab_classify_point_csg.body, hMemFn, ?_⟩
  exact vkAb_fn_wp hMemFn (hHas (base, base + 224#64, base + 256#64, 1#64, base + 264#64, ()) _ _ _
    (Or.inr ⟨hNe.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2, witVkAbSol, witVkAbPt,
      Eq (roBytes.At base), hMemRo.1, hMemRo.2, fun mR hmR => hmR ▸ hRoAt,
      fun _ => hSlots, fun rc m' _ hOk _ _ => by
        obtain ⟨rfl, hm'⟩ := hOk ⟨witVkAbSol_valid,
          by simp [witVkAbPt, vkabInCoord, vkabCoordBound],
          by simp [witVkAbPt, vkabInCoord, vkabCoordBound],
          by simp [witVkAbPt, vkabInCoord, vkabCoordBound], by decide⟩
        rw [witVkAbClassify_eq_inside] at hm'
        exact ⟨rfl, loadVal_cell64 (fperm% hm' : (cell64 (base + 264#64) 1#64 ⋆ _) m'),
          (vkab_classify_point_csg_sound witVkAbSol_valid witVkAbPt).1
            witVkAbClassify_eq_inside⟩⟩))

/-- Upgrade `StepV3SceneAt descPtr sc mSc` to `StepV3SceneLiveAt descPtr sc mSc` whenever the
enclosing machine memory `mFull` satisfies `StepV3ScenePtrsOk descPtr sc mFull`. -/
theorem vk_stepV3_liveAt_of_ptrsOk_super {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {mSc mFull : Mem 64} {R' : Mem 64 → Prop}
    (hSub : (Eq mSc ⋆ R') mFull) (hAt : StepV3SceneAt descPtr sc mSc)
    (hPtrs : StepV3ScenePtrsOk descPtr sc mFull) :
    StepV3SceneLiveAt descPtr sc mSc := by
  refine ⟨hAt, ?_⟩
  rcases hAt with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lv, _, lc, _, lk, _, lp2, _, lpc, _, le, _, lh, _, ll, _, lf, _, lsh, _, lsol, _, _, _⟩
  rcases hPtrs with ⟨vP', cP', kP', p2P', pcP', eP', hP', lP', fP', shP', solP',
    lv', hv', lc', hc', lk', hk', lp2', hp2', lpc', hpc', le', he', lh', hh', ll', hl',
    lf', hf', lsh', hsh', lsol', hsol'⟩
  have eqOf : ∀ {a p q : BitVec 64}, loadVal mSc i64 a = some p →
      loadVal mFull i64 a = some q → p = q := fun h1 h2 =>
    Option.some.inj ((loadVal_frame hSub h1).symm.trans h2)
  exact ⟨vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lv, eqOf lv lv' ▸ hv', lc, eqOf lc lc' ▸ hc', lk, eqOf lk lk' ▸ hk',
    lp2, eqOf lp2 lp2' ▸ hp2', lpc, eqOf lpc lpc' ▸ hpc', le, eqOf le le' ▸ he',
    lh, eqOf lh lh' ▸ hh', ll, eqOf ll ll' ▸ hl', lf, eqOf lf lf' ▸ hf',
    lsh, eqOf lsh lsh' ▸ hsh', lsol, eqOf lsol lsol' ▸ hsol'⟩

end

/-! ## 6. 100% `#assert_std3` Compile-Time Axiom Guards -/

#assert_std3 vkAbCheckSurf_callSpec
#assert_std3 vkAbEvalSurfSign_callSpec
#assert_std3 vkStepV3CheckAx2_callSpec
#assert_std3 vkPolyGcdU64_callSpec
#assert_std3 vkPolyOrient2d_callSpec
#assert_std3 vkCad3dCheckSurf_callSpec
#assert_std3 vkCad3dEvalSurfSignQ_callSpec
#assert_std3 vkCad3dCmpMul128_callSpec
#assert_std3 vkAlgBiGcdU64_callSpec
#assert_std3 vkAlgBiCmpMag_callSpec
#assert_std3 vkSsiCheckSurf_callSpec
#assert_std3 vkSsiAngleLt_callSpec
#assert_std3 vkStepV3Export_nativeSpec
#assert_std3 vkAbClassifyCsg_nativeSpec
#assert_std3 vkAbPackStepV3Desc_nativeSpec
#assert_std3 vkPolyCheckShellWf_nativeSpec
#assert_std3 vkPolyShellSignedVol6_nativeSpec
#assert_std3 vkCad3dCheckConvexContainment_nativeSpec
#assert_std3 vkCad3dCheck2dLoopSimple_nativeSpec
#assert_std3 vkCad3dPromotePolyToPbt_nativeSpec
#assert_std3 vkCad3dBuildAndRegularize_nativeSpec
#assert_std3 witVkAbSol_valid
#assert_std3 witVkAbClassify_eq_inside
#assert_std3 witVkAbPayload_length
#assert_std3 witStepV3Frame_valid
#assert_std3 witStepV3Ax2Payload_length
#assert_std3 witStepV3Ax2Payload_decode
#assert_std3 witCad3dSphCont_valid
#assert_std3 witCad3dSphContPayload_length
#assert_std3 witCad3dCheckConvexContainment_nativeSpec_ok
#assert_std3 witVkAbClassifyCsg_nativeSpec_ok
#assert_std3 vk_stepV3_liveAt_of_ptrsOk_super

end LeanQbe.T.Examples.BRep.Proofs
