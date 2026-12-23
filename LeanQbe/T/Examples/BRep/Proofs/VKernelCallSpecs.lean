/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolUnit
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Unit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelTotalSoundness
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free Machine-Code `QbeCallSpec` & `nativeSpec` Bridges for V-Kernel (`V1 + V4a + V4b`)
  (`BRep/Proofs/VKernelCallSpecs.lean`)

Zero ISA imports, `<= std3`, `0 sorry`, `100% #assert_std3` bridges ready for closed host-free
dual-arch (`Amd64` + `Arm64`) `byteSem` / `ByteSteps` machine-code lifting:
1. **Flat-Buffer `QbeCallSpec`s** (for `Real.lift (by decide)` to `CodeImage.Spec byteSem`; note
   that `QbeCallSpec` quantifies over any `ArenaNoWrap` input pointer including `p0 = 0#64`, so
   NULL-guarded entrypoints prove fail-closed soundness on `rc` while non-NULL `ByteSteps` lifts
   below give full `iff` completeness):
   * `vkAbCheckSurf_callSpec` (`brep_vkab_check_surf` -> `rc ∈ {1, 3} ∧ (rc = 1 → VkabSurfValid s)`)
   * `vkAbEvalSurfSign_callSpec` (`brep_vkab_eval_surf_sign` -> on `rc ≠ vkabEvalErr`, exact
     `vkabSurfEvalSign` + `vkab_surf_eval_sign_exact_set3` over `CReal³`; `¬ ok → rc = vkabEvalErr`)
   * `vkStepV3CheckAx2_callSpec` (`brep_stepv3_check_ax2` -> `rc = 1#64 ↔ StepV3FrameValid fr`)
   * `vkPolyGcdU64_callSpec` (`brep_vk_gcd_u64` -> exact `vkPolyGcdNat`)
   * `vkPolyOrient2d_callSpec` (`brep_vk_orient2d` -> exact `vkPolyOrient2d`)
2. **Full Arbitrary Pointer-Graph `nativeSpec` Bridges** (for closed host-free `ByteSteps`):
   * `vkStepV3Export_nativeSpec` (`brep_stepv3_export` -> exact `stepV3ExportBytes sc`)
   * `vkAbClassifyCsg_nativeSpec` (`brep_vkab_classify_point_csg` -> exact `vkabClassifyPointCsg`)
   * `vkAbPackStepV3Desc_nativeSpec` (`brep_vkab_pack_step_v3_desc` -> exact
     `VkabStepV3PackedSceneAt` composing directly with `vkStepV3Export_nativeSpec`!)
   * `vkPolyCheckShellWf_nativeSpec` (`brep_vk_check_shell_wf` -> `rc = 1#64 ↔ VkPolyShellWf`)
   * `vkPolyShellSignedVol6_nativeSpec` (`brep_vk_shell_signed_vol6` -> exact signed volume)
3. **Concrete Non-Vacuity `rc = 1#64` Execution Witnesses** (`witVkAbPayload` &
   `witStepV3Ax2Payload`) proving the lifted machine-code `ByteSteps` preconditions are
   genuinely satisfiable!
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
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

end

/-! ## 4. Full Arbitrary Pointer-Graph `nativeSpec` Bridges (For Dual-Arch `ByteSteps`) -/

@[expose] public section

def vkStepV3ExportNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .imm 0, .ptr 2]
def vkAbClassifyCsgNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .imm 0, .ptr 3]
def vkAbPackStepV3DescNativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .imm 0, .ptr 3]
def vkPolyCheckShellWfNativeArgs : List NativeArg := [.ptr 0, .ptr 1]
def vkPolyShellSignedVol6NativeArgs : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]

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

end

private theorem vk_encU64_len (v : BitVec 64) : (vkEncU64 v).length = 8 := by
  simp [vkEncU64, Int.toBytes_length]

private theorem vk_encU32_len (v : BitVec 32) : (vkEncU32 v).length = 4 := by
  simp [vkEncU32, Int.toBytes_length]

private theorem vk_encU64_cell (p v : BitVec 64) : Eq ((vkEncU64 v).At p) = cell64 p v := rfl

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
#assert_std3 vkStepV3Export_nativeSpec
#assert_std3 vkAbClassifyCsg_nativeSpec
#assert_std3 vkAbPackStepV3Desc_nativeSpec
#assert_std3 vkPolyCheckShellWf_nativeSpec
#assert_std3 vkPolyShellSignedVol6_nativeSpec
#assert_std3 witVkAbSol_valid
#assert_std3 witVkAbClassify_eq_inside
#assert_std3 witVkAbPayload_length
#assert_std3 witStepV3Frame_valid
#assert_std3 witStepV3Ax2Payload_length
#assert_std3 witStepV3Ax2Payload_decode
#assert_std3 witVkAbClassifyCsg_nativeSpec_ok
#assert_std3 vk_stepV3_liveAt_of_ptrsOk_super

end LeanQbe.T.Examples.BRep.Proofs
