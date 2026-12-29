/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterCommon
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.InitCtx
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterD
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Lock-Step Relocation of `cec_build_aiger_step_miter`
(`SingleFile/UnivNativeBinSlabIndepCecFdBuild`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0`
`maxHeartbeats`): proves `zs_fd_build_miter_reloc` across any two valid zero-slack 8B-aligned
placements via 3-way `(ρ₁, ρm, ρ₂)` lock-step simulation and separated-arena WP termination.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecFdBuild leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdBuild

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep

/-! ## 1. Work-Slice Split/Join, Region-2 Equality, & `CEC2` Prefix Glue -/

private theorem zs_fd_union_get?_disj {x y : Mem 64} (hxy : x.inter y = ∅) (a : BitVec 64) :
    (x.union y).get? a = match x.get? a with | some v => some v | none => y.get? a := by
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases hx : x[a]? with
  | none => simp
  | some v =>
    have ha : a ∈ x := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
    have hna : a ∉ y := fun hy => by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hxy
      exact hxy a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hy⟩)
    simp [ExtHashMap.getElem?_eq_none hna]

private theorem zs_fd_memRel_region2_eq {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    {bs₁ bs₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop}
    (hrel : ZSMemRel zsFdRunCfg ρ₁ ρ₂ m₁ m₂)
    (hlen1 : bs₁.length = ρ₁.size 2) (hlen2 : bs₂.length = ρ₁.size 2)
    (hf1 : (ρ₁.base 2).toNat + bs₁.length < 2 ^ 64)
    (_hf2 : (ρ₂.base 2).toNat + bs₂.length < 2 ^ 64)
    (hm₁ : (bytes (ρ₁.base 2) bs₁ ⋆ R₁) m₁)
    (hm₂ : (bytes (ρ₂.base 2) bs₂ ⋆ R₂) m₂) :
    bs₁ = bs₂ := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hg1 : m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 i) = some (bs₁[i]'hi1) := by
    rcases sep_iff.mp hm₁ with ⟨ma, mb, rfl, hd, hma, _⟩
    dsimp only [bytes] at hma; subst hma
    rw [zs_fd_union_get?_disj hd, get?_At_idx bs₁ (ρ₁.base 2) i (by omega) (by omega),
      List.getElem?_eq_getElem hi1]
  have hg2 : m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 i) = some (bs₂[i]'hi2) := by
    rcases sep_iff.mp hm₂ with ⟨ma, mb, rfl, hd, hma, _⟩
    dsimp only [bytes] at hma; subst hma
    rw [zs_fd_union_get?_disj hd, get?_At_idx bs₂ (ρ₂.base 2) i (by omega) (by omega),
      List.getElem?_eq_getElem hi2]
  have hsc : zsFdRunCfg.isScalarByte 2 i = true := rfl
  have heq := hrel.scalarBytes 2 (by decide) i (by omega) hsc
  rw [hg1, hg2] at heq
  exact Option.some.inj heq


private def zsFdWorkSlices (s : FdCtxState) (usable : Nat) (cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) : Mem 64 → Prop :=
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  bytesMem s.work_ptr cec2Bs ⋆
  region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
  array (t := i32) s.pi_val piVal ⋆
  region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
  array (t := i32) s.remap1_latch r1Latch ⋆
  region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
  array (t := i32) s.lnxt0 lnxt0 ⋆
  region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
  array (t := i32) s.out0 out0 ⋆
  region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
  array (t := i32) s.lnxt1 lnxt1 ⋆
  region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
  array (t := i32) s.out1 out1 ⋆
  region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
  region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)

private theorem zs_fd_slice_arr32 {p : BitVec 64} {bs : List UInt8} {n sz : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 4 * n ≤ sz) (hsz : sz ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytesMem p bs ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧
      (array (t := i32) p xs ⋆
       region (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n) ⋆
       bytesMem (p + BitVec.ofNat 64 sz) (bs.drop sz) ⋆ R) m := by
  have h1 := bytesMem_split p bs hsz
  have h2 := bytesMem_split p (bs.take sz) (off := 4 * n) (by rw [List.length_take]; omega)
  rw [h1, h2] at hm
  have hlen1 : ((bs.take sz).take (4 * n)).length = 4 * n := by
    rw [List.length_take, List.length_take]; omega
  have hlen2 : ((bs.take sz).drop (4 * n)).length = sz - 4 * n := by
    rw [List.length_drop, List.length_take]; omega
  obtain ⟨xs, hxl, hm1⟩ := bytesMem_to_array_i32_frame n hlen1 (by omega)
    (by fperm hm : (bytesMem p ((bs.take sz).take (4 * n)) ⋆
      (bytesMem (p + BitVec.ofNat 64 (4 * n)) ((bs.take sz).drop (4 * n)) ⋆
       bytesMem (p + BitVec.ofNat 64 sz) (bs.drop sz) ⋆ R)) m)
  have hm2 := bytesMem_to_region_frame (by omega)
    (by fperm hm1 : (bytesMem (p + BitVec.ofNat 64 (4 * n)) ((bs.take sz).drop (4 * n)) ⋆
      (array (t := i32) p xs ⋆ bytesMem (p + BitVec.ofNat 64 sz) (bs.drop sz) ⋆ R)) m)
  rw [hlen2] at hm2
  exact ⟨xs, hxl, by fperm hm2⟩

private theorem zs_fd_join_arr32 {p : BitVec 64} {xs : List (BitVec 32)} {n sz : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hxl : xs.length = n) (hn : 4 * n ≤ sz) (hsz : sz ≤ 2 ^ 64)
    (hm : (array (t := i32) p xs ⋆ region (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n) ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = sz ∧ (bytesMem p bs ⋆ R) m := by
  have hm1 : ∃ b1 : List UInt8, b1.length = 4 * n ∧
      (bytesMem p b1 ⋆ region (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n) ⋆ R) m := by
    have hm' : (array (t := i32) p xs ⋆
        (region (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n) ⋆ R)) m := by fperm hm
    rcases sep_iff.mp hm' with ⟨m1, m2, rfl, hd, ha, hr⟩
    obtain ⟨b1, hb1l, hb1⟩ := array_i32_to_bytesMem p xs ha
    exact ⟨b1, by omega, by fperm (sep_iff.mpr ⟨m1, m2, rfl, hd, hb1, hr⟩)⟩
  obtain ⟨b1, hb1l, hm1⟩ := hm1
  obtain ⟨b2, hb2l, hm2⟩ := region_to_bytesMem_frame (by omega)
    (by fperm hm1 : (region (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n) ⋆
      (bytesMem p b1 ⋆ R)) m)
  refine ⟨b1 ++ b2, by rw [List.length_append, hb1l, hb2l]; omega, ?_⟩
  have hj := bytesMem_join (a := p) (p := p + BitVec.ofNat 64 (4 * n)) (xs := b1) (ys := b2)
    (by rw [hb1l])
  have hm3 : ((bytesMem p b1 ⋆ bytesMem (p + BitVec.ofNat 64 (4 * n)) b2) ⋆ R) m := by fperm hm2
  rwa [hj] at hm3

private theorem zs_fd_work_split_slices {s : FdCtxState} {usable : Nat} {workBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hO1 : s.O1 = s.O0)
    (hLen : workBs.length = usable) (hFit : usable ≤ 2 ^ 64)
    (hPi : s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat))
    (hR1 : s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)))
    (hL0 : s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hO0 : s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)))
    (hL1 : s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)))
    (hO1p : s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hNeed : align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) +
      align8Nat (4 * s.O0.toNat) + align8Nat (4 * s.L1.toNat) +
      align8Nat (4 * s.O0.toNat) ≤ usable)
    (hm : (bytes s.work_ptr workBs ⋆ R) m) :
    ∃ (cec2Bs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)),
      cec2Bs.length = s.cec2_len.toNat ∧
      piVal.length = s.I0.toNat ∧ r1Latch.length = s.L1.toNat ∧
      lnxt0.length = s.L0.toNat ∧ out0.length = s.O0.toNat ∧
      lnxt1.length = s.L1.toNat ∧ out1.length = s.O1.toNat ∧
      (zsFdWorkSlices s usable cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have hle_c := align8Nat_le s.cec2_len.toNat
  have hle_pi := align8Nat_le (4 * s.I0.toNat)
  have hle_r1 := align8Nat_le (4 * s.L1.toNat)
  have hle_l0 := align8Nat_le (4 * s.L0.toNat)
  have hle_o0 := align8Nat_le (4 * s.O0.toNat)
  rw [← bytesMem_eq_bytes s.work_ptr workBs (by omega)] at hm
  have hs0 := bytesMem_split s.work_ptr workBs (off := off) (by omega)
  have hs0b := bytesMem_split s.work_ptr (workBs.take off)
    (off := s.cec2_len.toNat) (by rw [List.length_take]; omega)
  rw [hs0, hs0b] at hm
  let cec2Bs := (workBs.take off).take s.cec2_len.toNat
  have hcl : cec2Bs.length = s.cec2_len.toNat := by
    dsimp only [cec2Bs]; rw [List.length_take, List.length_take]; omega
  have hpad0 : ((workBs.take off).drop s.cec2_len.toNat).length = off - cec2Bs.length := by
    rw [List.length_drop, List.length_take]; omega
  have hm0 := bytesMem_to_region_frame (by omega)
    (by fperm hm : (bytesMem (s.work_ptr + BitVec.ofNat 64 s.cec2_len.toNat)
      ((workBs.take off).drop s.cec2_len.toNat) ⋆
      (bytesMem s.work_ptr cec2Bs ⋆
       bytesMem (s.work_ptr + BitVec.ofNat 64 off) (workBs.drop off) ⋆ R)) m)
  rw [hpad0, ← hcl] at hm0; rw [← hPi] at hm0
  obtain ⟨piVal, hpil, hm1⟩ := zs_fd_slice_arr32 hle_pi (by rw [List.length_drop]; omega)
    (by rw [List.length_drop]; omega)
    (by fperm hm0 : (bytesMem s.pi_val (workBs.drop off) ⋆ _) m)
  rw [← hR1] at hm1
  obtain ⟨r1Latch, hr1l, hm2⟩ := zs_fd_slice_arr32 hle_r1 (by simp; omega) (by simp; omega)
    (by fperm hm1 : (bytesMem s.remap1_latch ((workBs.drop off).drop szPi) ⋆ _) m)
  rw [← hL0] at hm2
  obtain ⟨lnxt0, hl0l, hm3⟩ := zs_fd_slice_arr32 hle_l0 (by simp; omega) (by simp; omega)
    (by fperm hm2 : (bytesMem s.lnxt0 (((workBs.drop off).drop szPi).drop szR1) ⋆ _) m)
  rw [← hO0] at hm3
  obtain ⟨out0, ho0l, hm4⟩ := zs_fd_slice_arr32 hle_o0 (by simp; omega) (by simp; omega)
    (by fperm hm3 : (bytesMem s.out0 ((((workBs.drop off).drop szPi).drop szR1).drop szL0) ⋆ _) m)
  rw [← hL1] at hm4
  obtain ⟨lnxt1, hl1l, hm5⟩ := zs_fd_slice_arr32 hle_r1 (by simp; omega) (by simp; omega)
    (by fperm hm4 :
      (bytesMem s.lnxt1 (((((workBs.drop off).drop szPi).drop szR1).drop szL0).drop szO0) ⋆ _) m)
  rw [← hO1p] at hm5
  obtain ⟨out1, ho1l, hm6⟩ := zs_fd_slice_arr32 hle_o0 (by simp; omega) (by simp; omega)
    (by fperm hm5 :
      (bytesMem s.out1
        ((((((workBs.drop off).drop szPi).drop szR1).drop szL0).drop szO0).drop szR1) ⋆ _) m)
  have hrem_addr : s.out1 + BitVec.ofNat 64 szO0 = s.work_ptr + BitVec.ofNat 64 need := by
    rw [hO1p, hL1, hO0, hL0, hR1, hPi]
    dsimp only [need, off, szPi, szR1, szL0, szO0]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [hrem_addr] at hm6
  have hreml : (((((((workBs.drop off).drop szPi).drop szR1).drop szL0).drop szO0).drop szR1).drop
      szO0).length = usable - need := by simp only [List.length_drop, hLen]; omega
  have hm7 := bytesMem_to_region_frame (by rw [hreml]; omega)
    (by fperm hm6 : (bytesMem (s.work_ptr + BitVec.ofNat 64 need) _ ⋆ _) m)
  rw [hreml] at hm7
  refine ⟨cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
    hcl, hpil, hr1l, hl0l, ho0l, hl1l, by rw [hO1]; exact ho1l, ?_⟩
  unfold zsFdWorkSlices; rw [hO1]; fperm hm7

private theorem zs_fd_work_join_slices {s : FdCtxState} {usable : Nat} {cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hO1 : s.O1 = s.O0) (hFit : usable ≤ 2 ^ 64)
    (hcl : cec2Bs.length = s.cec2_len.toNat)
    (hpil : piVal.length = s.I0.toNat) (hr1l : r1Latch.length = s.L1.toNat)
    (hl0l : lnxt0.length = s.L0.toNat) (ho0l : out0.length = s.O0.toNat)
    (hl1l : lnxt1.length = s.L1.toNat) (ho1l : out1.length = s.O1.toNat)
    (hPi : s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat))
    (hR1 : s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)))
    (hL0 : s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hO0 : s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)))
    (hL1 : s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)))
    (hO1p : s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hNeed : align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) +
      align8Nat (4 * s.O0.toNat) + align8Nat (4 * s.L1.toNat) +
      align8Nat (4 * s.O0.toNat) ≤ usable)
    (hm : (zsFdWorkSlices s usable cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ workBs : List UInt8, workBs.length = usable ∧ (bytes s.work_ptr workBs ⋆ R) m := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have hle_c := align8Nat_le s.cec2_len.toNat
  have hle_pi := align8Nat_le (4 * s.I0.toNat)
  have hle_r1 := align8Nat_le (4 * s.L1.toNat)
  have hle_l0 := align8Nat_le (4 * s.L0.toNat)
  have hle_o0 := align8Nat_le (4 * s.O0.toNat)
  unfold zsFdWorkSlices at hm
  obtain ⟨bp0, hbp0l, hm0⟩ := region_to_bytesMem_frame (by omega)
    (by fperm hm : (region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (off - cec2Bs.length) ⋆ _) m)
  obtain ⟨bPi, hbPil, hm1⟩ := zs_fd_join_arr32 hpil hle_pi (by omega)
    (by fperm hm0 : (array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆ _) m)
  obtain ⟨bR1, hbR1l, hm2⟩ := zs_fd_join_arr32 hr1l hle_r1 (by omega)
    (by fperm hm1 : (array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆ _) m)
  obtain ⟨bL0, hbL0l, hm3⟩ := zs_fd_join_arr32 hl0l hle_l0 (by omega)
    (by fperm hm2 : (array (t := i32) s.lnxt0 lnxt0 ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆ _) m)
  obtain ⟨bO0, hbO0l, hm4⟩ := zs_fd_join_arr32 ho0l hle_o0 (by omega)
    (by fperm hm3 : (array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆ _) m)
  obtain ⟨bL1, hbL1l, hm5⟩ := zs_fd_join_arr32 hl1l hle_r1 (by omega)
    (by fperm hm4 : (array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆ _) m)
  obtain ⟨bO1, hbO1l, hm6⟩ := zs_fd_join_arr32 (by rw [hO1] at ho1l; exact ho1l) hle_o0 (by omega)
    (by rw [hO1] at hm5; fperm hm5 : (array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆ _) m)
  obtain ⟨bRem, hbReml, hm7⟩ := region_to_bytesMem_frame (by omega)
    (by fperm hm6 : (region (s.work_ptr + BitVec.ofNat 64 need) (usable - need) ⋆ _) m)
  have hm8 : (((((((((bytesMem s.work_ptr cec2Bs ⋆
      bytesMem (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) bp0) ⋆
      bytesMem s.pi_val bPi) ⋆ bytesMem s.remap1_latch bR1) ⋆
      bytesMem s.lnxt0 bL0) ⋆ bytesMem s.out0 bO0) ⋆
      bytesMem s.lnxt1 bL1) ⋆ bytesMem s.out1 bO1) ⋆
      bytesMem (s.work_ptr + BitVec.ofNat 64 need) bRem) ⋆ R) m := by fperm hm7
  rw [bytesMem_join rfl,
    bytesMem_join (by rw [List.length_append, hbp0l, hPi]; congr 2; omega),
    bytesMem_join (by rw [List.length_append, List.length_append, hbp0l, hbPil, hR1, hPi,
      BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega),
    bytesMem_join (by rw [List.length_append, List.length_append, List.length_append,
      hbp0l, hbPil, hbR1l, hL0, hR1, hPi, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega),
    bytesMem_join (by rw [List.length_append, List.length_append, List.length_append,
      List.length_append, hbp0l, hbPil, hbR1l, hbL0l, hO0, hL0, hR1, hPi]; simp only [
      BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega),
    bytesMem_join (by rw [List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, hbp0l, hbPil, hbR1l, hbL0l, hbO0l,
      hL1, hO0, hL0, hR1, hPi]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega),
    bytesMem_join (by rw [List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append, hbp0l, hbPil, hbR1l,
      hbL0l, hbO0l, hbL1l, hO1p, hL1, hO0, hL0, hR1, hPi]; simp only [
      BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega),
    bytesMem_join (by
      simp only [List.length_append, hbp0l, hbPil, hbR1l, hbL0l, hbO0l, hbL1l, hbO1l, hcl]
      congr 1; congr 1
      dsimp only [need, off, szPi, szR1, szL0, szO0]; omega)] at hm8
  refine ⟨(((((((cec2Bs ++ bp0) ++ bPi) ++ bR1) ++ bL0) ++ bO0) ++ bL1) ++ bO1) ++ bRem, ?_, ?_⟩
  · simp only [List.length_append, hcl, hbp0l, hbPil, hbR1l, hbL0l, hbO0l, hbL1l, hbO1l, hbReml,
      need, off, szPi, szR1, szL0, szO0]; omega
  · rwa [bytesMem_eq_bytes s.work_ptr _ (by
      simp only [List.length_append, hcl, hbp0l, hbPil, hbR1l, hbL0l, hbO0l, hbL1l, hbO1l, hbReml,
        need, off, szPi, szR1, szL0, szO0]; omega)] at hm8


private theorem zs_fd_latchPairs_finRange_len (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat)
    (hRmSz : rm.entries.size = g1.L) :
    ((List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val)).length =
      fdNMapped rm := by
  have hFin : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp); intro k _ _; simp
  have hEq : (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
      (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM) := by
    rw [← hFin, List.filterMap_map]; rfl
  have hLen : ∀ k ≤ rm.entries.size,
      ((List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length =
        fdCountMapped rm.entries k := by
    intro k hk
    induction k with
    | zero => simp [fdCountMapped]
    | succ k ih =>
      rw [fd_latchPairs_range_succ, List.length_append, ih (by omega), fdCountMapped_succ hk]
      simp only [fdLatchPairOf]
      cases rm.entries.getD k .free <;> simp
  rw [hEq, hLen g1.L (by omega), ← hRmSz]
  exact fdCountMapped_full

private theorem zs_fd_buildStepMiterOuts_len (g0 g1 : AigerSeq) (rm : RMap)
    (hRmSz : rm.entries.size = g1.L) :
    (buildStepMiterOuts g0 g1 rm).length =
      if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm := by
  have hLPLen := zs_fd_latchPairs_finRange_len g0 g1 rm (g0.I + g0.L + rm.nFree) hRmSz
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))
  let latchPairs := (List.finRange g1.L).filterMap fun i =>
    fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree) i.val
  have hOutsEq : buildStepMiterOuts g0 g1 rm =
      if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := rfl
  rw [hOutsEq]
  have hPoLen : poPairs.length = g0.O := List.length_ofFn
  by_cases hZ : g0.O + fdNMapped rm = 0
  · have hEmpty : (poPairs ++ latchPairs).isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, List.length_append, hPoLen, hLPLen]
      exact hZ
    simp [hZ, hEmpty]
  · have hNe : (poPairs ++ latchPairs).isEmpty = false := by
      cases hEm : (poPairs ++ latchPairs).isEmpty
      · rfl
      · exfalso
        have hLen0 : (poPairs ++ latchPairs).length = 0 :=
          List.eq_nil_iff_length_eq_zero.mp (List.isEmpty_iff.mp hEm)
        rw [List.length_append, hPoLen, hLPLen] at hLen0; exact hZ hLen0
    rw [show (if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs) =
        poPairs ++ latchPairs from by simp [hNe]]
    dsimp only [latchPairs]
    rw [List.length_append, hPoLen, hLPLen]
    exact (ite_eq_right_iff.mpr fun h => absurd h hZ).symm

private theorem zs_fd_buildStepMiterProb_of (g0 g1 : AigerSeq) (rm : RMap)
    (hIEq : g0.I = g1.I) (hOEq : g0.O = g1.O) (hRmSz : rm.entries.size = g1.L)
    (hMaxN : g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < fdCecMaxNodesNat)
    (hOBd : (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ≤ fdCecMaxOutNat) :
    ∃ p : CecProb, buildStepMiterProb g0 g1 rm = some p := by
  have hOutLen := zs_fd_buildStepMiterOuts_len g0 g1 rm hRmSz
  unfold buildStepMiterProb buildStepMiterOk
  have hOk : (g0.I == g1.I && g0.O == g1.O && rm.entries.size == g1.L &&
      decide (g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) &&
      decide ((buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut)) = true := by
    unfold fdCecMaxNodesNat cecMaxNodes fdCecMaxOutNat cecMaxOut at *
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hIEq, hOEq⟩, hRmSz⟩, hMaxN⟩, ?_⟩
    rw [hOutLen]; exact Nat.le_trans hOBd (by decide)
  simp only [hOk, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem zs_fd_cec2_prefix_eq {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    {cec2Bs1 cec2Bs2 cec2Bs3 : List UInt8} {nPiM nGatesM nOutM : Nat}
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf) (hRmWf : rm.Wf g0.I g0.L g1.L)
    (hNPiM : nPiM = g0.I + g0.L + rm.nFree)
    (hNGM : nGatesM = g0.A + g1.A)
    (hNOM : nOutM = if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm)
    (hAnd0Take : (cec2Bs1.drop 20).take (8 * g0.A) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
         remapGoldLit g0.I g0.L nPiM rm.piConsts r0)).flatMap fun g => [g.1.toNat, g.2.toNat]))
    (hAnd1Pfx : cec2Bs2.take (20 + 8 * g0.A) = cec2Bs1.take (20 + 8 * g0.A))
    (hAnd1Take : (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) =
      u32sLE ((g1.ands.toList.map fun (r1, r0) =>
        (remapImplLit g0.I g0.L g0.A nPiM rm r1,
         remapImplLit g0.I g0.L g0.A nPiM rm r0)).flatMap fun g => [g.1.toNat, g.2.toNat]))
    (hPoHdr : cec2Bs3.take 20 =
      u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat, nPiM, nGatesM, nOutM])
    (hPoGates : (cec2Bs3.drop 20).take (8 * nGatesM) = (cec2Bs2.drop 20).take (8 * nGatesM))
    (hPoOuts : (cec2Bs3.drop (20 + 8 * nGatesM)).take (8 * g0.O) =
      u32sLE ((List.ofFn fun j : Fin g0.O =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
         remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))).flatMap
        fun q => [q.1.toNat, q.2.toNat])) :
    cec2Bs3.take (20 + 8 * nGatesM + 8 * g0.O) =
      (encodeCecProbOf p).take (20 + 8 * nGatesM + 8 * g0.O) := by
  have hdt : ∀ (l : List UInt8) (a b : Nat), (l.drop a).take b = (l.take (a + b)).drop a := by
    intro l a b; induction a generalizing l with
    | zero => simp
    | succ a ih => cases l with | nil => simp | cons _ _ => simp [Nat.succ_add, ih]
  have hPDef : p =
      { orig :=
          { A := nPiM
            nodes := (g0.ands.map fun (r1, r0) =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts r0)) ++
              (g1.ands.map fun (r1, r0) =>
                (remapImplLit g0.I g0.L g0.A nPiM rm r1,
                 remapImplLit g0.I g0.L g0.A nPiM rm r0)) }
        outs := buildStepMiterOuts g0 g1 rm } := by
    unfold buildStepMiterProb at hProb; split at hProb
    · simp only [Option.some.injEq] at hProb; rw [← hProb, hNPiM]
    · cases hProb
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))
  let latchPairs := (List.finRange g1.L).filterMap fun i => fdLatchPairOf g0 g1 rm nPiM i.val
  have hPoLen : poPairs.length = g0.O := List.length_ofFn
  have hOutsLen : p.outs.length = nOutM := by
    rw [hPDef]; dsimp only; rw [zs_fd_buildStepMiterOuts_len g0 g1 rm hRmWf.entries_sz, hNOM]
  have hPairLen : ∀ l : List (UInt32 × UInt32),
      (u32sLE (l.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * l.length := by
    intro l; rw [u32sLE_len4]
    have hfm : (l.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * l.length := by
      induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    omega
  have hMapEq : ∀ l : List (UInt32 × UInt32),
      ((l.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2]) =
        (l.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]
  have hNodesSz : p.orig.nodes.size = nGatesM := by
    rw [hPDef]; dsimp only; simp [Array.size_append, hG0Wf.ands_sz, hG1Wf.ands_sz, hNGM]
  have hEncUnfold : encodeCecProbOf p =
      u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM] ++
      u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) ++
      u32sLE (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    unfold encodeCecProbOf encodeCecProb
    have hPiEq : p.orig.A = nPiM := by rw [hPDef]
    simp only [List.length_map, Array.length_toList, hPiEq, hNodesSz, hOutsLen, hMapEq,
      List.append_assoc]
  have hHdrLen : (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM]).length =
      20 := by rw [u32sLE_len4]; rfl
  have hGatesLen : (u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat])).length =
      8 * nGatesM := by rw [hPairLen]; simp [hNodesSz]
  have hEncHdr : (encodeCecProbOf p).take 20 =
      u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat, nPiM, nGatesM, nOutM] := by
    rw [hEncUnfold, List.append_assoc, List.take_left' hHdrLen]; rfl
  have hEncGates : ((encodeCecProbOf p).drop 20).take (8 * nGatesM) =
      u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    rw [hEncUnfold, List.append_assoc, List.drop_left' hHdrLen, List.take_left' hGatesLen]
  have hNodesList : u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
         remapGoldLit g0.I g0.L nPiM rm.piConsts r0)).flatMap fun g => [g.1.toNat, g.2.toNat]) ++
      u32sLE ((g1.ands.toList.map fun (r1, r0) =>
        (remapImplLit g0.I g0.L g0.A nPiM rm r1,
         remapImplLit g0.I g0.L g0.A nPiM rm r0)).flatMap fun g => [g.1.toNat, g.2.toNat]) := by
    rw [hPDef]; dsimp only
    simp only [Array.toList_append, Array.toList_map, List.flatMap_append, u32sLE]
  have hB2Split : (cec2Bs2.drop 20).take (8 * nGatesM) =
      (cec2Bs1.drop 20).take (8 * g0.A) ++ (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) := by
    rw [hNGM, Nat.mul_add, List.take_add]
    congr 1
    · rw [hdt, hAnd1Pfx, ← hdt]
    · rw [List.drop_drop, Nat.add_comm]
  have hEncOutsTake : ((encodeCecProbOf p).drop (20 + 8 * nGatesM)).take (8 * g0.O) =
      u32sLE (poPairs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    have hPfxLen :
        (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM] ++
          u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat])).length =
          20 + 8 * nGatesM := by rw [List.length_append, hHdrLen, hGatesLen]
    rw [hEncUnfold, List.drop_left' hPfxLen]
    by_cases hOZ : g0.O = 0
    · dsimp only [poPairs]; rw [hOZ]; simp [u32sLE]
    · have hNe : (poPairs ++ latchPairs).isEmpty = false := by
        cases hEm : (poPairs ++ latchPairs).isEmpty
        · rfl
        · exfalso
          have h0 : (poPairs ++ latchPairs).length = 0 :=
            List.eq_nil_iff_length_eq_zero.mp (List.isEmpty_iff.mp hEm)
          rw [List.length_append, hPoLen] at h0; omega
      have hPOuts : p.outs = poPairs ++ latchPairs := by
        have hOutsDef : buildStepMiterOuts g0 g1 rm =
            if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := by
          unfold buildStepMiterOuts; dsimp only [poPairs, latchPairs, fdLatchPairOf]
          rw [← hNPiM]; rfl
        rw [hPDef]; dsimp only; rw [hOutsDef, hNe]; rfl
      rw [hPOuts, List.flatMap_append, u32sLE_append]
      exact List.take_left' (by rw [hPairLen, hPoLen])
  rw [List.take_add (l := cec2Bs3) (i := 20 + 8 * nGatesM) (j := 8 * g0.O),
    List.take_add (l := cec2Bs3) (i := 20) (j := 8 * nGatesM),
    List.take_add (l := encodeCecProbOf p) (i := 20 + 8 * nGatesM) (j := 8 * g0.O),
    List.take_add (l := encodeCecProbOf p) (i := 20) (j := 8 * nGatesM)]
  congr 1
  · congr 1
    · rw [hPoHdr, hEncHdr]
    · rw [hPoGates, hB2Split, hAnd0Take, hAnd1Take, hEncGates, hNodesList]
  · rw [hPoOuts, hEncOutsTake]


/-! ## 2. Separated-Arena Single-Stage Termination Wrappers -/

private abbrev zsFnFdFillTables : Fn := ⟨"fd_fill_tables", [i64], [], fd_fill_tables_body⟩
private abbrev zsFnFdParseLatches : Fn :=
  ⟨"fd_parse_latches", [i64, i32], [.bool], fd_parse_latches_body⟩
private abbrev zsFnFdParseOuts : Fn := ⟨"fd_parse_outs", [i64, i32], [.bool], fd_parse_outs_body⟩
private abbrev zsFnFdEmitAnds : Fn := ⟨"fd_emit_ands", [i64, i32], [.bool], fd_emit_ands_body⟩
private abbrev zsFnFdEmitPo : Fn := ⟨"fd_emit_po_pairs", [i64], [], fd_emit_po_pairs_body⟩
private abbrev zsFnFdEmitLatch : Fn := ⟨"fd_emit_latch_pairs", [i64], [], fd_emit_latch_pairs_body⟩
private abbrev zsFnFdInitCtx : Fn := ⟨"fd_init_ctx", [i64], [i64], fd_init_ctx_body⟩

private structure ZSFdStageProps (s : FdCtxState) (ρ : Placement)
    (packBs a0 a1 rmBs : List UInt8) (hdr0 hdr1 : AigerHdr) (rm : RMap) : Prop where
  hV : ZSValidPlacement zsFdRunCfg ρ
  hsz0 : packBs.length = ρ.size 0
  hp : parseFdPairPack packBs = some (a0, a1, rmBs)
  hpr0 : hdr0.M ≤ aigerMaxM ∧ hdr0.M = hdr0.I + hdr0.L + hdr0.A
  hpr1 : hdr1.M ≤ aigerMaxM ∧ hdr1.M = hdr1.I + hdr1.L + hdr1.A
  hrm : parseRMap rmBs hdr0.I hdr0.L hdr1.L = some rm
  hIeq : hdr0.I = hdr1.I
  hOeq : hdr0.O = hdr1.O
  hOle : hdr0.O ≤ fdCecMaxOutNat
  hNOle : (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) ≤ fdCecMaxOutNat
  hMaxN : hdr0.I + hdr0.L + rm.nFree + 1 + (hdr0.A + hdr1.A) < fdCecMaxNodesNat
  ha0p : s.aig0_ptr = ρ.base 0 + 32#64
  ha0l : s.aig0_len = fdPackRd64 packBs 8
  ha1p : s.aig1_ptr = ρ.base 0 + 32#64 + fdPackRd64 packBs 8
  ha1l : s.aig1_len = fdPackRd64 packBs 16
  hrmp : s.rmap_ptr = ρ.base 0 + 32#64 + fdPackRd64 packBs 8 + fdPackRd64 packBs 16
  hrml : s.rmap_len = fdPackRd64 packBs 24
  hwp : s.work_ptr = ρ.base 2
  hM0 : s.M0.toNat = hdr0.M
  hI0 : s.I0.toNat = hdr0.I
  hL0 : s.L0.toNat = hdr0.L
  hO0 : s.O0.toNat = hdr0.O
  hA0 : s.A0.toNat = hdr0.A
  hM1 : s.M1.toNat = hdr1.M
  hI1 : s.I1.toNat = hdr1.I
  hL1 : s.L1.toNat = hdr1.L
  hO1 : s.O1.toNat = hdr1.O
  hA1 : s.A1.toNat = hdr1.A
  hNFr : s.n_free.toNat = rm.nFree
  hNMap : s.n_mapped.toNat = fdNMapped rm
  hNPiC : s.n_pi_const.toNat = rm.piConsts.length
  hNPiM : s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree
  hNGM : s.n_gates_m.toNat = hdr0.A + hdr1.A
  hNOM : s.n_out_m.toNat = (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm)
  hCecLen : s.cec2_len.toNat = 20 + 8 * s.n_gates_m.toNat + 8 * s.n_out_m.toNat

private theorem ZSFdStageProps.with_pos0 {s : FdCtxState} {ρ : Placement}
    {packBs a0 a1 rmBs : List UInt8} {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm) (p : BitVec 64) :
    ZSFdStageProps { s with pos0 := p } ρ packBs a0 a1 rmBs hdr0 hdr1 rm :=
  ⟨h.hV, h.hsz0, h.hp, h.hpr0, h.hpr1, h.hrm, h.hIeq, h.hOeq, h.hOle, h.hNOle, h.hMaxN,
    h.ha0p, h.ha0l, h.ha1p, h.ha1l, h.hrmp, h.hrml, h.hwp,
    h.hM0, h.hI0, h.hL0, h.hO0, h.hA0, h.hM1, h.hI1, h.hL1, h.hO1, h.hA1,
    h.hNFr, h.hNMap, h.hNPiC, h.hNPiM, h.hNGM, h.hNOM, h.hCecLen⟩

private theorem ZSFdStageProps.with_pos1 {s : FdCtxState} {ρ : Placement}
    {packBs a0 a1 rmBs : List UInt8} {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm) (p : BitVec 64) :
    ZSFdStageProps { s with pos1 := p } ρ packBs a0 a1 rmBs hdr0 hdr1 rm :=
  ⟨h.hV, h.hsz0, h.hp, h.hpr0, h.hpr1, h.hrm, h.hIeq, h.hOeq, h.hOle, h.hNOle, h.hMaxN,
    h.ha0p, h.ha0l, h.ha1p, h.ha1l, h.hrmp, h.hrml, h.hwp,
    h.hM0, h.hI0, h.hL0, h.hO0, h.hA0, h.hM1, h.hI1, h.hL1, h.hO1, h.hA1,
    h.hNFr, h.hNMap, h.hNPiC, h.hNPiM, h.hNGM, h.hNOM, h.hCecLen⟩

private theorem ZSFdStageProps.packBounds {s : FdCtxState} {ρ : Placement}
    {packBs a0 a1 rmBs : List UInt8} {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm) :
    s.aig0_len.toNat = a0.length ∧ s.aig1_len.toNat = a1.length ∧
    s.rmap_len.toNat = rmBs.length ∧
    s.aig0_ptr.toNat + s.aig0_len.toNat < 2 ^ 64 ∧
    s.aig1_ptr.toNat + s.aig1_len.toNat < 2 ^ 64 ∧
    (s.rmap_len ≠ 0#64 → s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64) ∧
    bytes (ρ.base 0) packBs =
      (bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆
        bytes s.aig1_ptr a1 ⋆ bytes s.rmap_ptr rmBs) := by
  have hfit0 : (ρ.base 0).toNat + packBs.length < 2 ^ 64 := by
    have := h.hV.fits 0 (by decide); have := h.hsz0; omega
  have hnn0 : ρ.base 0 ≠ 0#64 := h.hV.nonnull 0 (by decide)
  have hpos0 : 0 < (ρ.base 0).toNat := Nat.pos_of_ne_zero fun hz => hnn0 (BitVec.eq_of_toNat_eq hz)
  obtain ⟨h32, ha0l, ha1l, hrml, hsum, hsp⟩ := zs_fd_pack_split_mem h.hp (by omega)
  have hp0 : s.aig0_ptr.toNat = (ρ.base 0).toNat + 32 := by
    rw [h.ha0p, BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hp1 : s.aig1_ptr.toNat = (ρ.base 0).toNat + 32 + (fdPackRd64 packBs 8).toNat := by
    rw [h.ha1p, BitVec.toNat_add, show (ρ.base 0 + 32#64).toNat = (ρ.base 0).toNat + 32 from
      by rw [← h.ha0p]; exact hp0, Nat.mod_eq_of_lt (by omega)]
  have hpr : s.rmap_ptr.toNat =
      (ρ.base 0).toNat + 32 + (fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat := by
    rw [h.hrmp, BitVec.toNat_add,
      show (ρ.base 0 + 32#64 + fdPackRd64 packBs 8).toNat =
        (ρ.base 0).toNat + 32 + (fdPackRd64 packBs 8).toNat from by rw [← h.ha1p]; exact hp1,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [h.ha0l, ha0l], by rw [h.ha1l, ha1l], by rw [h.hrml, hrml],
    by rw [hp0, h.ha0l]; omega, by rw [hp1, h.ha1l]; omega,
    fun _ => ⟨fun hz => by have : s.rmap_ptr.toNat = 0 := (by rw [hz]; rfl); omega,
      by rw [hpr, h.hrml]; omega⟩, ?_⟩
  rw [h.ha0p, h.ha1p, h.hrmp]; exact hsp (ρ.base 0)

private theorem zs_fd_fill_tables_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {m : Mem 64}
    (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hpil : piVal.length = hdr0.I) (hr1l : r1Latch.length = hdr1.L)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ f m', interpFn cecFrontDoorReducerModule f zsFnFdFillTables (ρ.base 3, ()) m = .ok () m' ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
        fdCtxMem (ρ.base 3) s) m' := by
  obtain ⟨_, _, hrml, _, _, hrmNw, hsp⟩ := hP.packBounds
  have hfit0 : (ρ.base 0).toNat + packBs.length < 2 ^ 64 := by
    have := hP.hV.fits 0 (by decide); have := hP.hsz0; omega
  have hrmFit : rmBs.length ≤ 2 ^ 64 := by
    have := hP.hrml; have := (fdPackRd64 packBs 24).isLt; omega
  have hfn : zsFnFdFillTables ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 14 rfl
  have hRd := zs_fdReducer_has_at 0 _ rfl (zs_fdReducer_mem_of_getElem? 0 rfl)
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  let Rrem : Mem 64 → Prop :=
    bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆ bytes s.aig1_ptr a1 ⋆
    cecPairDescMem (ρ.base 1) d ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
  have hm0 : (Eq ((toFdCtx s).At (ρ.base 3)) ⋆ array (t := i32) s.pi_val piVal ⋆
      bytesMem s.rmap_ptr rmBs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆ Rrem) m := by
    rw [hsp, fdCtxMem_eq_At] at hm
    unfold zsFdWorkSlices at hm
    rw [bytesMem_eq_bytes _ _ hrmFit]
    dsimp only [Rrem, off, szPi, szR1, szL0, szO0, need]
    fperm hm
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv) zsFnFdFillTables.body
      (ρ.base 3, ()) m (fun _ m' =>
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
          fdCtxMem (ρ.base 3) s) m') (fun _ _ _ _ => False) := by
    refine fd_fill_tables_sep_wp _ hRd (ρ.base 3) m _ _ s rmBs cec2Bs piVal r1Latch hdr0 hdr1 rm
      Rrem hP.hpr0.1 hP.hpr0.2 hP.hpr1.1 hP.hpr1.2 hP.hrm hP.hI0 hP.hL0 hP.hL1 hP.hNPiC hP.hNPiM
      hP.hNGM (by rw [hP.hNPiM, hP.hNGM]; exact hP.hMaxN) hpil hr1l hrml hrmNw hm0 ?_
    intro m' hm'
    rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
    rw [bytesMem_eq_bytes _ _ hrmFit] at hm'
    dsimp only [Rrem, off, szPi, szR1, szL0, szO0, need] at hm'
    fperm hm'
  obtain ⟨f, ⟨⟩, m', hr, hm'⟩ := zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, m', hr, hm'⟩

private theorem zs_fd_parse_latches_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {m : Mem 64}
    (isImpl : BitVec 32) (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hl0l : lnxt0.length = hdr0.L) (hl1l : lnxt1.length = hdr1.L)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (lnxt0' lnxt1' : List (BitVec 32)) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdParseLatches (ρ.base 3, isImpl, ()) m =
        .ok (ok, ()) m' ∧
      lnxt0'.length = hdr0.L ∧ lnxt1'.length = hdr1.L ∧
      (ok = true →
        if isImpl == 0#32 then
          ∃ (pCur : BitVec 64) (accNxt : Array UInt32) (accRst : Array LatchReset),
            parseLatchesAux a0 hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
              some (accNxt, accRst, pCur.toNat) ∧
            s' = { s with pos0 := pCur } ∧
            lnxt0' = accNxt.toList.map UInt32.toBitVec ∧ lnxt1' = lnxt1
        else
          ∃ (pCur : BitVec 64) (accNxt : Array UInt32) (accRst : Array LatchReset),
            parseLatchesAux a1 hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
              some (accNxt, accRst, pCur.toNat) ∧
            s' = { s with pos1 := pCur } ∧
            lnxt1' = accNxt.toList.map UInt32.toBitVec ∧ lnxt0' = lnxt0) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0' out0 lnxt1' out1 ⋆
        fdCtxMem (ρ.base 3) s') m' := by
  obtain ⟨ha0l, ha1l, _, ha0Nw, ha1Nw, _, hsp⟩ := hP.packBounds
  have hfn : zsFnFdParseLatches ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 9 rfl
  have hPch := zs_fdReducer_has_at 3 _ rfl (zs_fdReducer_mem_of_getElem? 3 rfl)
  have hPnum := zs_fdReducer_has_at 4 _ rfl (zs_fdReducer_mem_of_getElem? 4 rfl)
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have ha0Fit : a0.length ≤ 2 ^ 64 := by have := s.aig0_len.isLt; omega
  have ha1Fit : a1.length ≤ 2 ^ 64 := by have := s.aig1_len.isLt; omega
  have hL0Fit : lnxt0.length ≤ 2 ^ 61 := by
    have := hP.hpr0.1; have := hP.hpr0.2; unfold aigerMaxM at *; omega
  have hL1Fit : lnxt1.length ≤ 2 ^ 61 := by
    have := hP.hpr1.1; have := hP.hpr1.2; unfold aigerMaxM at *; omega
  by_cases h0 : isImpl = 0#32
  · have hb0 : (isImpl == 0#32) = true := by rw [h0]; rfl
    let Rloop : Mem 64 → Prop :=
      bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig1_ptr a1 ⋆ bytes s.rmap_ptr rmBs ⋆
      cecPairDescMem (ρ.base 1) d ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
      array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
      region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
    have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv)
        zsFnFdParseLatches.body (ρ.base 3, isImpl, ()) m
        (fun (ok, ()) m' => ∃ s' lnxt0' lnxt1',
          lnxt0'.length = hdr0.L ∧ lnxt1'.length = hdr1.L ∧
          (ok = true → ∃ pCur accNxt accRst,
            parseLatchesAux a0 hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
              some (accNxt, accRst, pCur.toNat) ∧
            s' = { s with pos0 := pCur } ∧
            lnxt0' = accNxt.toList.map UInt32.toBitVec ∧ lnxt1' = lnxt1) ∧
          (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
            zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0' out0 lnxt1' out1 ⋆
            fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
      refine fd_parse_latches_core _ hPch hPnum (ρ.base 3) isImpl m _ _ s s.aig0_ptr s.aig0_len
        s.pos0 s.I0 s.L0 s.M0 s.lnxt0 hdr0 lnxt0 a0 Rloop
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        (fun _ => rfl) (fun h => absurd h0 h)
        ha0l ha0Nw ha0Fit hP.hpr0 hP.hI0 hP.hL0 hP.hM0 hl0l hL0Fit ?_ ?_ ?_
      · rw [hsp, fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
        rw [bytesMem_eq_bytes _ _ ha0Fit]
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
      · intro lnxt' m' hlen hm'
        refine ⟨s, lnxt', lnxt1, hlen, hl1l, (fun h => (by cases h)), ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha0Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
      · intro pCur lnxt' accNxt accRst m' hlen heq hpar hm'
        simp only [hb0, ↓reduceIte] at hm'
        refine ⟨{ s with pos0 := pCur }, lnxt', lnxt1, hlen, hl1l,
          fun _ => ⟨pCur, accNxt, accRst, hpar, rfl, heq, rfl⟩, ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha0Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', l0', l1', hl0', hl1', hok, hm'⟩ :=
      zs_fdReducer_wp_term hMod hfn hwp
    exact ⟨f, ok, s', l0', l1', m', hr, hl0', hl1', by simpa only [hb0, ↓reduceIte] using hok, hm'⟩
  · have hb0 : (isImpl == 0#32) = false := beq_false_of_ne h0
    let Rloop : Mem 64 → Prop :=
      bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆ bytes s.rmap_ptr rmBs ⋆
      cecPairDescMem (ρ.base 1) d ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
      array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
      region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
    have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv)
        zsFnFdParseLatches.body (ρ.base 3, isImpl, ()) m
        (fun (ok, ()) m' => ∃ s' lnxt0' lnxt1',
          lnxt0'.length = hdr0.L ∧ lnxt1'.length = hdr1.L ∧
          (ok = true → ∃ pCur accNxt accRst,
            parseLatchesAux a1 hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
              some (accNxt, accRst, pCur.toNat) ∧
            s' = { s with pos1 := pCur } ∧
            lnxt1' = accNxt.toList.map UInt32.toBitVec ∧ lnxt0' = lnxt0) ∧
          (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
            zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0' out0 lnxt1' out1 ⋆
            fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
      refine fd_parse_latches_core _ hPch hPnum (ρ.base 3) isImpl m _ _ s s.aig1_ptr s.aig1_len
        s.pos1 s.I1 s.L1 s.M1 s.lnxt1 hdr1 lnxt1 a1 Rloop
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        (fun h => absurd h h0) (fun _ => rfl)
        ha1l ha1Nw ha1Fit hP.hpr1 hP.hI1 hP.hL1 hP.hM1 hl1l hL1Fit ?_ ?_ ?_
      · rw [hsp, fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
        rw [bytesMem_eq_bytes _ _ ha1Fit]
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
      · intro lnxt' m' hlen hm'
        refine ⟨s, lnxt0, lnxt', hl0l, hlen, (fun h => (by cases h)), ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha1Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
      · intro pCur lnxt' accNxt accRst m' hlen heq hpar hm'
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hm'
        refine ⟨{ s with pos1 := pCur }, lnxt0, lnxt', hl0l, hlen,
          fun _ => ⟨pCur, accNxt, accRst, hpar, rfl, heq, rfl⟩, ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha1Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', l0', l1', hl0', hl1', hok, hm'⟩ :=
      zs_fdReducer_wp_term hMod hfn hwp
    exact ⟨f, ok, s', l0', l1', m', hr, hl0', hl1',
      by simpa only [hb0, Bool.false_eq_true, ↓reduceIte] using hok, hm'⟩

private theorem zs_fd_parse_outs_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {m : Mem 64}
    (isImpl : BitVec 32) (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (ho0l : out0.length = hdr0.O) (ho1l : out1.length = hdr1.O)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (out0' out1' : List (BitVec 32)) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdParseOuts (ρ.base 3, isImpl, ()) m =
        .ok (ok, ()) m' ∧
      out0'.length = hdr0.O ∧ out1'.length = hdr1.O ∧
      (ok = true →
        if isImpl == 0#32 then
          ∃ (pCur : BitVec 64) (accOut : Array UInt32),
            parseAigOutsAux a0 hdr0.M hdr0.O s.pos0.toNat #[] = some (accOut, pCur.toNat) ∧
            s' = { s with pos0 := pCur } ∧
            out0' = accOut.toList.map UInt32.toBitVec ∧ out1' = out1
        else
          ∃ (pCur : BitVec 64) (accOut : Array UInt32),
            parseAigOutsAux a1 hdr1.M hdr1.O s.pos1.toNat #[] = some (accOut, pCur.toNat) ∧
            s' = { s with pos1 := pCur } ∧
            out1' = accOut.toList.map UInt32.toBitVec ∧ out0' = out0) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1' ⋆
        fdCtxMem (ρ.base 3) s') m' := by
  obtain ⟨ha0l, ha1l, _, ha0Nw, ha1Nw, _, hsp⟩ := hP.packBounds
  have hfn : zsFnFdParseOuts ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 10 rfl
  have hPch := zs_fdReducer_has_at 3 _ rfl (zs_fdReducer_mem_of_getElem? 3 rfl)
  have hPnum := zs_fdReducer_has_at 4 _ rfl (zs_fdReducer_mem_of_getElem? 4 rfl)
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have ha0Fit : a0.length ≤ 2 ^ 64 := by have := s.aig0_len.isLt; omega
  have ha1Fit : a1.length ≤ 2 ^ 64 := by have := s.aig1_len.isLt; omega
  have hO0Fit : out0.length ≤ 2 ^ 61 := by
    have := hP.hOle; unfold fdCecMaxOutNat at *; omega
  have hO1Fit : out1.length ≤ 2 ^ 61 := by
    have := hP.hOle; have := hP.hOeq; unfold fdCecMaxOutNat at *; omega
  by_cases h0 : isImpl = 0#32
  · have hb0 : (isImpl == 0#32) = true := by rw [h0]; rfl
    let Rloop : Mem 64 → Prop :=
      bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig1_ptr a1 ⋆ bytes s.rmap_ptr rmBs ⋆
      cecPairDescMem (ρ.base 1) d ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
      region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
    have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv)
        zsFnFdParseOuts.body (ρ.base 3, isImpl, ()) m
        (fun (ok, ()) m' => ∃ s' out0' out1',
          out0'.length = hdr0.O ∧ out1'.length = hdr1.O ∧
          (ok = true → ∃ pCur accOut,
            parseAigOutsAux a0 hdr0.M hdr0.O s.pos0.toNat #[] = some (accOut, pCur.toNat) ∧
            s' = { s with pos0 := pCur } ∧
            out0' = accOut.toList.map UInt32.toBitVec ∧ out1' = out1) ∧
          (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
            zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1' ⋆
            fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
      refine fd_parse_outs_core _ hPch hPnum (ρ.base 3) isImpl m _ _ s s.aig0_ptr s.aig0_len
        s.pos0 s.O0 s.M0 s.out0 hdr0 out0 a0 Rloop
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        (fun _ => rfl) (fun h => absurd h0 h) (fun _ => rfl) (fun h => absurd h0 h)
        ha0l ha0Nw hP.hpr0 hP.hO0 hP.hM0 ho0l hO0Fit ?_ ?_ ?_
      · rw [hsp, fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
        rw [bytesMem_eq_bytes _ _ ha0Fit]
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
      · intro out' m' hlen hm'
        refine ⟨s, out', out1, hlen, ho1l, (fun h => (by cases h)), ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha0Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
      · intro pCur out' accOut m' hlen heq hpar hm'
        simp only [hb0, ↓reduceIte] at hm'
        refine ⟨{ s with pos0 := pCur }, out', out1, hlen, ho1l,
          fun _ => ⟨pCur, accOut, hpar, rfl, heq, rfl⟩, ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha0Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', o0', o1', ho0', ho1', hok, hm'⟩ :=
      zs_fdReducer_wp_term hMod hfn hwp
    exact ⟨f, ok, s', o0', o1', m', hr, ho0', ho1', by simpa only [hb0, ↓reduceIte] using hok, hm'⟩
  · have hb0 : (isImpl == 0#32) = false := beq_false_of_ne h0
    let Rloop : Mem 64 → Prop :=
      bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆ bytes s.rmap_ptr rmBs ⋆
      cecPairDescMem (ρ.base 1) d ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
      array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
      region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
    have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv)
        zsFnFdParseOuts.body (ρ.base 3, isImpl, ()) m
        (fun (ok, ()) m' => ∃ s' out0' out1',
          out0'.length = hdr0.O ∧ out1'.length = hdr1.O ∧
          (ok = true → ∃ pCur accOut,
            parseAigOutsAux a1 hdr1.M hdr1.O s.pos1.toNat #[] = some (accOut, pCur.toNat) ∧
            s' = { s with pos1 := pCur } ∧
            out1' = accOut.toList.map UInt32.toBitVec ∧ out0' = out0) ∧
          (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
            zsFdWorkSlices s' usable cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1' ⋆
            fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
      refine fd_parse_outs_core _ hPch hPnum (ρ.base 3) isImpl m _ _ s s.aig1_ptr s.aig1_len
        s.pos1 s.O1 s.M1 s.out1 hdr1 out1 a1 Rloop
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        (fun h => absurd h h0) (fun _ => rfl) (fun h => absurd h h0) (fun _ => rfl)
        ha1l ha1Nw hP.hpr1 hP.hO1 hP.hM1 ho1l hO1Fit ?_ ?_ ?_
      · rw [hsp, fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
        rw [bytesMem_eq_bytes _ _ ha1Fit]
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
      · intro out' m' hlen hm'
        refine ⟨s, out0, out', ho0l, hlen, (fun h => (by cases h)), ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha1Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
      · intro pCur out' accOut m' hlen heq hpar hm'
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hm'
        refine ⟨{ s with pos1 := pCur }, out0, out', ho0l, hlen,
          fun _ => ⟨pCur, accOut, hpar, rfl, heq, rfl⟩, ?_⟩
        rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices
        rw [bytesMem_eq_bytes _ _ ha1Fit] at hm'
        dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', o0', o1', ho0', ho1', hok, hm'⟩ :=
      zs_fdReducer_wp_term hMod hfn hwp
    exact ⟨f, ok, s', o0', o1', m', hr, ho0', ho1',
      by simpa only [hb0, Bool.false_eq_true, ↓reduceIte] using hok, hm'⟩

private theorem zs_fd_emit_ands_gold_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8} {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {m : Mem 64}
    (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hcl : cec2Bs.length = s.cec2_len.toNat)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdEmitAnds (ρ.base 3, 0#32, ()) m =
        .ok (ok, ()) m' ∧
      cec2Bs'.length = cec2Bs.length ∧
      (ok = true → ∃ (pCur : BitVec 64) (accAnds : Array (UInt32 × UInt32)),
        parseAigAndsAux a0 hdr0.I hdr0.L hdr0.A 0 s.pos0.toNat #[] =
          some (accAnds, pCur.toNat) ∧
        s' = { s with pos0 := pCur } ∧
        (cec2Bs'.drop 20).take (8 * hdr0.A) =
          u32sLE ((accAnds.toList.map fun (r1, r0) =>
            (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
             remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
            fun g => [g.1.toNat, g.2.toNat])) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s' usable cec2Bs' (fdPiValList rm hdr0.I)
          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
        fdCtxMem (ρ.base 3) s') m' := by
  obtain ⟨ha0l, _, _, ha0Nw, _, _, hsp⟩ := hP.packBounds
  have hfn : zsFnFdEmitAnds ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 11 rfl
  have hWr := zs_fdReducer_has_at 1 _ rfl (zs_fdReducer_mem_of_getElem? 1 rfl)
  have hPv := zs_fdReducer_has_at 5 _ rfl (zs_fdReducer_mem_of_getElem? 5 rfl)
  have hRG := zs_fdReducer_has_at 7 _ rfl (zs_fdReducer_mem_of_getElem? 7 rfl)
  have ha0Fit : a0.length ≤ 2 ^ 64 := by have := s.aig0_len.isLt; omega
  have hRmWf := parseRMap_wf hP.hrm
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  let Rloop : Mem 64 → Prop :=
    bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig1_ptr a1 ⋆ bytes s.rmap_ptr rmBs ⋆
    cecPairDescMem (ρ.base 1) d ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv) zsFnFdEmitAnds.body
      (ρ.base 3, 0#32, ()) m
      (fun (ok, ()) m' => ∃ s' cec2Bs',
        cec2Bs'.length = cec2Bs.length ∧
        (ok = true → ∃ pCur accAnds,
          parseAigAndsAux a0 hdr0.I hdr0.L hdr0.A 0 s.pos0.toNat #[] =
            some (accAnds, pCur.toNat) ∧
          s' = { s with pos0 := pCur } ∧
          (cec2Bs'.drop 20).take (8 * hdr0.A) =
            u32sLE ((accAnds.toList.map fun (r1, r0) =>
              (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
               remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
              fun g => [g.1.toNat, g.2.toNat])) ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          zsFdWorkSlices s' usable cec2Bs' (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
          fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
    refine fd_emit_ands_gold _ hWr hPv hRG (ρ.base 3) 0#32 rfl m _ _ s hdr0 rm cec2Bs a0 _ Rloop
      rfl ha0l ha0Nw hP.hpr0 hP.hM0.symm hP.hI0 hP.hL0 hP.hA0
      (by rw [hP.hI0, hP.hL0]; exact hP.hNPiM)
      (by rw [hP.hNPiM, hP.hA0, hP.hA1]; exact hP.hMaxN)
      (by rw [hP.hI0, hP.hL0, hP.hL1]; exact hRmWf)
      (by rw [hcl, hP.hCecLen, hP.hNGM]; omega) (by rw [hcl]; exact s.cec2_len.isLt) ?_ ?_ ?_
    · rw [hsp] at hm; unfold zsFdWorkSlices at hm
      rw [hP.hI0, hP.hL0, bytesMem_eq_bytes _ _ ha0Fit]
      dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
    · intro cec2' m' hlen hm'
      refine ⟨s, cec2', hlen, (fun h => (by cases h)), ?_⟩
      rw [hsp]; unfold zsFdWorkSlices
      rw [hP.hI0, hP.hL0, bytesMem_eq_bytes _ _ ha0Fit] at hm'
      rw [hlen]; dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    · intro pCur cec2' accAnds m' hlen _ _ htake hpar hm'
      rw [hP.hI0, hP.hL0] at htake hm'
      refine ⟨{ s with pos0 := pCur }, cec2', hlen, fun _ => ⟨pCur, accAnds, hpar, rfl, htake⟩, ?_⟩
      rw [hsp]; unfold zsFdWorkSlices
      rw [bytesMem_eq_bytes _ _ ha0Fit] at hm'
      rw [hlen]; dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
  obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', c', hcl', hok, hm'⟩ :=
    zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, ok, s', c', m', hr, hcl', hok, hm'⟩

private theorem zs_fd_emit_ands_impl_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8} {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {m : Mem 64}
    (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hcl : cec2Bs.length = s.cec2_len.toNat)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdEmitAnds (ρ.base 3, 1#32, ()) m =
        .ok (ok, ()) m' ∧
      cec2Bs'.length = cec2Bs.length ∧
      (ok = true → ∃ (pCur : BitVec 64) (accAnds : Array (UInt32 × UInt32)),
        parseAigAndsAux a1 hdr1.I hdr1.L hdr1.A 0 s.pos1.toNat #[] =
          some (accAnds, pCur.toNat) ∧
        s' = { s with pos1 := pCur } ∧
        cec2Bs'.take (20 + 8 * hdr0.A) = cec2Bs.take (20 + 8 * hdr0.A) ∧
        (cec2Bs'.drop (20 + 8 * hdr0.A)).take (8 * hdr1.A) =
          u32sLE ((accAnds.toList.map fun (r1, r0) =>
            (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
             remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)).flatMap
            fun g => [g.1.toNat, g.2.toNat])) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s' usable cec2Bs' (fdPiValList rm hdr0.I)
          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
        fdCtxMem (ρ.base 3) s') m' := by
  obtain ⟨_, ha1l, _, _, ha1Nw, _, hsp⟩ := hP.packBounds
  have hfn : zsFnFdEmitAnds ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 11 rfl
  have hWr := zs_fdReducer_has_at 1 _ rfl (zs_fdReducer_mem_of_getElem? 1 rfl)
  have hPv := zs_fdReducer_has_at 5 _ rfl (zs_fdReducer_mem_of_getElem? 5 rfl)
  have hRI := zs_fdReducer_has_at 8 _ rfl (zs_fdReducer_mem_of_getElem? 8 rfl)
  have ha1Fit : a1.length ≤ 2 ^ 64 := by have := s.aig1_len.isLt; omega
  have hRmWf := parseRMap_wf hP.hrm
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  let Rloop : Mem 64 → Prop :=
    bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆ bytes s.rmap_ptr rmBs ⋆
    cecPairDescMem (ρ.base 1) d ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
  have hI01 : s.I1 = s.I0 := BitVec.eq_of_toNat_eq (by rw [hP.hI1, hP.hI0, hP.hIeq])
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv) zsFnFdEmitAnds.body
      (ρ.base 3, 1#32, ()) m
      (fun (ok, ()) m' => ∃ s' cec2Bs',
        cec2Bs'.length = cec2Bs.length ∧
        (ok = true → ∃ pCur accAnds,
          parseAigAndsAux a1 hdr1.I hdr1.L hdr1.A 0 s.pos1.toNat #[] =
            some (accAnds, pCur.toNat) ∧
          s' = { s with pos1 := pCur } ∧
          cec2Bs'.take (20 + 8 * hdr0.A) = cec2Bs.take (20 + 8 * hdr0.A) ∧
          (cec2Bs'.drop (20 + 8 * hdr0.A)).take (8 * hdr1.A) =
            u32sLE ((accAnds.toList.map fun (r1, r0) =>
              (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
               remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)).flatMap
              fun g => [g.1.toNat, g.2.toNat])) ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          zsFdWorkSlices s' usable cec2Bs' (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
          fdCtxMem (ρ.base 3) s') m') (fun _ _ _ _ => False) := by
    refine fd_emit_ands_impl _ hWr hPv hRI (ρ.base 3) 1#32 (by decide) m _ _ s hdr1 rm cec2Bs a1
      _ Rloop rfl ha1l ha1Nw hP.hpr1 hP.hM1.symm hP.hI1 hP.hL1 hP.hA1 hI01
      (by rw [hP.hI0, hP.hL0]; exact hP.hNPiM)
      (by rw [hP.hNPiM, hP.hA0, hP.hA1]; exact hP.hMaxN)
      (by rw [hP.hI0, hP.hL0, hP.hL1]; exact hRmWf)
      (by rw [hcl, hP.hCecLen, hP.hNGM, hP.hA0]; omega) (by rw [hcl]; exact s.cec2_len.isLt)
      ?_ ?_ ?_
    · rw [hsp] at hm; unfold zsFdWorkSlices at hm
      rw [hP.hI0, hP.hL0, bytesMem_eq_bytes _ _ ha1Fit]
      dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need]; fperm hm
    · intro cec2' m' hlen hm'
      refine ⟨s, cec2', hlen, (fun h => (by cases h)), ?_⟩
      rw [hsp]; unfold zsFdWorkSlices
      rw [hP.hI0, hP.hL0, bytesMem_eq_bytes _ _ ha1Fit] at hm'
      rw [hlen]; dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
    · intro pCur cec2' accAnds m' hlen hpfx _ htake hpar hm'
      rw [hP.hA0] at hpfx
      rw [hP.hI0, hP.hL0, hP.hA0] at htake
      rw [hP.hI0, hP.hL0] at hm'
      refine ⟨{ s with pos1 := pCur }, cec2', hlen,
        fun _ => ⟨pCur, accAnds, hpar, rfl, hpfx, htake⟩, ?_⟩
      rw [hsp]; unfold zsFdWorkSlices
      rw [bytesMem_eq_bytes _ _ ha1Fit] at hm'
      rw [hlen]; dsimp only [Rloop, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
  obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', c', hcl', hok, hm'⟩ :=
    zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, ok, s', c', m', hr, hcl', hok, hm'⟩

private theorem zs_fd_emit_po_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8} {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {g0 g1 : AigerSeq} {m : Mem 64}
    (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hcl : cec2Bs.length = s.cec2_len.toNat)
    (ho0l : out0.length = hdr0.O) (ho1l : out1.length = hdr1.O)
    (hOut0Eq : out0 = g0.outs.toList.map UInt32.toBitVec)
    (hOut1Eq : out1 = g1.outs.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf)
    (hg0I : g0.I = hdr0.I) (hg0L : g0.L = hdr0.L) (hg0O : g0.O = hdr0.O) (hg0A : g0.A = hdr0.A)
    (hg1I : g1.I = hdr1.I) (hg1L : g1.L = hdr1.L) (hg1O : g1.O = hdr1.O) (hg1A : g1.A = hdr1.A)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (cec2Bs' : List UInt8) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdEmitPo (ρ.base 3, ()) m = .ok () m' ∧
      cec2Bs'.length = cec2Bs.length ∧
      cec2Bs'.take 20 = u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
        s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat] ∧
      (cec2Bs'.drop 20).take (8 * s.n_gates_m.toNat) =
        (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) ∧
      (cec2Bs'.drop (20 + 8 * s.n_gates_m.toNat)).take (8 * hdr0.O) =
        u32sLE ((List.ofFn fun j : Fin hdr0.O =>
          (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
           remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0))).flatMap
          fun q => [q.1.toNat, q.2.toNat]) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s usable cec2Bs' (fdPiValList rm hdr0.I)
          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
        fdCtxMem (ρ.base 3) s) m' := by
  have hfn : zsFnFdEmitPo ∈ cecFrontDoorReducerModule.fns := zs_fdReducer_mem_of_getElem? 15 rfl
  have hWr := zs_fdReducer_has_at 1 _ rfl (zs_fdReducer_mem_of_getElem? 1 rfl)
  have hRG := zs_fdReducer_has_at 7 _ rfl (zs_fdReducer_mem_of_getElem? 7 rfl)
  have hRI := zs_fdReducer_has_at 8 _ rfl (zs_fdReducer_mem_of_getElem? 8 rfl)
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  let Rtail : Mem 64 → Prop :=
    bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv) zsFnFdEmitPo.body
      (ρ.base 3, ()) m (fun _ m' => ∃ cec2Bs',
        cec2Bs'.length = cec2Bs.length ∧
        cec2Bs'.take 20 = u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
          s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat] ∧
        (cec2Bs'.drop 20).take (8 * s.n_gates_m.toNat) =
          (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) ∧
        (cec2Bs'.drop (20 + 8 * s.n_gates_m.toNat)).take (8 * hdr0.O) =
          u32sLE ((List.ofFn fun j : Fin hdr0.O =>
            (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0))).flatMap
            fun q => [q.1.toNat, q.2.toNat]) ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          zsFdWorkSlices s usable cec2Bs' (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
          fdCtxMem (ρ.base 3) s) m') (fun _ _ _ _ => False) := by
    refine fd_emit_po_pairs_sep_wp _ hWr hRG hRI (ρ.base 3) m _ _ s rmBs cec2Bs out0 out1 hdr0
      hdr1 rm g0 g1 Rtail hP.hpr0.2 hP.hpr1.2 hP.hrm hP.hIeq hP.hOeq hP.hM0 hP.hI0 hP.hL0 hP.hO0
      hP.hA0 hP.hM1 hP.hL1 hP.hA1 hP.hNPiM hP.hNGM hP.hNOM
      (by rw [hP.hNPiM, hP.hNGM]; exact hP.hMaxN) hP.hCecLen hcl ho0l ho1l hOut0Eq hOut1Eq
      hG0Wf hG1Wf hg0I hg0L hg0O hg0A hg1I hg1L hg1O hg1A ?_ ?_
    · rw [fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
      dsimp only [Rtail, off, szPi, szR1, szL0, szO0, need]; fperm hm
    · intro cec2Bs' m' hLen hT20 hG hO _ hm'
      rw [hP.hI0, hP.hL0] at hm'
      refine ⟨cec2Bs', hLen, hT20, hG, hO, ?_⟩
      rw [fdCtxMem_eq_At]; unfold zsFdWorkSlices; rw [hLen]
      dsimp only [Rtail, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
  obtain ⟨f, ⟨⟩, m', hr, c', hcl', hT20, hG, hO, hm'⟩ :=
    zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, c', m', hr, hcl', hT20, hG, hO, hm'⟩

private theorem zs_fd_emit_latch_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {s : FdCtxState} {ρ : Placement} {usable : Nat}
    {packBs a0 a1 rmBs cec2Bs : List UInt8} {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {d : CecPairDescState} {hdr0 hdr1 : AigerHdr} {rm : RMap} {p : CecProb} {g0 g1 : AigerSeq}
    {m : Mem 64}
    (hP : ZSFdStageProps s ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hcl : cec2Bs.length = s.cec2_len.toNat)
    (hl0l : lnxt0.length = hdr0.L) (hl1l : lnxt1.length = hdr1.L)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf)
    (hg0I : g0.I = hdr0.I) (hg0L : g0.L = hdr0.L) (hg0O : g0.O = hdr0.O) (hg0A : g0.A = hdr0.A)
    (hg1I : g1.I = hdr1.I) (hg1L : g1.L = hdr1.L) (hg1O : g1.O = hdr1.O) (hg1A : g1.A = hdr1.A)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hTakeP : cec2Bs.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
      (encodeCecProbOf p).take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O))
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      zsFdWorkSlices s usable cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (cec2Bs' : List UInt8) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdEmitLatch (ρ.base 3, ()) m = .ok () m' ∧
      cec2Bs'.length = cec2Bs.length ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        zsFdWorkSlices s usable cec2Bs' (fdPiValList rm hdr0.I)
          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
        fdCtxMem (ρ.base 3) s) m' := by
  obtain ⟨_, _, hrml, _, _, hrmNw, hsp⟩ := hP.packBounds
  have hrmFit : rmBs.length ≤ 2 ^ 64 := by have := s.rmap_len.isLt; omega
  have hfn : zsFnFdEmitLatch ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 16 rfl
  have hRd := zs_fdReducer_has_at 0 _ rfl (zs_fdReducer_mem_of_getElem? 0 rfl)
  have hWr := zs_fdReducer_has_at 1 _ rfl (zs_fdReducer_mem_of_getElem? 1 rfl)
  have hRG := zs_fdReducer_has_at 7 _ rfl (zs_fdReducer_mem_of_getElem? 7 rfl)
  have hRI := zs_fdReducer_has_at 8 _ rfl (zs_fdReducer_mem_of_getElem? 8 rfl)
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  let Rtail : Mem 64 → Prop :=
    bytes (ρ.base 0) (packBs.take 32) ⋆ bytes s.aig0_ptr a0 ⋆ bytes s.aig1_ptr a1 ⋆
    cecPairDescMem (ρ.base 1) d ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (s.work_ptr + BitVec.ofNat 64 need) (usable - need)
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv) zsFnFdEmitLatch.body
      (ρ.base 3, ()) m (fun _ m' => ∃ cec2Bs',
        cec2Bs'.length = cec2Bs.length ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          zsFdWorkSlices s usable cec2Bs' (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
          fdCtxMem (ρ.base 3) s) m') (fun _ _ _ _ => False) := by
    refine fd_emit_latch_pairs_sep_wp _ hRd hWr hRG hRI (ρ.base 3) m _ _ s rmBs cec2Bs lnxt0 lnxt1
      hdr0 hdr1 rm p g0 g1 Rtail hP.hpr0.1 hP.hpr0.2 hP.hpr1.1 hP.hpr1.2 hP.hrm hP.hIeq hP.hOle
      hP.hM0 hP.hI0 hP.hL0 hP.hO0 hP.hA0 hP.hM1 hP.hL1 hP.hA1 hP.hNMap hP.hNPiM hP.hNGM hP.hNOM
      (by rw [hP.hNPiM, hP.hNGM]; exact hP.hMaxN) hP.hCecLen hcl hl0l hl1l hrml hrmNw
      hLn0Eq hLn1Eq hG0Wf hG1Wf hg0I hg0L hg0O hg0A hg1I hg1L hg1O hg1A hProb hTakeP ?_ ?_
    · rw [hsp, fdCtxMem_eq_At] at hm; unfold zsFdWorkSlices at hm
      rw [hP.hI0, hP.hL0, bytesMem_eq_bytes _ _ hrmFit]
      dsimp only [Rtail, off, szPi, szR1, szL0, szO0, need]; fperm hm
    · intro cec2Bs' m' hEq hm'
      have hLen' : cec2Bs'.length = cec2Bs.length := by
        have hE := (buildStepMiterProb_encode_eq hProb hG0Wf.ands_sz.symm hG1Wf.ands_sz.symm
          (by rw [(parseRMap_wf hP.hrm).entries_sz, hg1L])).1
        rw [hEq, hE, hg0A, hg1A, hg0O, hcl, hP.hCecLen, hP.hNGM, hP.hNOM]
      refine ⟨cec2Bs', hLen', ?_⟩
      rw [hsp, fdCtxMem_eq_At]; unfold zsFdWorkSlices; rw [hLen']
      rw [bytesMem_eq_bytes _ _ hrmFit] at hm'
      dsimp only [Rtail, off, szPi, szR1, szL0, szO0, need] at hm'; fperm hm'
  obtain ⟨f, ⟨⟩, m', hr, c', hcl', hm'⟩ :=
    zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, c', m', hr, hcl', hm'⟩

/-! ## 3. Full Lock-Step Relocation of `cec_build_aiger_step_miter` -/

private theorem zs_fd_build_miter_of_runs (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {descPtr : BitVec 64} {m : Mem 64}
    {ret : BitVec 64} {P : Mem 64 → Prop}
    {fInit : Nat} {cx : BitVec 64} {m1 : Mem 64}
    (hInit : interpFn cecFrontDoorReducerModule fInit zsFnFdInitCtx (descPtr, ()) m =
      .ok (cx, ()) m1)
    (hZero : cx = 0#64 → (0#64 : BitVec 64) = ret ∧ P m1)
    (hNz : cx ≠ 0#64 →
      ∃ (fFill : Nat) (m2 : Mem 64) (fL0 : Nat) (okL0 : Bool) (m3 : Mem 64),
        interpFn cecFrontDoorReducerModule fFill zsFnFdFillTables (cx, ()) m1 = .ok () m2 ∧
        interpFn cecFrontDoorReducerModule fL0 zsFnFdParseLatches (cx, 0#32, ()) m2 =
          .ok (okL0, ()) m3 ∧
        (okL0 = false → (0#64 : BitVec 64) = ret ∧ P m3) ∧
        (okL0 = true →
          ∃ (fO0 : Nat) (okO0 : Bool) (m4 : Mem 64),
            interpFn cecFrontDoorReducerModule fO0 zsFnFdParseOuts (cx, 0#32, ()) m3 =
              .ok (okO0, ()) m4 ∧
            (okO0 = false → (0#64 : BitVec 64) = ret ∧ P m4) ∧
            (okO0 = true →
              ∃ (fA0 : Nat) (okA0 : Bool) (m5 : Mem 64),
                interpFn cecFrontDoorReducerModule fA0 zsFnFdEmitAnds (cx, 0#32, ()) m4 =
                  .ok (okA0, ()) m5 ∧
                (okA0 = false → (0#64 : BitVec 64) = ret ∧ P m5) ∧
                (okA0 = true →
                  ∃ (fL1 : Nat) (okL1 : Bool) (m6 : Mem 64),
                    interpFn cecFrontDoorReducerModule fL1 zsFnFdParseLatches (cx, 1#32, ()) m5 =
                      .ok (okL1, ()) m6 ∧
                    (okL1 = false → (0#64 : BitVec 64) = ret ∧ P m6) ∧
                    (okL1 = true →
                      ∃ (fO1 : Nat) (okO1 : Bool) (m7 : Mem 64),
                        interpFn cecFrontDoorReducerModule fO1 zsFnFdParseOuts (cx, 1#32, ()) m6 =
                          .ok (okO1, ()) m7 ∧
                        (okO1 = false → (0#64 : BitVec 64) = ret ∧ P m7) ∧
                        (okO1 = true →
                          ∃ (fA1 : Nat) (okA1 : Bool) (m8 : Mem 64),
                            interpFn cecFrontDoorReducerModule fA1 zsFnFdEmitAnds
                              (cx, 1#32, ()) m7 = .ok (okA1, ()) m8 ∧
                            (okA1 = false → (0#64 : BitVec 64) = ret ∧ P m8) ∧
                            (okA1 = true →
                              ∃ (fPo fLa : Nat) (m9 m10 : Mem 64) (sFin : FdCtxState)
                                (Rfin : Mem 64 → Prop),
                                interpFn cecFrontDoorReducerModule fPo zsFnFdEmitPo (cx, ()) m8 =
                                  .ok () m9 ∧
                                interpFn cecFrontDoorReducerModule fLa zsFnFdEmitLatch
                                  (cx, ()) m9 = .ok () m10 ∧
                                (fdCtxMem cx sFin ⋆ Rfin) m10 ∧
                                sFin.cec2_len = ret ∧ P m10))))))) :
    ∃ f m', interpFn cecFrontDoorReducerModule f cecBuildAigerStepMiterFn (descPtr, ()) m =
      .ok (ret, ()) m' ∧ P m' := by
  have hnd := hMod.nodup
  have hfnB : cecBuildAigerStepMiterFn ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 18 rfl
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule
      (fdReducerEnv.orRun cecFrontDoorReducerModule)) cecBuildAigerStepMiterFn.body (descPtr, ()) m
      (fun r m' => r = (ret, ()) ∧ P m') (fun _ _ _ _ => False) := by
    unfold Func.wp cecBuildAigerStepMiterFn cec_build_aiger_step_miter_body
    apply wp_call_of_spec
    refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 17 rfl) hInit ?_
    simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp, evalBits_eq_beq, cast_eq]
    by_cases hcx : cx = 0#64
    · have hb : (cx == 0#64) = true := beq_iff_eq.mpr hcx
      change ((cx == 0#64) = true → _) ∧ ((cx == 0#64) = false → _)
      rw [hb]
      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
      rw [wp_ret]; obtain ⟨hr, hp⟩ := hZero hcx; exact ⟨congrArg (·, ()) hr, hp⟩
    · have hb : (cx == 0#64) = false := beq_false_of_ne hcx
      change ((cx == 0#64) = true → _) ∧ ((cx == 0#64) = false → _)
      rw [hb]
      refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
      obtain ⟨fFill, m2, fL0, okL0, m3, hrFill, hrL0, hL0F, hL0T⟩ := hNz hcx
      apply wp_call_of_spec
      refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 14 rfl) hrFill ?_
      apply wp_call_of_spec
      refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 9 rfl) hrL0 ?_
      rw [wp_jnz]; dsimp only [Arg.val_var]
      cases okL0 with
      | false =>
        refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
        rw [wp_ret]; obtain ⟨hr, hp⟩ := hL0F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
      | true =>
        refine ⟨fun _ => ?_, fun h => (by cases h)⟩
        obtain ⟨fO0, okO0, m4, hrO0, hO0F, hO0T⟩ := hL0T rfl
        apply wp_call_of_spec
        refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 10 rfl) hrO0 ?_
        rw [wp_jnz]; dsimp only [Arg.val_var]
        cases okO0 with
        | false =>
          refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
          rw [wp_ret]; obtain ⟨hr, hp⟩ := hO0F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
        | true =>
          refine ⟨fun _ => ?_, fun h => (by cases h)⟩
          obtain ⟨fA0, okA0, m5, hrA0, hA0F, hA0T⟩ := hO0T rfl
          apply wp_call_of_spec
          refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 11 rfl) hrA0 ?_
          rw [wp_jnz]; dsimp only [Arg.val_var]
          cases okA0 with
          | false =>
            refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
            rw [wp_ret]; obtain ⟨hr, hp⟩ := hA0F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
          | true =>
            refine ⟨fun _ => ?_, fun h => (by cases h)⟩
            obtain ⟨fL1, okL1, m6, hrL1, hL1F, hL1T⟩ := hA0T rfl
            apply wp_call_of_spec
            refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 9 rfl) hrL1 ?_
            rw [wp_jnz]; dsimp only [Arg.val_var]
            cases okL1 with
            | false =>
              refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
              rw [wp_ret]; obtain ⟨hr, hp⟩ := hL1F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
            | true =>
              refine ⟨fun _ => ?_, fun h => (by cases h)⟩
              obtain ⟨fO1, okO1, m7, hrO1, hO1F, hO1T⟩ := hL1T rfl
              apply wp_call_of_spec
              refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 10 rfl) hrO1 ?_
              rw [wp_jnz]; dsimp only [Arg.val_var]
              cases okO1 with
              | false =>
                refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
                rw [wp_ret]; obtain ⟨hr, hp⟩ := hO1F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
              | true =>
                refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                obtain ⟨fA1, okA1, m8, hrA1, hA1F, hA1T⟩ := hO1T rfl
                apply wp_call_of_spec
                refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 11 rfl) hrA1 ?_
                rw [wp_jnz]; dsimp only [Arg.val_var]
                cases okA1 with
                | false =>
                  refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
                  rw [wp_ret]; obtain ⟨hr, hp⟩ := hA1F rfl; exact ⟨congrArg (·, ()) hr, hp⟩
                | true =>
                  refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                  obtain ⟨fPo, fLa, m9, m10, sFin, Rfin, hrPo, hrLa, hm10, hret, hP10⟩ := hA1T rfl
                  apply wp_call_of_spec
                  refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 15 rfl) hrPo ?_
                  apply wp_call_of_spec
                  refine zs_fd_call_orRun hnd (zs_fdReducer_mem_of_getElem? 16 rfl) hrLa ?_
                  rw [wp_let]
                  dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
                  rw [wp_load]; dsimp only [Arg.val_var]
                  have hld : loadVal m10 i64 (cx + 80#64) = some sFin.cec2_len := by
                    unfold fdCtxMem at hm10
                    have hm' : (array64 cx sFin.u64s ⋆
                        (array (t := i32) (cx + 136#64) sFin.u32s ⋆ Rfin)) m10 := by fperm hm10
                    exact loadVal_array64 (i := 10) (by rw [fdCtxState_u64s_len]; decide) hm'
                  refine ⟨sFin.cec2_len, hld, ?_⟩
                  rw [wp_ret]; exact ⟨congrArg (·, ()) hret, hP10⟩
  obtain ⟨f, r, m', hr, hrr, hPm⟩ :=
    zs_fd_reducer_orRun_term hMod hfnB hwp
  exact ⟨f, m', hrr ▸ hr, hPm⟩

private theorem zs_parseAigerSeq_of_stages {bs : List UInt8} {hdr : AigerHdr}
    {p1 p2 p3 p4 : Nat} {lnxt : Array UInt32} {lrst : Array LatchReset}
    {outs : Array UInt32} {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr bs = some (hdr, p1))
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hAnd : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] = some (ands, p4)) :
    parseAigerSeq bs =
      some { I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
             latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands } := by
  simp only [parseAigerSeq, bind, Option.bind, hHdr, hLat, hOut, hAnd]

private theorem zs_fd_postInit_stageProps {ρ : Placement} {packBs a0 a1 rmBs : List UInt8}
    {l0 l1 l2 wCap : BitVec 64} {hdr0 hdr1 : AigerHdr} {pos0 pos1 : Nat} {rm : RMap}
    (hV : ZSValidPlacement zsFdRunCfg ρ) (hsz0 : packBs.length = ρ.size 0)
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hpa0 : parseAigerHdr a0 = some (hdr0, pos0)) (hpa1 : parseAigerHdr a1 = some (hdr1, pos1))
    (hrm : parseRMap rmBs hdr0.I hdr0.L hdr1.L = some rm)
    (hIeq : hdr0.I = hdr1.I) (hOeq : hdr0.O = hdr1.O) (hOle : hdr0.O ≤ fdCecMaxOutNat)
    (hNOle : (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) ≤ fdCecMaxOutNat)
    (hMaxN : hdr0.I + hdr0.L + rm.nFree + 1 + (hdr0.A + hdr1.A) < fdCecMaxNodesNat)
    (hl0 : l0 = fdPackRd64 packBs 8) (hl1 : l1 = fdPackRd64 packBs 16)
    (hl2 : l2 = fdPackRd64 packBs 24) :
    ZSFdStageProps (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm) ρ
      packBs a0 a1 rmBs hdr0 hdr1 rm := by
  have hpr0 := parseAigerHdr_props hpa0
  have hpr1 := parseAigerHdr_props hpa1
  have hRmWf := parseRMap_wf hrm
  have hFrLe : rm.nFree ≤ hdr1.L := by
    have hfold : ∀ (l : List RMapEntry) (acc : Nat),
        l.foldl (fun a e => match e with | .free => a + 1 | _ => a) acc ≤ acc + l.length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons e tl ih =>
        intro acc; cases e <;> simp only [List.foldl_cons, List.length_cons] <;>
          have := ih (acc + 1) <;> have := ih acc <;> omega
    have h := hfold (rm.entries.toList.take rm.entries.size) 0
    unfold RMap.nFree countFreeBefore
    exact Nat.le_trans h (by rw [List.length_take, Array.length_toList, hRmWf.entries_sz]; omega)
  have hMapLe : fdNMapped rm ≤ hdr1.L := by
    unfold fdNMapped; rw [hRmWf.entries_sz]; exact Nat.sub_le _ _
  have hPiCLe : rm.piConsts.length ≤ hdr0.I := by
    have hnd : (rm.piConsts.map Prod.fst).Nodup := hRmWf.pi_sorted.imp fun h => Nat.ne_of_lt h
    have hsub : ∀ v ∈ rm.piConsts.map Prod.fst, v ∈ List.range hdr0.I := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
      exact List.mem_range.mpr (hRmWf.pi_bd p hp)
    have hle := List.Nodup.length_le_of_subset hnd hsub
    simpa only [List.length_map, List.length_range] using hle
  unfold aigerMaxM fdCecMaxOutNat fdCecMaxNodesNat at *
  have hMod32 : ∀ n : Nat, n < 2 ^ 32 → (BitVec.ofNat 32 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨hV, hsz0, hp, hpr0, hpr1, hrm, hIeq, hOeq, hOle, hNOle, hMaxN,
    rfl, hl0, by rw [hl0]; rfl, hl1, by rw [hl0, hl1]; rfl, hl2, rfl,
    hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega),
    hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega),
    hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega),
    hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega), hMod32 _ (by omega), ?_⟩
  dsimp only [zsFdPostInitState]
  rw [hMod32 _ (by omega), hMod32 _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem zs_fd_postInit_split_slices {ρ : Placement} {packBs a0 a1 rmBs : List UInt8}
    {l0 l1 l2 wCap : BitVec 64} {hdr0 hdr1 : AigerHdr} {pos0 pos1 usable : Nat} {rm : RMap}
    {m : Mem 64}
    (hUsFit : usable ≤ 2 ^ 64)
    (hP : ZSFdStageProps (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)
      ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hNeed : align8Nat (20 + 8 * (hdr0.A + hdr1.A) +
        8 * (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm)) +
      align8Nat (4 * hdr0.I) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.L) +
      align8Nat (4 * hdr0.O) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.O) ≤ usable)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
      bytes (ρ.base 2) (List.replicate usable 0) ⋆
      fdCtxMem (ρ.base 3) (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m) :
    ∃ (c : List UInt8) (pi r1 l0s o0s l1s o1s : List (BitVec 32)),
      c.length = (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm).cec2_len.toNat ∧
      pi.length = hdr0.I ∧ r1.length = hdr1.L ∧ l0s.length = hdr0.L ∧ o0s.length = hdr0.O ∧
      l1s.length = hdr1.L ∧ o1s.length = hdr1.O ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        zsFdWorkSlices (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)
          usable c pi r1 l0s o0s l1s o1s ⋆
        fdCtxMem (ρ.base 3) (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m := by
  let s := zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
  have hO1Eq : s.O1 = s.O0 := BitVec.eq_of_toNat_eq (by rw [hP.hO1, hP.hO0, hP.hOeq])
  have hNeed' : align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat) ≤ usable := by
    rw [hP.hCecLen, hP.hNGM, hP.hNOM, hP.hI0, hP.hL1, hP.hL0, hP.hO0]; exact hNeed
  have hPi : s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat) := by
    rw [hP.hCecLen, hP.hNGM, hP.hNOM]; rfl
  have hR1 : s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)) := by
    rw [hP.hI0]; rfl
  have hL0p : s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)) := by
    rw [hP.hL1]; rfl
  have hO0p : s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)) := by
    rw [hP.hL0]; rfl
  have hL1p : s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)) := by
    rw [hP.hO0]; rfl
  have hO1p : s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)) := by
    rw [hP.hL1]; rfl
  obtain ⟨c, pi, r1, l0s, o0s, l1s, o1s, hc, hpi, hr1, hl0, ho0, hl1, ho1, hms⟩ :=
    zs_fd_work_split_slices (s := s) (usable := usable) (workBs := List.replicate usable 0)
      hO1Eq List.length_replicate hUsFit hPi hR1 hL0p hO0p hL1p hO1p hNeed'
      (by change (bytes s.work_ptr _ ⋆ _) m; fperm hm)
  rw [hP.hI0] at hpi; rw [hP.hL1] at hr1 hl1; rw [hP.hL0] at hl0; rw [hP.hO0] at ho0
  rw [hP.hO1] at ho1
  exact ⟨c, pi, r1, l0s, o0s, l1s, o1s, hc, hpi, hr1, hl0, ho0, hl1, ho1, by fperm hms⟩

private theorem zs_fd_postInit_join_slices {sF : FdCtxState} {ρ : Placement}
    {packBs a0 a1 rmBs c4 : List UInt8} {l0 l1 l2 wCap : BitVec 64}
    {hdr0 hdr1 : AigerHdr} {usable : Nat} {rm : RMap} {l0s o0s l1s o1s : List (BitVec 32)}
    {mL : Mem 64}
    (hUsFit : usable ≤ 2 ^ 64)
    (hP : ZSFdStageProps sF ρ packBs a0 a1 rmBs hdr0 hdr1 rm)
    (hNeed : align8Nat (20 + 8 * (hdr0.A + hdr1.A) +
        8 * (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm)) +
      align8Nat (4 * hdr0.I) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.L) +
      align8Nat (4 * hdr0.O) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.O) ≤ usable)
    (hc4 : c4.length = sF.cec2_len.toNat)
    (hl0 : l0s.length = hdr0.L) (ho0 : o0s.length = hdr0.O)
    (hl1 : l1s.length = hdr1.L) (ho1 : o1s.length = hdr1.O)
    (hPi : sF.pi_val = sF.work_ptr + BitVec.ofNat 64 (align8Nat sF.cec2_len.toNat))
    (hR1 : sF.remap1_latch = sF.pi_val + BitVec.ofNat 64 (align8Nat (4 * sF.I0.toNat)))
    (hL0p : sF.lnxt0 = sF.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * sF.L1.toNat)))
    (hO0p : sF.out0 = sF.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * sF.L0.toNat)))
    (hL1p : sF.lnxt1 = sF.out0 + BitVec.ofNat 64 (align8Nat (4 * sF.O0.toNat)))
    (hO1p : sF.out1 = sF.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * sF.L1.toNat)))
    (hmL : (bytes (ρ.base 0) packBs ⋆
      cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
      zsFdWorkSlices sF usable c4 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) l0s o0s l1s o1s ⋆
      fdCtxMem (ρ.base 3) sF) mL) :
    ∃ wb : List UInt8, wb.length = usable ∧
      (bytes (ρ.base 2) wb ⋆
        (bytes (ρ.base 0) packBs ⋆
          cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
          fdCtxMem (ρ.base 3) sF)) mL := by
  have hRmWf := parseRMap_wf hP.hrm
  have hO1Eq : sF.O1 = sF.O0 := BitVec.eq_of_toNat_eq (by rw [hP.hO1, hP.hO0, hP.hOeq])
  have hNeed' : align8Nat sF.cec2_len.toNat + align8Nat (4 * sF.I0.toNat) +
      align8Nat (4 * sF.L1.toNat) + align8Nat (4 * sF.L0.toNat) + align8Nat (4 * sF.O0.toNat) +
      align8Nat (4 * sF.L1.toNat) + align8Nat (4 * sF.O0.toNat) ≤ usable := by
    rw [hP.hCecLen, hP.hNGM, hP.hNOM, hP.hI0, hP.hL1, hP.hL0, hP.hO0]; exact hNeed
  have hpiL : (fdPiValList rm hdr0.I).length = sF.I0.toNat := by simp [fdPiValList, hP.hI0]
  have hr1L : (fdRemap1LatchList hdr0.I hdr0.L rm).length = sF.L1.toNat := by
    simp [fdRemap1LatchList, hRmWf.entries_sz, hP.hL1]
  obtain ⟨wb, hwbl, hmwb⟩ := zs_fd_work_join_slices hO1Eq hUsFit hc4
    hpiL hr1L (by rw [hl0, hP.hL0]) (by rw [ho0, hP.hO0]) (by rw [hl1, hP.hL1])
    (by rw [ho1, hP.hO1]) hPi hR1 hL0p hO0p hL1p hO1p hNeed' (by fperm hmL)
  rw [hP.hwp] at hmwb
  exact ⟨wb, hwbl, by fperm hmwb⟩

public theorem zs_fd_build_miter_reloc (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {r0₁ r1₁ r2₁ r0₂ r1₂ r2₂ : BitVec 64}
    {packBs a0 a1 rmBs : List UInt8} {hintsLen workCap : Nat} {m₁ m₂ : Mem 64}
    (h264 : 264 ≤ workCap)
    (hV3₁ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0₁ r1₁ r2₁ packBs.length hintsLen workCap))
    (hV3₂ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0₂ r1₂ r2₂ packBs.length hintsLen workCap))
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hm₁ :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ₁ := zsFdPlacement r0₁ r2₁ packBs.length usable
      let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ₁.base 0) packBs ⋆ cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
        bytes (ρ₁.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ₁.base 3) zsFdZeroCtxState) m₁)
    (hm₂ :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ₂ := zsFdPlacement r0₂ r2₂ packBs.length usable
      let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ₂.base 0) packBs ⋆ cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
        bytes (ρ₂.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ₂.base 3) zsFdZeroCtxState) m₂) :
    let usable := ((workCap - 64) / 8) * 8 - 200
    ∃ (f₁ f₂ : Nat) (cec2Len : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn cecFrontDoorReducerModule f₁ cecBuildAigerStepMiterFn (r2₁, ()) m₁ =
        .ok (cec2Len, ()) m₁' ∧
      interpFn cecFrontDoorReducerModule f₂ cecBuildAigerStepMiterFn (r2₂, ()) m₂ =
        .ok (cec2Len, ()) m₂' ∧
      (cec2Len ≠ 0#64 →
        ∃ (workBs : List UInt8) (R₁ R₂ : Mem 64 → Prop),
          workBs.length = usable ∧ cec2Len.toNat ≤ usable ∧
          (bytes (r2₁ + 64#64) workBs ⋆ R₁) m₁' ∧
          (bytes (r2₂ + 64#64) workBs ⋆ R₂) m₂') := by
  intro usable
  let ρ₁ := zsFdPlacement r0₁ r2₁ packBs.length usable
  let ρ₂ := zsFdPlacement r0₂ r2₂ packBs.length usable
  let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
  let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
  obtain ⟨fi1, fi2, ret1, ret2, mi1, mi2, hri1, hri2, hinit⟩ :=
    zs_fd_init_ctx_reloc hMod h264 hV3₁ hV3₂ hp hm₁ hm₂
  rcases hinit with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ρm, mim, hdr0, hdr1, pos0, pos1, rm,
      hG1, hG2, hmr1m, hmrm2, hpa0, hpa1, hrm, hIeq, hOeq, hOle, hNOle, hMaxN, hNeed,
      hmi1, hmim, hmi2⟩
  · obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
      (fun _ => ⟨rfl, trivial⟩) (fun h => absurd rfl h)
    obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
      (fun _ => ⟨rfl, trivial⟩) (fun h => absurd rfl h)
    exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
  · have hszm0 : packBs.length = ρm.size 0 := by rw [← hG1.sameSize 0 (by decide)]; rfl
    have hszm2 : usable = ρm.size 2 := by rw [← hG1.sameSize 2 (by decide)]; rfl
    have hUsFit : usable ≤ 2 ^ 64 := by
      have := hG1.valid₁.fits 2 (by decide); change (ρ₁.base 2).toNat + usable < 2 ^ 64 at this
      omega
    let s0₁ := zsFdPostInitState ρ₁ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
    let s0m := zsFdPostInitState ρm l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
    let s0₂ := zsFdPostInitState ρ₂ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
    have hP0₁ := zs_fd_postInit_stageProps (wCap := wCap) hG1.valid₁ rfl hp hpa0 hpa1 hrm hIeq hOeq
      hOle hNOle hMaxN rfl rfl rfl
    have hP0m := zs_fd_postInit_stageProps (wCap := wCap) hG1.valid₂ hszm0 hp hpa0 hpa1 hrm hIeq
      hOeq hOle hNOle hMaxN rfl rfl rfl
    have hP0₂ := zs_fd_postInit_stageProps (wCap := wCap) hG2.valid₂ rfl hp hpa0 hpa1 hrm hIeq hOeq
      hOle hNOle hMaxN rfl rfl rfl
    obtain ⟨c0₁, pi₁, r1₁, l0s₁, o0s₁, l1s₁, o1s₁, hc0₁, hpi₁, hr1₁, hl0₁, ho0₁, hl1₁, ho1₁,
      hws0₁⟩ := zs_fd_postInit_split_slices hUsFit hP0₁ hNeed hmi1
    obtain ⟨c0m, pim, r1m, l0sm, o0sm, l1sm, o1sm, hc0m, hpim, hr1m, hl0m, ho0m, hl1m, ho1m,
      hws0m⟩ := zs_fd_postInit_split_slices hUsFit hP0m hNeed hmim
    obtain ⟨c0₂, pi₂, r1₂, l0s₂, o0s₂, l1s₂, o1s₂, hc0₂, hpi₂, hr1₂, hl0₂, ho0₂, hl1₂, ho1₂,
      hws0₂⟩ := zs_fd_postInit_split_slices hUsFit hP0₂ hNeed hmi2
    have harg1 : ∀ (ρa ρb : Placement),
        ZSTupValRel zsFdRunCfg ρa ρb [zsFdCtxPtr] [i64] (ρa.base 3, ()) (ρb.base 3, ()) :=
      fun _ _ => ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, ⟨0, rfl⟩, Nat.zero_le _,
        by simp, by simp⟩, trivial⟩
    have harg2 : ∀ (ρa ρb : Placement) (v : BitVec 32),
        ZSTupValRel zsFdRunCfg ρa ρb [zsFdCtxPtr, zsFdScal] [i64, i32]
          (ρa.base 3, v, ()) (ρb.base 3, v, ()) :=
      fun _ _ _ => ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, ⟨0, rfl⟩, Nat.zero_le _,
        by simp, by simp⟩, ⟨rfl, trivial⟩, trivial⟩
    have hpos0_lt : pos0 < 2 ^ 64 := by
      have h1 := (parseAigerHdr_bounds hpa0).2
      have h2 := hP0₁.packBounds.1; have := s0₁.aig0_len.isLt; omega
    have hpos1_lt : pos1 < 2 ^ 64 := by
      have h1 := (parseAigerHdr_bounds hpa1).2
      have h2 := hP0₁.packBounds.2.1; have := s0₁.aig1_len.isLt; omega
    have hpos0_bv : (BitVec.ofNat 64 pos0).toNat = pos0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos0_lt]
    have hpos1_bv : (BitVec.ofNat 64 pos1).toNat = pos1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos1_lt]
    have hcx1_nz : ρ₁.base 3 ≠ 0#64 := hG1.valid₁.nonnull 3 (by decide)
    have hcx2_nz : ρ₂.base 3 ≠ 0#64 := hG2.valid₂.nonnull 3 (by decide)
    -- Stage 1: `fd_fill_tables`
    obtain ⟨ff1, mf1, hrf1, hmf1⟩ := zs_fd_fill_tables_call hMod hP0₁ hpi₁ hr1₁ hws0₁
    obtain ⟨ffm, mfm, hrfm, hmfm⟩ := zs_fd_fill_tables_call hMod hP0m hpim hr1m hws0m
    obtain ⟨ff2, mf2, hrf2, hmf2⟩ := zs_fd_fill_tables_call hMod hP0₂ hpi₂ hr1₂ hws0₂
    obtain ⟨hmrF1, hmrF2⟩ := zs_fd_run_step_void_of (fn := zsFnFdFillTables)
      (sig := ⟨[zsFdCtxPtr], []⟩) (List.mem_of_getElem? (i := 13) rfl) List.mem_cons_self
      hG1 hG2 (harg1 _ _) (harg1 _ _) hmr1m hmrm2 hrf1 hrfm hrf2
    -- Stage 2: `fd_parse_latches(0)`
    obtain ⟨fl01, okL0_1, sL0₁, ln0_1, ln1_1, mL0₁, hrL0_1, hln0_1, hln1_1, hokL0_1, hmL0₁⟩ :=
      zs_fd_parse_latches_call hMod 0#32 hP0₁ hl0₁ hl1₁ hmf1
    obtain ⟨fl0m, okL0_m, sL0m, ln0_m, ln1_m, mL0m, hrL0_m, hln0_m, hln1_m, hokL0_m, hmL0m⟩ :=
      zs_fd_parse_latches_call hMod 0#32 hP0m hl0m hl1m hmfm
    obtain ⟨fl02, okL0_2, sL0₂, ln0_2, ln1_2, mL0₂, hrL0_2, hln0_2, hln1_2, hokL0_2, hmL0₂⟩ :=
      zs_fd_parse_latches_call hMod 0#32 hP0₂ hl0₂ hl1₂ hmf2
    obtain ⟨heL01, heL02, hmrL01, hmrL02⟩ := zs_fd_run_step_bool_of (fn := zsFnFdParseLatches)
      (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 9) rfl)
      List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 0#32) (harg2 _ _ 0#32) hmrF1 hmrF2
      hrL0_1 hrL0_m hrL0_2
    rcases (⟨(Prod.mk.inj heL01).1, (Prod.mk.inj heL01).1.trans (Prod.mk.inj heL02).1⟩ :
      okL0_1 = okL0_m ∧ okL0_1 = okL0_2) with ⟨rfl, rfl⟩
    cases okL0_1 with
    | false =>
      obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
        (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, false, mL0₁, hrf1, hrL0_1,
          fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩)
      obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
        (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, false, mL0₂, hrf2, hrL0_2,
          fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩)
      exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
    | true =>
      obtain ⟨pL0₁, arrL0, rstL0, hLat0, rfl, hln0Eq1, rfl⟩ := hokL0_1 rfl
      obtain ⟨pL0m, arrL0m, rstL0m, hLat0m, rfl, hln0Eqm, rfl⟩ := hokL0_m rfl
      obtain ⟨pL0₂, arrL02, rstL02, hLat02, rfl, hln0Eq2, rfl⟩ := hokL0_2 rfl
      dsimp only [s0₁, s0m, s0₂, zsFdPostInitState] at hLat0 hLat0m hLat02
      rw [hpos0_bv] at hLat0 hLat0m hLat02
      rw [hLat0] at hLat0m hLat02
      obtain ⟨rfl, hLat0m'⟩ := Prod.mk.inj (Option.some.inj hLat0m)
      obtain ⟨rfl, hpL0m⟩ := Prod.mk.inj hLat0m'
      obtain ⟨rfl, hLat02'⟩ := Prod.mk.inj (Option.some.inj hLat02)
      obtain ⟨rfl, hpL02⟩ := Prod.mk.inj hLat02'
      have hPL0₁ := hP0₁.with_pos0 pL0₁; have hPL0m := hP0m.with_pos0 pL0m
      have hPL0₂ := hP0₂.with_pos0 pL0₂
      -- Stage 3: `fd_parse_outs(0)`
      obtain ⟨fo01, okO0_1, sO0₁, o0_1, o1_1, mO0₁, hrO0_1, ho0_1, ho1_1, hokO0_1, hmO0₁⟩ :=
        zs_fd_parse_outs_call hMod 0#32 hPL0₁ ho0₁ ho1₁ hmL0₁
      obtain ⟨fo0m, okO0_m, sO0m, o0_m, o1_m, mO0m, hrO0_m, ho0_m, ho1_m, hokO0_m, hmO0m⟩ :=
        zs_fd_parse_outs_call hMod 0#32 hPL0m ho0m ho1m hmL0m
      obtain ⟨fo02, okO0_2, sO0₂, o0_2, o1_2, mO0₂, hrO0_2, ho0_2, ho1_2, hokO0_2, hmO0₂⟩ :=
        zs_fd_parse_outs_call hMod 0#32 hPL0₂ ho0₂ ho1₂ hmL0₂
      obtain ⟨heO01, heO02, hmrO01, hmrO02⟩ := zs_fd_run_step_bool_of (fn := zsFnFdParseOuts)
        (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 10) rfl)
        List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 0#32) (harg2 _ _ 0#32) hmrL01 hmrL02
        hrO0_1 hrO0_m hrO0_2
      rcases (⟨(Prod.mk.inj heO01).1, (Prod.mk.inj heO01).1.trans (Prod.mk.inj heO02).1⟩ :
        okO0_1 = okO0_m ∧ okO0_1 = okO0_2) with ⟨rfl, rfl⟩
      cases okO0_1 with
      | false =>
        obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
          (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1,
            (fun h => by cases h), fun _ => ⟨fo01, false, mO0₁, hrO0_1,
              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩)
        obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
          (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2,
            (fun h => by cases h), fun _ => ⟨fo02, false, mO0₂, hrO0_2,
              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩)
        exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
      | true =>
        obtain ⟨pO0₁, arrO0, hOut0, rfl, ho0Eq1, rfl⟩ := hokO0_1 rfl
        obtain ⟨pO0m, arrO0m, hOut0m, rfl, ho0Eqm, rfl⟩ := hokO0_m rfl
        obtain ⟨pO0₂, arrO02, hOut02, rfl, ho0Eq2, rfl⟩ := hokO0_2 rfl
        dsimp only at hOut0 hOut0m hOut02
        rw [← hpL0m] at hOut0m; rw [← hpL02] at hOut02
        rw [hOut0] at hOut0m hOut02
        obtain ⟨rfl, hpO0m⟩ := Prod.mk.inj (Option.some.inj hOut0m)
        obtain ⟨rfl, hpO02⟩ := Prod.mk.inj (Option.some.inj hOut02)
        have hPO0₁ := hPL0₁.with_pos0 pO0₁; have hPO0m := hPL0m.with_pos0 pO0m
        have hPO0₂ := hPL0₂.with_pos0 pO0₂
        -- Stage 4: `fd_emit_ands(0)`
        obtain ⟨fa01, okA0_1, sA0₁, c1₁, mA0₁, hrA0_1, hc1₁, hokA0_1, hmA0₁⟩ :=
          zs_fd_emit_ands_gold_call hMod hPO0₁ hc0₁ hmO0₁
        obtain ⟨fa0m, okA0_m, sA0m, c1m, mA0m, hrA0_m, hc1m, hokA0_m, hmA0m⟩ :=
          zs_fd_emit_ands_gold_call hMod hPO0m hc0m hmO0m
        obtain ⟨fa02, okA0_2, sA0₂, c1₂, mA0₂, hrA0_2, hc1₂, hokA0_2, hmA0₂⟩ :=
          zs_fd_emit_ands_gold_call hMod hPO0₂ hc0₂ hmO0₂
        obtain ⟨heA01, heA02, hmrA01, hmrA02⟩ := zs_fd_run_step_bool_of (fn := zsFnFdEmitAnds)
          (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 11) rfl)
          List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 0#32) (harg2 _ _ 0#32) hmrO01 hmrO02
          hrA0_1 hrA0_m hrA0_2
        rcases (⟨(Prod.mk.inj heA01).1, (Prod.mk.inj heA01).1.trans (Prod.mk.inj heA02).1⟩ :
          okA0_1 = okA0_m ∧ okA0_1 = okA0_2) with ⟨rfl, rfl⟩
        cases okA0_1 with
        | false =>
          obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
            (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1,
              (fun h => by cases h), fun _ => ⟨fo01, true, mO0₁, hrO0_1, (fun h => by cases h),
                fun _ => ⟨fa01, false, mA0₁, hrA0_1, fun _ => ⟨rfl, trivial⟩,
                  fun h => by cases h⟩⟩⟩)
          obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
            (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2,
              (fun h => by cases h), fun _ => ⟨fo02, true, mO0₂, hrO0_2, (fun h => by cases h),
                fun _ => ⟨fa02, false, mA0₂, hrA0_2, fun _ => ⟨rfl, trivial⟩,
                  fun h => by cases h⟩⟩⟩)
          exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
        | true =>
          obtain ⟨pA0₁, arrA0, hAnd0, rfl, hAnd0T1⟩ := hokA0_1 rfl
          obtain ⟨pA0m, arrA0m, hAnd0m, rfl, hAnd0Tm⟩ := hokA0_m rfl
          obtain ⟨pA0₂, arrA02, hAnd02, rfl, hAnd0T2⟩ := hokA0_2 rfl
          dsimp only at hAnd0 hAnd0m hAnd02
          rw [← hpO0m] at hAnd0m; rw [← hpO02] at hAnd02
          rw [hAnd0] at hAnd0m hAnd02
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hAnd0m)
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hAnd02)
          let g0 : AigerSeq :=
            { I := hdr0.I, L := hdr0.L, O := hdr0.O, A := hdr0.A,
              latchNext := arrL0, latchReset := rstL0, outs := arrO0, ands := arrA0 }
          have hG0Wf : g0.Wf := parseAigerSeq_wf (zs_parseAigerSeq_of_stages hpa0 hLat0 hOut0 hAnd0)
          have hPA0₁ := hPO0₁.with_pos0 pA0₁; have hPA0m := hPO0m.with_pos0 pA0m
          have hPA0₂ := hPO0₂.with_pos0 pA0₂
          -- Stage 5: `fd_parse_latches(1)`
          obtain ⟨fl11, okL1_1, sL1₁, ln0_1', ln1_1', mL1₁, hrL1_1, _, hln1_1', hokL1_1, hmL1₁⟩ :=
            zs_fd_parse_latches_call hMod 1#32 hPA0₁ hln0_1 hln1_1 hmA0₁
          obtain ⟨fl1m, okL1_m, sL1m, ln0_m', ln1_m', mL1m, hrL1_m, _, hln1_m', hokL1_m, hmL1m⟩ :=
            zs_fd_parse_latches_call hMod 1#32 hPA0m hln0_m hln1_m hmA0m
          obtain ⟨fl12, okL1_2, sL1₂, ln0_2', ln1_2', mL1₂, hrL1_2, _, hln1_2', hokL1_2, hmL1₂⟩ :=
            zs_fd_parse_latches_call hMod 1#32 hPA0₂ hln0_2 hln1_2 hmA0₂
          obtain ⟨heL11, heL12, hmrL11, hmrL12⟩ := zs_fd_run_step_bool_of (fn := zsFnFdParseLatches)
            (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 9) rfl)
            List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 1#32) (harg2 _ _ 1#32) hmrA01 hmrA02
            hrL1_1 hrL1_m hrL1_2
          rcases (⟨(Prod.mk.inj heL11).1, (Prod.mk.inj heL11).1.trans (Prod.mk.inj heL12).1⟩ :
            okL1_1 = okL1_m ∧ okL1_1 = okL1_2) with ⟨rfl, rfl⟩
          cases okL1_1 with
          | false =>
            obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
              (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1,
                (fun h => by cases h), fun _ => ⟨fo01, true, mO0₁, hrO0_1, (fun h => by cases h),
                  fun _ => ⟨fa01, true, mA0₁, hrA0_1, (fun h => by cases h), fun _ =>
                    ⟨fl11, false, mL1₁, hrL1_1, fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩⟩⟩)
            obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
              (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2,
                (fun h => by cases h), fun _ => ⟨fo02, true, mO0₂, hrO0_2, (fun h => by cases h),
                  fun _ => ⟨fa02, true, mA0₂, hrA0_2, (fun h => by cases h), fun _ =>
                    ⟨fl12, false, mL1₂, hrL1_2, fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩⟩⟩)
            exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
          | true =>
            obtain ⟨pL1₁, arrL1, rstL1, hLat1, rfl, hln1Eq1, rfl⟩ := hokL1_1 rfl
            obtain ⟨pL1m, arrL1m, rstL1m, hLat1m, rfl, hln1Eqm, rfl⟩ := hokL1_m rfl
            obtain ⟨pL1₂, arrL12, rstL12, hLat12, rfl, hln1Eq2, rfl⟩ := hokL1_2 rfl
            dsimp only [s0₁, s0m, s0₂, zsFdPostInitState] at hLat1 hLat1m hLat12
            rw [hpos1_bv] at hLat1 hLat1m hLat12
            rw [hLat1] at hLat1m hLat12
            obtain ⟨rfl, hLat1m'⟩ := Prod.mk.inj (Option.some.inj hLat1m)
            obtain ⟨rfl, hpL1m⟩ := Prod.mk.inj hLat1m'
            obtain ⟨rfl, hLat12'⟩ := Prod.mk.inj (Option.some.inj hLat12)
            obtain ⟨rfl, hpL12⟩ := Prod.mk.inj hLat12'
            have hPL1₁ := hPA0₁.with_pos1 pL1₁; have hPL1m := hPA0m.with_pos1 pL1m
            have hPL1₂ := hPA0₂.with_pos1 pL1₂
            -- Stage 6: `fd_parse_outs(1)`
            obtain ⟨fo11, okO1_1, sO1₁, o0_1', o1_1', mO1₁, hrO1_1, _, ho1_1', hokO1_1, hmO1₁⟩ :=
              zs_fd_parse_outs_call hMod 1#32 hPL1₁ ho0_1 ho1_1 hmL1₁
            obtain ⟨fo1m, okO1_m, sO1m, o0_m', o1_m', mO1m, hrO1_m, _, ho1_m', hokO1_m, hmO1m⟩ :=
              zs_fd_parse_outs_call hMod 1#32 hPL1m ho0_m ho1_m hmL1m
            obtain ⟨fo12, okO1_2, sO1₂, o0_2', o1_2', mO1₂, hrO1_2, _, ho1_2', hokO1_2, hmO1₂⟩ :=
              zs_fd_parse_outs_call hMod 1#32 hPL1₂ ho0_2 ho1_2 hmL1₂
            obtain ⟨heO11, heO12, hmrO11, hmrO12⟩ := zs_fd_run_step_bool_of (fn := zsFnFdParseOuts)
              (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 10) rfl)
              List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 1#32) (harg2 _ _ 1#32) hmrL11 hmrL12
              hrO1_1 hrO1_m hrO1_2
            rcases (⟨(Prod.mk.inj heO11).1, (Prod.mk.inj heO11).1.trans (Prod.mk.inj heO12).1⟩ :
              okO1_1 = okO1_m ∧ okO1_1 = okO1_2) with ⟨rfl, rfl⟩
            cases okO1_1 with
            | false =>
              obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
                (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1,
                  (fun h => by cases h), fun _ => ⟨fo01, true, mO0₁, hrO0_1, (fun h => by cases h),
                    fun _ => ⟨fa01, true, mA0₁, hrA0_1, (fun h => by cases h), fun _ =>
                      ⟨fl11, true, mL1₁, hrL1_1, (fun h => by cases h), fun _ =>
                        ⟨fo11, false, mO1₁, hrO1_1, fun _ => ⟨rfl, trivial⟩,
                          fun h => by cases h⟩⟩⟩⟩⟩)
              obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
                (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2,
                  (fun h => by cases h), fun _ => ⟨fo02, true, mO0₂, hrO0_2, (fun h => by cases h),
                    fun _ => ⟨fa02, true, mA0₂, hrA0_2, (fun h => by cases h), fun _ =>
                      ⟨fl12, true, mL1₂, hrL1_2, (fun h => by cases h), fun _ =>
                        ⟨fo12, false, mO1₂, hrO1_2, fun _ => ⟨rfl, trivial⟩,
                          fun h => by cases h⟩⟩⟩⟩⟩)
              exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
            | true =>
              obtain ⟨pO1₁, arrO1, hOut1, rfl, ho1Eq1, rfl⟩ := hokO1_1 rfl
              obtain ⟨pO1m, arrO1m, hOut1m, rfl, ho1Eqm, rfl⟩ := hokO1_m rfl
              obtain ⟨pO1₂, arrO12, hOut12, rfl, ho1Eq2, rfl⟩ := hokO1_2 rfl
              dsimp only at hOut1 hOut1m hOut12
              rw [← hpL1m] at hOut1m; rw [← hpL12] at hOut12
              rw [hOut1] at hOut1m hOut12
              obtain ⟨rfl, hpO1m⟩ := Prod.mk.inj (Option.some.inj hOut1m)
              obtain ⟨rfl, hpO12⟩ := Prod.mk.inj (Option.some.inj hOut12)
              have hPO1₁ := hPL1₁.with_pos1 pO1₁; have hPO1m := hPL1m.with_pos1 pO1m
              have hPO1₂ := hPL1₂.with_pos1 pO1₂
              -- Stage 7: `fd_emit_ands(1)`
              obtain ⟨fa11, okA1_1, sA1₁, c2₁, mA1₁, hrA1_1, hc2₁, hokA1_1, hmA1₁⟩ :=
                zs_fd_emit_ands_impl_call hMod hPO1₁ (hc1₁.trans hc0₁) hmO1₁
              obtain ⟨fa1m, okA1_m, sA1m, c2m, mA1m, hrA1_m, hc2m, hokA1_m, hmA1m⟩ :=
                zs_fd_emit_ands_impl_call hMod hPO1m (hc1m.trans hc0m) hmO1m
              obtain ⟨fa12, okA1_2, sA1₂, c2₂, mA1₂, hrA1_2, hc2₂, hokA1_2, hmA1₂⟩ :=
                zs_fd_emit_ands_impl_call hMod hPO1₂ (hc1₂.trans hc0₂) hmO1₂
              obtain ⟨heA11, heA12, hmrA11, hmrA12⟩ := zs_fd_run_step_bool_of (fn := zsFnFdEmitAnds)
                (sig := ⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩) (List.mem_of_getElem? (i := 11) rfl)
                List.mem_cons_self rfl rfl hG1 hG2 (harg2 _ _ 1#32) (harg2 _ _ 1#32) hmrO11 hmrO12
                hrA1_1 hrA1_m hrA1_2
              rcases (⟨(Prod.mk.inj heA11).1, (Prod.mk.inj heA11).1.trans (Prod.mk.inj heA12).1⟩ :
                okA1_1 = okA1_m ∧ okA1_1 = okA1_2) with ⟨rfl, rfl⟩
              cases okA1_1 with
              | false =>
                obtain ⟨fb1, mb1, hrb1, _⟩ :=
                  zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri1
                  (fun h => absurd h hcx1_nz) (fun _ => ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1,
                    (fun h => by cases h), fun _ => ⟨fo01, true, mO0₁, hrO0_1,
                      (fun h => by cases h), fun _ => ⟨fa01, true, mA0₁, hrA0_1,
                        (fun h => by cases h), fun _ => ⟨fl11, true, mL1₁, hrL1_1,
                          (fun h => by cases h), fun _ => ⟨fo11, true, mO1₁, hrO1_1,
                            (fun h => by cases h), fun _ => ⟨fa11, false, mA1₁, hrA1_1,
                              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩⟩⟩⟩⟩)
                obtain ⟨fb2, mb2, hrb2, _⟩ :=
                  zs_fd_build_miter_of_runs hMod (P := fun _ => True) hri2
                  (fun h => absurd h hcx2_nz) (fun _ => ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2,
                    (fun h => by cases h), fun _ => ⟨fo02, true, mO0₂, hrO0_2,
                      (fun h => by cases h), fun _ => ⟨fa02, true, mA0₂, hrA0_2,
                        (fun h => by cases h), fun _ => ⟨fl12, true, mL1₂, hrL1_2,
                          (fun h => by cases h), fun _ => ⟨fo12, true, mO1₂, hrO1_2,
                            (fun h => by cases h), fun _ => ⟨fa12, false, mA1₂, hrA1_2,
                              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩⟩⟩⟩⟩⟩)
                exact ⟨fb1, fb2, 0#64, mb1, mb2, hrb1, hrb2, fun h => absurd rfl h⟩
              | true =>
                obtain ⟨pA1₁, arrA1, hAnd1, rfl, hAnd1P1, hAnd1T1⟩ := hokA1_1 rfl
                obtain ⟨pA1m, arrA1m, hAnd1m, rfl, hAnd1Pm, hAnd1Tm⟩ := hokA1_m rfl
                obtain ⟨pA1₂, arrA12, hAnd12, rfl, hAnd1P2, hAnd1T2⟩ := hokA1_2 rfl
                dsimp only at hAnd1 hAnd1m hAnd12
                rw [← hpO1m] at hAnd1m; rw [← hpO12] at hAnd12
                rw [hAnd1] at hAnd1m hAnd12
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hAnd1m)
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hAnd12)
                let g1 : AigerSeq :=
                  { I := hdr1.I, L := hdr1.L, O := hdr1.O, A := hdr1.A,
                    latchNext := arrL1, latchReset := rstL1, outs := arrO1, ands := arrA1 }
                have hG1Wf : g1.Wf :=
                  parseAigerSeq_wf (zs_parseAigerSeq_of_stages hpa1 hLat1 hOut1 hAnd1)
                have hPA1₁ := hPO1₁.with_pos1 pA1₁; have hPA1m := hPO1m.with_pos1 pA1m
                have hPA1₂ := hPO1₂.with_pos1 pA1₂
                -- Stage 8: `fd_emit_po_pairs`
                obtain ⟨fpo1, c3₁, mPo₁, hrPo1, hc3₁, hPoH1, hPoG1, hPoO1, hmPo₁⟩ :=
                  zs_fd_emit_po_call hMod hPA1₁ (hc2₁.trans (hc1₁.trans hc0₁)) ho0_1 ho1_1'
                    ho0Eq1 ho1Eq1 hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hmA1₁
                obtain ⟨fpom, c3m, mPom, hrPom, hc3m, hPoHm, hPoGm, hPoOm, hmPom⟩ :=
                  zs_fd_emit_po_call hMod hPA1m (hc2m.trans (hc1m.trans hc0m)) ho0_m ho1_m'
                    ho0Eqm ho1Eqm hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hmA1m
                obtain ⟨fpo2, c3₂, mPo₂, hrPo2, hc3₂, hPoH2, hPoG2, hPoO2, hmPo₂⟩ :=
                  zs_fd_emit_po_call hMod hPA1₂ (hc2₂.trans (hc1₂.trans hc0₂)) ho0_2 ho1_2'
                    ho0Eq2 ho1Eq2 hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hmA1₂
                obtain ⟨hmrPo1, hmrPo2⟩ := zs_fd_run_step_void_of (fn := zsFnFdEmitPo)
                  (sig := ⟨[zsFdCtxPtr], []⟩) (List.mem_of_getElem? (i := 14) rfl)
                  List.mem_cons_self hG1 hG2 (harg1 _ _) (harg1 _ _) hmrA11 hmrA12
                  hrPo1 hrPom hrPo2
                have hRmWf := parseRMap_wf hrm
                obtain ⟨p, hProb⟩ := zs_fd_buildStepMiterProb_of g0 g1 rm hIeq hOeq
                  hRmWf.entries_sz hMaxN hNOle
                have hTake1 := zs_fd_cec2_prefix_eq hProb hG0Wf hG1Wf hRmWf hPA1₁.hNPiM hPA1₁.hNGM
                  hPA1₁.hNOM hAnd0T1 hAnd1P1 hAnd1T1 hPoH1 hPoG1 hPoO1
                have hTakem := zs_fd_cec2_prefix_eq hProb hG0Wf hG1Wf hRmWf hPA1m.hNPiM hPA1m.hNGM
                  hPA1m.hNOM hAnd0Tm hAnd1Pm hAnd1Tm hPoHm hPoGm hPoOm
                have hTake2 := zs_fd_cec2_prefix_eq hProb hG0Wf hG1Wf hRmWf hPA1₂.hNPiM hPA1₂.hNGM
                  hPA1₂.hNOM hAnd0T2 hAnd1P2 hAnd1T2 hPoH2 hPoG2 hPoO2
                -- Stage 9: `fd_emit_latch_pairs`
                obtain ⟨fla1, c4₁, mLa₁, hrLa1, hc4₁, hmLa₁⟩ := zs_fd_emit_latch_call hMod hPA1₁
                  (hc3₁.trans (hc2₁.trans (hc1₁.trans hc0₁))) hln0_1 hln1_1' hln0Eq1 hln1Eq1
                  hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hProb hTake1 hmPo₁
                obtain ⟨flam, c4m, mLam, hrLam, hc4m, hmLam⟩ := zs_fd_emit_latch_call hMod hPA1m
                  (hc3m.trans (hc2m.trans (hc1m.trans hc0m))) hln0_m hln1_m' hln0Eqm hln1Eqm
                  hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hProb hTakem hmPom
                obtain ⟨fla2, c4₂, mLa₂, hrLa2, hc4₂, hmLa₂⟩ := zs_fd_emit_latch_call hMod hPA1₂
                  (hc3₂.trans (hc2₂.trans (hc1₂.trans hc0₂))) hln0_2 hln1_2' hln0Eq2 hln1Eq2
                  hG0Wf hG1Wf rfl rfl rfl rfl rfl rfl rfl rfl hProb hTake2 hmPo₂
                obtain ⟨hmrLa1, hmrLa2⟩ := zs_fd_run_step_void_of (fn := zsFnFdEmitLatch)
                  (sig := ⟨[zsFdCtxPtr], []⟩) (List.mem_of_getElem? (i := 15) rfl)
                  List.mem_cons_self hG1 hG2 (harg1 _ _) (harg1 _ _) hmrPo1 hmrPo2
                  hrLa1 hrLam hrLa2
                -- Join slices on `ρ₁, ρm, ρ₂` and equate `workBs₁ = workBsm = workBs₂`!
                obtain ⟨wb₁, hwb₁l, hmwb₁⟩ := zs_fd_postInit_join_slices hUsFit hPA1₁ hNeed
                  (hc4₁.trans (hc3₁.trans (hc2₁.trans (hc1₁.trans hc0₁)))) hln0_1 ho0_1 hln1_1'
                  ho1_1'
                  (by rw [hPA1₁.hCecLen, hPA1₁.hNGM, hPA1₁.hNOM]; rfl)
                  (by rw [hPA1₁.hI0]; rfl) (by rw [hPA1₁.hL1]; rfl) (by rw [hPA1₁.hL0]; rfl)
                  (by rw [hPA1₁.hO0]; rfl) (by rw [hPA1₁.hL1]; rfl) hmLa₁
                obtain ⟨wbm, hwbml, hmwbm⟩ := zs_fd_postInit_join_slices hUsFit hPA1m hNeed
                  (hc4m.trans (hc3m.trans (hc2m.trans (hc1m.trans hc0m)))) hln0_m ho0_m hln1_m'
                  ho1_m'
                  (by rw [hPA1m.hCecLen, hPA1m.hNGM, hPA1m.hNOM]; rfl)
                  (by rw [hPA1m.hI0]; rfl) (by rw [hPA1m.hL1]; rfl) (by rw [hPA1m.hL0]; rfl)
                  (by rw [hPA1m.hO0]; rfl) (by rw [hPA1m.hL1]; rfl) hmLam
                obtain ⟨wb₂, hwb₂l, hmwb₂⟩ := zs_fd_postInit_join_slices hUsFit hPA1₂ hNeed
                  (hc4₂.trans (hc3₂.trans (hc2₂.trans (hc1₂.trans hc0₂)))) hln0_2 ho0_2 hln1_2'
                  ho1_2'
                  (by rw [hPA1₂.hCecLen, hPA1₂.hNGM, hPA1₂.hNOM]; rfl)
                  (by rw [hPA1₂.hI0]; rfl) (by rw [hPA1₂.hL1]; rfl) (by rw [hPA1₂.hL0]; rfl)
                  (by rw [hPA1₂.hO0]; rfl) (by rw [hPA1₂.hL1]; rfl) hmLa₂
                have hf2_1 : (ρ₁.base 2).toNat + wb₁.length < 2 ^ 64 := by
                  have := hG1.valid₁.fits 2 (by decide)
                  change (ρ₁.base 2).toNat + usable < 2 ^ 64 at this; omega
                have hf2_m : (ρm.base 2).toNat + wbm.length < 2 ^ 64 := by
                  have := hG1.valid₂.fits 2 (by decide); omega
                have hf2_2 : (ρ₂.base 2).toNat + wb₂.length < 2 ^ 64 := by
                  have := hG2.valid₂.fits 2 (by decide)
                  change (ρ₂.base 2).toNat + usable < 2 ^ 64 at this; omega
                have hwb_1m : wb₁ = wbm := zs_fd_memRel_region2_eq hmrLa1
                  (by rw [hwb₁l]; rfl) (by rw [hwbml]; rfl) hf2_1 hf2_m hmwb₁ hmwbm
                have hwb_m2 : wbm = wb₂ := zs_fd_memRel_region2_eq hmrLa2
                  (by rw [hwbml, hszm2]) (by rw [hwb₂l, hszm2]) hf2_m hf2_2 hmwbm hmwb₂
                have hwb_eq : wb₁ = wb₂ := hwb_1m.trans hwb_m2
                subst hwb_eq
                let cec2Bv := s0₁.cec2_len
                have hcecEq2 : s0₂.cec2_len = cec2Bv := rfl
                obtain ⟨fb1, mb1, hrb1, hmb1⟩ := zs_fd_build_miter_of_runs hMod (ret := cec2Bv)
                  (P := fun m' => m' = mLa₁) hri1 (fun h => absurd h hcx1_nz) (fun _ =>
                    ⟨ff1, mf1, fl01, true, mL0₁, hrf1, hrL0_1, (fun h => by cases h), fun _ =>
                      ⟨fo01, true, mO0₁, hrO0_1, (fun h => by cases h), fun _ =>
                        ⟨fa01, true, mA0₁, hrA0_1, (fun h => by cases h), fun _ =>
                          ⟨fl11, true, mL1₁, hrL1_1, (fun h => by cases h), fun _ =>
                            ⟨fo11, true, mO1₁, hrO1_1, (fun h => by cases h), fun _ =>
                              ⟨fa11, true, mA1₁, hrA1_1, (fun h => by cases h), fun _ =>
                                ⟨fpo1, fla1, mPo₁, mLa₁, { s0₁ with pos0 := pA0₁, pos1 := pA1₁ },
                                  bytes (ρ₁.base 2) wb₁ ⋆ bytes (ρ₁.base 0) packBs ⋆
                                    cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap),
                                  hrPo1, hrLa1, by fperm hmwb₁, rfl, rfl⟩⟩⟩⟩⟩⟩⟩)
                obtain ⟨fb2, mb2, hrb2, hmb2⟩ := zs_fd_build_miter_of_runs hMod (ret := cec2Bv)
                  (P := fun m' => m' = mLa₂) hri2 (fun h => absurd h hcx2_nz) (fun _ =>
                    ⟨ff2, mf2, fl02, true, mL0₂, hrf2, hrL0_2, (fun h => by cases h), fun _ =>
                      ⟨fo02, true, mO0₂, hrO0_2, (fun h => by cases h), fun _ =>
                        ⟨fa02, true, mA0₂, hrA0_2, (fun h => by cases h), fun _ =>
                          ⟨fl12, true, mL1₂, hrL1_2, (fun h => by cases h), fun _ =>
                            ⟨fo12, true, mO1₂, hrO1_2, (fun h => by cases h), fun _ =>
                              ⟨fa12, true, mA1₂, hrA1_2, (fun h => by cases h), fun _ =>
                                ⟨fpo2, fla2, mPo₂, mLa₂, { s0₂ with pos0 := pA0₂, pos1 := pA1₂ },
                                  bytes (ρ₂.base 2) wb₁ ⋆ bytes (ρ₂.base 0) packBs ⋆
                                    cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap),
                                  hrPo2, hrLa2, by fperm hmwb₂, hcecEq2, rfl⟩⟩⟩⟩⟩⟩⟩)
                subst mb1; subst mb2
                have hCecLe : cec2Bv.toNat ≤ usable := by
                  have h1 := align8Nat_le s0₁.cec2_len.toNat
                  change s0₁.cec2_len.toNat ≤ usable
                  rw [hP0₁.hCecLen, hP0₁.hNGM, hP0₁.hNOM] at h1 ⊢; omega
                exact ⟨fb1, fb2, cec2Bv, mLa₁, mLa₂, hrb1, hrb2, fun _ =>
                  ⟨wb₁, _, _, hwb₁l, hCecLe, hmwb₁, hmwb₂⟩⟩

#assert_std3 zs_fd_build_miter_reloc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdBuild
